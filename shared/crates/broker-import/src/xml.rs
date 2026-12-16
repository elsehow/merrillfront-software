use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};
use quick_xml::Reader;
use quick_xml::events::{BytesStart, Event};

#[derive(Debug)]
pub(crate) struct Element {
    pub name: String,
    pub attributes: BTreeMap<String, String>,
    // Child text stays in source order for SpreadsheetML values with rich text.
    content: Vec<Content>,
}

#[derive(Debug)]
enum Content {
    Element(Element),
    Text(String),
}

impl Element {
    pub fn children(&self) -> impl Iterator<Item = &Element> {
        self.content.iter().filter_map(|item| match item {
            Content::Element(child) => Some(child),
            Content::Text(_) => None,
        })
    }

    pub fn named<'a>(&'a self, name: &'a str) -> impl Iterator<Item = &'a Element> {
        self.children().filter(move |child| child.name == name)
    }

    pub fn one<'a>(&'a self, name: &'a str) -> Result<&'a Element> {
        let mut matches = self.named(name);
        let child = matches
            .next()
            .with_context(|| format!("missing {name} section"))?;
        ensure!(matches.next().is_none(), "duplicate {name} section");
        Ok(child)
    }

    pub fn get(&self, attr: &str) -> &str {
        self.attributes.get(attr).map_or("", String::as_str)
    }

    pub fn need(&self, attr: &str) -> Result<&str> {
        let value = self.get(attr);
        ensure!(!value.trim().is_empty(), "{}: missing {attr}", self.name);
        Ok(value)
    }

    pub fn inner_text(&self, output: &mut String) {
        for item in &self.content {
            match item {
                Content::Element(child) => child.inner_text(output),
                Content::Text(text) => output.push_str(text),
            }
        }
    }
}

fn element(start: &BytesStart<'_>) -> Result<Element> {
    let name = std::str::from_utf8(start.name().as_ref())?.to_owned();
    let mut attributes = BTreeMap::new();
    for attr in start.attributes() {
        let attr = attr?;
        let key = std::str::from_utf8(attr.key.as_ref())?.to_owned();
        // XML normalizes literal line endings and whitespace in attributes.
        // Character references are decoded after this normalization.
        let value = std::str::from_utf8(&attr.value)?
            .replace("\r\n", "\n")
            .replace(['\r', '\n', '\t'], " ");
        attributes.insert(key, quick_xml::escape::unescape(&value)?.into_owned());
    }
    Ok(Element {
        name,
        attributes,
        content: Vec::new(),
    })
}

fn append(stack: &mut [Element], root: &mut Option<Element>, item: Content) -> Result<()> {
    if let Some(parent) = stack.last_mut() {
        parent.content.push(item);
        return Ok(());
    }
    match item {
        Content::Element(element) => {
            ensure!(root.is_none(), "multiple XML root elements");
            *root = Some(element);
        }
        Content::Text(text) => ensure!(text.trim().is_empty(), "text outside XML root element"),
    }
    Ok(())
}

pub(crate) fn parse(bytes: &[u8]) -> Result<Element> {
    let mut reader = Reader::from_reader(bytes);
    reader.check_comments(true);
    let mut stack = Vec::new();
    let mut root = None;
    loop {
        let item = match reader.read_event().context("malformed XML")? {
            Event::Start(start) => {
                ensure!(stack.len() < 64, "XML nesting limit exceeded");
                stack.push(element(&start)?);
                continue;
            }
            Event::End(_) => Content::Element(stack.pop().context("unmatched XML end tag")?),
            Event::Empty(start) => Content::Element(element(&start)?),
            Event::Text(text) => {
                let text = text.unescape()?.replace("\r\n", "\n").replace('\r', "\n");
                Content::Text(text)
            }
            Event::CData(text) => Content::Text(std::str::from_utf8(&text)?.to_owned()),
            Event::DocType(_) => bail!("XML document types and entities are unsupported"),
            Event::Decl(_) | Event::PI(_) | Event::Comment(_) => continue,
            Event::Eof => break,
        };
        append(&mut stack, &mut root, item)?;
    }
    ensure!(stack.is_empty(), "unclosed XML element");
    root.context("missing XML root element")
}
