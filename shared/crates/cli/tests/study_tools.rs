use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use serde_json::{Value, json};

const FINPLAN: &str = env!("CARGO_BIN_EXE_finplan");

fn fixture(root: &Path) {
    for (name, value) in [
        (
            "source.yaml",
            include_str!("fixtures/planning_study/plan.yaml"),
        ),
        (
            "children.yaml",
            include_str!("fixtures/planning_study/children.yaml"),
        ),
        (
            "recipe.json",
            include_str!("fixtures/planning_study/recipe.json"),
        ),
        (
            "lifecycle.yaml",
            include_str!("fixtures/planning_study/lifecycle.yaml"),
        ),
        ("calibration.toml", "# invented staging calibration\n"),
    ] {
        fs::write(root.join(name), value).unwrap();
    }
}

fn model(path: &Path) {
    fs::write(path, include_str!("fixtures/planning_study/model.json")).unwrap();
}

fn stage(root: &Path, model: &Path) -> Output {
    Command::new(FINPLAN)
        .args(["study-tools", "stage", "--directory"])
        .arg(root)
        .arg("--model")
        .arg(model)
        .args(["--source-revision", "invented-source"])
        .output()
        .unwrap()
}

fn run(root: &Path, engine: &Path, phase: &str, extra: &[&str]) -> Output {
    Command::new(FINPLAN)
        .args(["study-tools", "run", "--out"])
        .arg(root)
        .arg("--bin")
        .arg(engine)
        .args(["--phase", phase, "--working-directory"])
        .arg(root)
        .args(extra)
        .output()
        .unwrap()
}

fn result(output: Output) -> Value {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

fn error(output: Output, diagnostic: &str) {
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains(diagnostic), "{stderr}");
}

fn yaml(root: &Path, path: &str) -> Value {
    serde_yaml::from_slice(&fs::read(root.join(path)).unwrap()).unwrap()
}

fn json(root: &Path, path: &str) -> Value {
    serde_json::from_slice(&fs::read(root.join(path)).unwrap()).unwrap()
}

#[test]
fn freezes_exact_source_and_explicit_family_choices() {
    let temporary = tempfile::tempdir().unwrap();
    let out = temporary.path().join("study");
    fs::create_dir(&out).unwrap();
    fixture(&out);
    let source = fs::read(out.join("source.yaml")).unwrap();
    let model_file = temporary.path().join("model.json");
    model(&model_file);
    let status = result(stage(&out, &model_file));
    assert_eq!(status["cases"], 0);
    assert_eq!(fs::read(out.join("source.yaml")).unwrap(), source);
    let manifest = json(&out, "manifest.json");
    assert_eq!(manifest["source_revision"], "invented-source");
    assert_eq!(manifest["preferences_confirmed"], false);
    assert_eq!(manifest["selection_sets"].as_array().unwrap().len(), 9);
    let lives = manifest["lives"].as_array().unwrap();
    assert_eq!(lives.len(), 4);
    for life in lives {
        let id = life["id"].as_str().unwrap();
        let plan = yaml(&out, &format!("{id}-0.yaml"));
        assert_eq!(plan["income"][0]["end_year"], life["salary_end_year"]);
        let family = plan["housing_needs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|p| p["phase"] == "family")
            .unwrap();
        assert_eq!(family["start_year"], 2039);
        let count = life["family"]["child_count"].as_u64().unwrap();
        assert_eq!(family["spec"]["beds"], count + 1);
        assert_eq!(
            family["end_year"].as_i64().unwrap() + 1,
            life["family"]["empty_nest_year"].as_i64().unwrap()
        );
        let gift_year = plan["children"]["cohort"]
            .as_array()
            .unwrap()
            .iter()
            .map(|child| child["birth_year"].as_i64().unwrap())
            .max()
            .unwrap()
            + 30;
        let streams = plan["expenses"]["flexible"].as_array().unwrap();
        let gifts = streams
            .iter()
            .filter(|row| row["name"].as_str().unwrap().contains("_gift_"))
            .collect::<Vec<_>>();
        assert_eq!(gifts.len() as u64, 2 * count);
        assert_eq!(
            gifts
                .iter()
                .map(|row| row["amount_per_yr"].as_u64().unwrap())
                .sum::<u64>(),
            5000 * count
        );
        assert!(
            gifts
                .iter()
                .all(|row| row["start_year"] == gift_year && row["end_year"] == gift_year)
        );
        let template = yaml(&out, plan["children"]["template"].as_str().unwrap());
        assert!(
            template["streams"]
                .as_array()
                .unwrap()
                .iter()
                .all(|row| !row["name"].as_str().unwrap().starts_with("gift_"))
        );
        assert_eq!(plan["expenses"]["essential"][0]["end_year"], 2090);
    }
    error(run(&out, &out.join("absent"), "search", &[]), "confirm");
    error(
        run(&out, &out.join("absent"), "validation", &["--exploratory"]),
        "search only",
    );
    fs::write(out.join("calibration.toml"), "tampered").unwrap();
    error(
        run(&out, &out.join("absent"), "search", &[]),
        "frozen input changed",
    );
}

#[test]
fn scales_only_the_declared_streams_and_preserves_growth_and_priorities() {
    let temp = tempfile::tempdir().unwrap();
    let out = temp.path().join("study");
    fs::create_dir(&out).unwrap();
    fixture(&out);
    let model_path = temp.path().join("model.json");
    model(&model_path);
    result(stage(&out, &model_path));

    let household = yaml(&out, "earlierkids2-0.yaml");
    let streams = household["expenses"]["flexible"].as_array().unwrap();
    let value = |name| streams.iter().find(|row| row["name"] == name).unwrap();
    let annual = |name| value(name)["amount_per_yr"].as_f64().unwrap();
    assert_eq!(annual("luxe_essentials_2034"), 1200.0);
    assert!(
        (annual("luxe_essentials_2036") - 1200.0 * 1.01_f64.powi(2) * (1.0 + 0.25 * 0.2 / 2.0))
            .abs()
            < 1e-8
    );
    assert!((annual("luxe_essentials_2059") - 1200.0 * 1.01_f64.powi(25)).abs() < 1e-8);
    assert!(
        streams
            .iter()
            .all(|row| row["name"] != "family_trip_domestic_2059")
    );
    assert_eq!(value("empty_nest_travel")["start_year"], 2059);
    let goals = household["goals"].as_array().unwrap();
    let priorities = goals
        .iter()
        .map(|goal| goal["priority"].as_i64().unwrap())
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(priorities.len(), goals.len());
    let mut bound = std::collections::BTreeSet::new();
    for line in goals
        .iter()
        .flat_map(|goal| goal["binds"].as_array().unwrap())
        .filter_map(|binding| binding["lines"].as_array())
        .flatten()
    {
        assert!(bound.insert(line.as_str().unwrap()));
    }
}

#[test]
fn freezes_bounded_trials_and_rejects_missing_declarations() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fixture(root);
    let model_path = root.join("missing.json");
    error(stage(root, &model_path), "Incomplete explicit life model");
    assert!(!root.join("manifest.json").exists());
    model(&model_path);
    let mut recipe = json(root, "recipe.json");
    recipe["stock_percentages"] = json!([60]);
    recipe["search_seeds"] = json!([42, 43]);
    recipe["validation_seeds"] = json!([44, 45]);
    fs::write(
        root.join("recipe.json"),
        serde_json::to_vec(&recipe).unwrap(),
    )
    .unwrap();
    let staged = result(stage(root, &model_path));
    assert_eq!(staged["cases"], 16);
    let search = json(root, "search/earlierkids1-reference-60-0/trial.json");
    let validation = json(root, "validation/earlierkids1-reference-60-0/trial.json");
    assert_eq!(search["params"]["stock_fraction"], 0.6);
    assert_eq!(search["params"]["housing"], json!({}));
    assert_eq!(search["seeds"], json!([42, 43]));
    assert_eq!(validation["seeds"], json!([44, 45]));

    // The same declared departure age governs staging and reduction.
    // No score or study future is needed to validate a pending grid.
    let reduce = || {
        Command::new(FINPLAN)
            .env("MERRILLFRONT_MODE", "demo")
            .arg("capacity")
            .arg(root.join("manifest.json"))
            .output()
            .unwrap()
    };
    let mut manifest = json(root, "manifest.json");
    assert_eq!(manifest["lives"][0]["family"]["leave_age"], 21);
    assert_eq!(result(reduce())["kind"], "one_tool_capacity");
    manifest["lives"][0]["family"]["leave_age"] = json!(22);
    fs::write(
        root.join("manifest.json"),
        serde_json::to_vec(&manifest).unwrap(),
    )
    .unwrap();
    error(reduce(), "housing timing differs from child cohort");
}

#[test]
fn rejects_an_excessive_selection_recipe_before_staging_lives() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fixture(root);
    let model_path = root.join("model.json");
    model(&model_path);
    let mut recipe = json(root, "recipe.json");
    let life = recipe["lives"][0].clone();
    recipe["lives"] = json!(
        (0..11)
            .map(|id| {
                let mut life = life.clone();
                life["id"] = json!(format!("life{id}"));
                life
            })
            .collect::<Vec<_>>()
    );
    fs::write(
        root.join("recipe.json"),
        serde_json::to_vec(&recipe).unwrap(),
    )
    .unwrap();
    error(stage(root, &model_path), "invalid selection sets");
    assert!(!root.join("manifest.json").exists());
    assert!(!root.join("children-shared-gift.yaml").exists());
    assert!(!root.join("life0kids1-0.yaml").exists());
}

#[test]
fn rejects_overlapping_futures_before_starting_any_case() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fixture(root);
    let model_path = root.join("model.json");
    model(&model_path);
    let mut recipe = json(root, "recipe.json");
    recipe["search_seeds"] = json!([42, 43]);
    recipe["validation_seeds"] = json!([43, 44]);
    recipe["stock_percentages"] = json!([60]);
    fs::write(
        root.join("recipe.json"),
        serde_json::to_vec(&recipe).unwrap(),
    )
    .unwrap();
    result(stage(root, &model_path));
    error(
        run(
            root,
            &root.join("missing-engine"),
            "search",
            &["--exploratory"],
        ),
        "validation futures overlap search",
    );
    assert!(!root.join("started.json").exists());
    assert!(
        !root
            .join("search/earlierkids1-reference-60-0/running.json")
            .exists()
    );
}
