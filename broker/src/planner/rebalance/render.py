"""Deterministic text views of goal results. Presentation only: no status logic."""
from __future__ import annotations

from . import envelope
from .goals import BEYOND, BY_SLUG, GATES, INPUTS, RESULT, in_scope

MARKS = {envelope.SATISFIED: '✔', envelope.BLOCKED: '✖', envelope.NEEDS_USER: '?',
         envelope.WAITING: '·', envelope.UNASSESSED: '–'}
LEGEND = '✔ met   ✖ blocked   ? needs you   · waiting   – not assessed here'
WIDTH = 100


def _clip(text, width):
    text = ' '.join(str(text).split())
    return text if len(text) <= width else text[:width - 1] + '…'


def _line(result):
    if result.status == envelope.NEEDS_USER:
        detail = 'needs you: ' + result.questions[0]['short']
    elif result.status == envelope.BLOCKED:
        detail = result.blockers[0].message
        if len(result.blockers) > 1:
            detail = f'{len(result.blockers)} blockers · ' + detail
    else:
        detail = result.summary
        if result.status == envelope.SATISFIED and result.expires_on:
            detail += f' · expires {result.expires_on[5:]}'
    head = f'  {MARKS[result.status]} {result.number:>2} {result.title:<25}'
    return head + _clip(detail, WIDTH - len(head))


def diagram(results, as_of):
    """The progress view an operator shows after any goal changes state."""
    scoped = in_scope(results)
    met = sum(r.status == envelope.SATISFIED for r in scoped)
    title = f'Rebalance as of {as_of}'
    lines = [title + f'{met} of {len(scoped)} met'.rjust(WIDTH - len(title)), '']
    for layer in (INPUTS, GATES, RESULT, BEYOND):
        rows = [r for r in results.values() if BY_SLUG[r.goal].layer == layer]
        if rows:
            lines.append(layer)
            lines += [_line(r) for r in rows]
    steps = [step for r in scoped if r.status != envelope.SATISFIED for step in r.next_actions()[:1]]
    if steps:
        lines.append('')
        ordered = [(label, s) for actor, label in (('user', 'you'), ('agent', 'agent'))
                   for s in steps if s['actor'] == actor]
        for index, (label, step) in enumerate(ordered):
            head = f'{"Next" if index == 0 else "":<7}{label + ":":<7}({BY_SLUG[step["goal"]].number}) '
            lines.append(head + _clip(step.get('command') or step['instruction'], WIDTH - len(head)))
    elif met == len(scoped):
        lines += ['', 'The saved rebalance is ready for review. The broker rechecks the reviewed trades at export.']
    lines += ['', LEGEND]
    return '\n'.join(lines)


def detail(result):
    """One goal, with every finding and the action that would move it."""
    lines = [f'{MARKS[result.status]} {result.number} {result.title} — {result.status}', f'  {result.summary}']
    if result.expires_on:
        lines.append(f'  expires {result.expires_on}')
    for finding in result.findings:
        lines.append(f'  [{finding.severity}] {finding.code} ({finding.scope}): {finding.message}')
        for key, value in finding.evidence.items():
            lines.append(f'      {key}: {_clip(value, 160)}')
        if finding.next_action:
            step = finding.next_action
            lines.append(f'      next ({step["actor"]}): {step.get("command") or step["instruction"]}')
    for item in result.questions:
        lines.append(f'  [question] {item["prompt"]}')
        if item.get('command'):
            lines.append(f'      record with: {item["command"]}')
    if result.unassessed:
        lines.append('  not assessed: ' + ', '.join(result.unassessed))
    return '\n'.join(lines)
