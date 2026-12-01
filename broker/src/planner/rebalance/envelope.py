"""The one result shape every goal check returns.

A check reports what it observed and what would change the status. It never
grants permission: a satisfied goal is not order authority, and a missing
finding is not a passed check for anything listed under `unassessed`.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
from datetime import date

SATISFIED = 'satisfied'      # every requirement this check knows about holds at the evaluation date
BLOCKED = 'blocked'          # an unmet requirement the agent or the owner can act on
NEEDS_USER = 'needs_user'    # only the owner can supply or confirm the missing fact
WAITING = 'waiting'          # a goal this one depends on is not satisfied yet
UNASSESSED = 'unassessed'    # outside this tool; reported so silence is not read as a pass
STATUSES = (SATISFIED, BLOCKED, NEEDS_USER, WAITING, UNASSESSED)

SEVERITIES = ('information', 'caution', 'blocker')
ACTORS = ('agent', 'user')


@dataclass
class Finding:
    """Same fields as the shared `Warning` schema, with a structured next action."""
    code: str
    severity: str
    scope: str
    message: str
    evidence: dict = field(default_factory=dict)
    next_action: dict | None = None

    def __post_init__(self):
        if self.severity not in SEVERITIES:
            raise ValueError('Unknown finding severity: ' + self.severity)
        self.evidence = {str(k): str(v) for k, v in self.evidence.items()}


def action(actor, instruction, command=None):
    """Who has to do what. `command` is present only when a command does it."""
    if actor not in ACTORS:
        raise ValueError('Unknown actor: ' + actor)
    result = dict(actor=actor, instruction=instruction)
    if command:
        result['command'] = command
    return result


def question(identifier, prompt, short=None, **detail):
    """Something only the owner can answer; the agent asks, it does not guess."""
    return dict(id=identifier, short=short or prompt, prompt=prompt, **detail)


@dataclass
class GoalResult:
    goal: str
    number: int
    title: str
    status: str = UNASSESSED
    summary: str = ''
    evaluated_on: str = ''
    depends_on: list = field(default_factory=list)
    waiting_on: list = field(default_factory=list)
    expires_on: str | None = None
    fingerprint: str | None = None
    findings: list = field(default_factory=list)
    questions: list = field(default_factory=list)
    unassessed: list = field(default_factory=list)
    evidence: dict = field(default_factory=dict)

    # -- building ---------------------------------------------------------
    def add(self, code, severity, scope, message, evidence=None, next_action=None):
        self.findings.append(Finding(code, severity, scope, message, evidence or {}, next_action))
        return self

    def block(self, code, scope, message, evidence=None, next_action=None):
        return self.add(code, 'blocker', scope, message, evidence, next_action)

    def caution(self, code, scope, message, evidence=None, next_action=None):
        return self.add(code, 'caution', scope, message, evidence, next_action)

    def note(self, code, scope, message, evidence=None, next_action=None):
        return self.add(code, 'information', scope, message, evidence, next_action)

    def ask(self, identifier, prompt, **detail):
        self.questions.append(question(identifier, prompt, **detail))
        return self

    def expire(self, when: date | None):
        """Keep the earliest date at which this goal lapses if nothing changes."""
        if when is not None:
            text = when.isoformat()
            if self.expires_on is None or text < self.expires_on:
                self.expires_on = text
        return self

    def finish(self, summary=None):
        """Derive the status from what was found. Blockers outrank questions."""
        if summary is not None:
            self.summary = summary
        if any(f.severity == 'blocker' for f in self.findings):
            self.status = BLOCKED
        elif self.questions:
            self.status = NEEDS_USER
        else:
            self.status = SATISFIED
        return self

    # -- reading ----------------------------------------------------------
    @property
    def blockers(self):
        return [f for f in self.findings if f.severity == 'blocker']

    def next_actions(self):
        """Distinct actions that would move this goal, blockers first."""
        seen, result = set(), []
        ordered = sorted(self.findings, key=lambda f: SEVERITIES.index(f.severity), reverse=True)
        for finding in ordered:
            step = finding.next_action
            if step and finding.severity != 'information':
                key = (step['actor'], step.get('command') or step['instruction'])
                if key not in seen:
                    seen.add(key)
                    result.append(dict(step, goal=self.goal))
        for item in self.questions:
            result.append(dict(actor='user', instruction=item['short'], goal=self.goal))
        return result

    def to_dict(self):
        return asdict(self)
