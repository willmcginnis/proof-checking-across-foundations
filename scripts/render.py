#!/usr/bin/env python3
"""Render the generated tables and charts in README.md and docs/ from data/*.json.

Every generated region in a Markdown file is delimited by a pair of fixed
comment markers:

    <!-- generated:NAME:start -->
    ...anything here is replaced...
    <!-- generated:NAME:end -->

`render.py` with no arguments rewrites every such region in place, and the
charts under docs/charts/. `render.py --check` renders to memory and compares,
printing a unified diff and exiting 1 if any file on disk differs from what the
data says it should be. A hand edit inside a generated region, or a change to
data/*.json that nobody re-rendered, therefore fails the check instead of going
unnoticed.

Prose outside the markers is hand-written and is never touched.

The output is a pure function of data/*.json and the hand-written prose: no
clock, no randomness, no path of the machine it runs on, so it renders the same
anywhere.

Markers are located by fixed-string prefix and suffix rather than by regular
expression: a marker either is one or is not, and a malformed marker raises
instead of silently not matching. The prefix `<!-- generated:` is reserved: a
line that begins with it and is not a complete start or end marker, a start
marker inside an open block (nested or repeated), an end marker that names
another block, an end marker with no start, or a block never closed is an
error (exit 2). Only the pages in TARGETS are rendered and checked; a line
beginning the prefix on any other Markdown page at the root or under docs/,
outside a fenced code block, is also exit 2.

Each data file is validated against its expected shape before anything is
rendered: required keys, no key repeated within one object, booleans that are
real booleans, dates that parse as YYYY-MM-DD and are not before 2000-01-01,
verification states that
meta.states declares, a relation legend naming exactly the fixed relations,
milestone ids in the covered_by and related lists of data/checking-taken-in.json
that data/milestones.json has, no taken-in milestone id listed twice, section
headings of the taken-in work that stay unique among the page's headings once
normalized as GitHub anchors, lists and objects where they are expected. Bad data
exits 2.

Standard library only, so the check needs no install step.

Exit codes:
    0  everything rendered (write mode), or no drift (--check)
    1  drift found (--check only)
    2  a usage, data or marker error: nothing was written
"""

from __future__ import annotations

import argparse
import datetime
import difflib
import json
import sys
from collections import Counter
from html import escape
from pathlib import Path

import charts

VERSION = "1.7.2"
RELEASED = "2026-11-29"

REPO = Path(__file__).resolve().parent.parent
DATA_DIR = REPO / "data"
CHARTS_DIR = REPO / "docs" / "charts"

START_PREFIX = "<!-- generated:"
START_SUFFIX = ":start -->"
END_SUFFIX = ":end -->"

MILESTONE_STATES = ("done", "in progress", "not started", "superseded")
VERIFY_STEPS = ("build", "axioms", "accept-good", "reject-bad")
# "differs": run, and the result matches what upstream documents, but not this
# project's stricter pass condition. Kept apart from "fail" so that the record does
# not read as a defect report against upstream.
VERIFY_STATES = ("pending", "pass", "differs", "fail")
RELATIONS = ("build on", "compare against", "background")
# The states the Principia roadmap records for a task; copied as recorded, never upgraded.
TAKEN_IN_STATES = ("done", "in progress", "not started")
# The heading for taken-in tasks that reach neither taken-in milestone. The other two
# headings are the milestones' own titles, so GitHub gives each section a stable anchor.
OTHER_CHECKING_HEADING = "Other checking work"
# The hand-written heading on docs/progress.md above those sections; README.md and the
# summary table link to its anchor, so it too must be the only heading with that anchor.
CHECKING_PARENT_HEADING = "Checking work for the Principia formalization"
EARLIEST_DATE = datetime.date(2000, 1, 1)


class DataError(Exception):
    """A data or marker problem that must stop the run."""


# --------------------------------------------------------------------------
# small helpers
# --------------------------------------------------------------------------


def load(name: str) -> dict:
    """A data file, parsed and validated against its expected shape.

    Every reader, the charts included, goes through here, so no renderer ever
    sees a value of the wrong type: the string "false" is not a boolean, and a
    date that does not parse stops the run with exit 2.
    """
    path = DATA_DIR / f"{name}.json"
    try:
        with path.open(encoding="utf-8") as handle:
            data = json.load(handle, object_pairs_hook=unique_keys(f"data/{name}.json"))
    except FileNotFoundError as exc:
        raise DataError(f"missing data file: data/{name}.json") from exc
    except json.JSONDecodeError as exc:
        raise DataError(f"data/{name}.json: invalid JSON: {exc}") from exc
    if name not in VALIDATORS:
        raise DataError(f"no validator for data/{name}.json")
    VALIDATORS[name](Where(f"data/{name}.json"), data)
    return data


def unique_keys(source: str):
    """A json object_pairs_hook that refuses a key repeated in one object.

    Plain json.load keeps the last of two equal keys and says nothing, so a
    pasted duplicate would silently replace a value. Here it stops the run
    (exit 2) instead.
    """
    def hook(pairs: list[tuple[str, object]]) -> dict:
        out: dict = {}
        for key, value in pairs:
            if key in out:
                raise DataError(f"{source}: the key {key!r} appears twice in one object")
            out[key] = value
        return out
    return hook


# --------------------------------------------------------------------------
# validation: the expected shape of each data file
# --------------------------------------------------------------------------


class Where:
    """A path into a data file, for error messages: data/x.json: a.b[2].c."""

    def __init__(self, text: str) -> None:
        self.text = text

    def key(self, key: str) -> Where:
        return Where(f"{self.text}{'.' if ':' in self.text else ': '}{key}")

    def at(self, index: int) -> Where:
        return Where(f"{self.text}[{index}]")

    def fail(self, problem: str) -> DataError:
        return DataError(f"{self.text}: {problem}")


def expect_object(where: Where, value: object, keys: tuple[str, ...]) -> dict:
    """A JSON object with exactly these keys."""
    if not isinstance(value, dict):
        raise where.fail(f"want an object, got {type(value).__name__}")
    missing = [k for k in keys if k not in value]
    extra = sorted(k for k in value if k not in keys)
    if missing:
        raise where.fail(f"missing key(s): {', '.join(missing)}")
    if extra:
        raise where.fail(f"unexpected key(s): {', '.join(extra)}")
    return value


def expect_list(where: Where, value: object, nonempty: bool = True) -> list:
    if not isinstance(value, list):
        raise where.fail(f"want a list, got {type(value).__name__}")
    if nonempty and not value:
        raise where.fail("want a non-empty list")
    return value


def expect_text(where: Where, value: object, nullable: bool = False) -> None:
    if value is None and nullable:
        return
    if not isinstance(value, str) or not value.strip():
        raise where.fail(f"want a non-empty string{' or null' if nullable else ''}, "
                         f"got {value!r}")


def expect_bool(where: Where, value: object) -> None:
    # `type(...) is bool`, not truthiness: the string "false" is truthy.
    if type(value) is not bool:
        raise where.fail(f"want true or false, got {value!r}")


def expect_count(where: Where, value: object) -> None:
    if type(value) is not int or value < 0:
        raise where.fail(f"want a whole number, got {value!r}")


def expect_date(where: Where, value: object, nullable: bool = False) -> None:
    """An ISO date written exactly YYYY-MM-DD, that names a real day."""
    if value is None and nullable:
        return
    if not isinstance(value, str):
        raise where.fail(f"want a date YYYY-MM-DD{' or null' if nullable else ''}, "
                         f"got {value!r}")
    try:
        parsed = datetime.date.fromisoformat(value)
    except ValueError:
        parsed = None
    if parsed is None or parsed.isoformat() != value:
        raise where.fail(f"not a date in the form YYYY-MM-DD: {value!r}")
    if parsed < EARLIEST_DATE:
        # The charts step back a day from the earliest date, which would overflow at
        # 0001-01-01; and no date in this record can be that old.
        raise where.fail(f"a date before {EARLIEST_DATE.isoformat()}: {value!r}")


def expect_one_of(where: Where, value: object, allowed: tuple[str, ...]) -> None:
    if not isinstance(value, str) or value not in allowed:
        raise where.fail(f"want one of {', '.join(allowed)}; got {value!r}")


def expect_text_map(where: Where, value: object) -> None:
    if not isinstance(value, dict) or not value:
        raise where.fail("want a non-empty object of names to descriptions")
    for key, text in value.items():
        expect_text(where.key(key), text)


def validate_milestones(where: Where, data: object) -> None:
    expect_object(where, data, ("meta", "milestones"))
    meta = expect_object(where.key("meta"), data["meta"], ("what", "as_of"))
    expect_text(where.key("meta").key("what"), meta["what"])
    expect_date(where.key("meta").key("as_of"), meta["as_of"])
    rows = expect_list(where.key("milestones"), data["milestones"])
    for index, row in enumerate(rows):
        at = where.key("milestones").at(index)
        expect_object(at, row, ("id", "title", "pass", "state", "date", "started",
                                "evidence", "note"))
        for key in ("id", "title", "pass", "evidence"):
            expect_text(at.key(key), row[key])
        expect_one_of(at.key("state"), row["state"], MILESTONE_STATES)
        expect_date(at.key("date"), row["date"], nullable=True)
        expect_date(at.key("started"), row["started"], nullable=True)
        expect_text(at.key("note"), row["note"], nullable=True)


def validate_upstream(where: Where, data: object) -> None:
    expect_object(where, data, ("meta", "checkers", "arena"))
    meta = expect_object(where.key("meta"), data["meta"], ("as_of", "measured", "relations"))
    expect_date(where.key("meta").key("as_of"), meta["as_of"])
    expect_text(where.key("meta").key("measured"), meta["measured"])
    expect_text_map(where.key("meta").key("relations"), meta["relations"])
    # The legend explains exactly the fixed relations: one missing or unknown is exit 2.
    expect_object(where.key("meta").key("relations"), meta["relations"], RELATIONS)
    for index, row in enumerate(expect_list(where.key("checkers"), data["checkers"])):
        at = where.key("checkers").at(index)
        expect_object(at, row, ("name", "url", "sha", "date", "licence", "claim", "trusts",
                                "relation", "note"))
        for key in ("name", "url", "sha", "claim", "trusts"):
            expect_text(at.key(key), row[key])
        expect_date(at.key("date"), row["date"])
        expect_text(at.key("licence"), row["licence"], nullable=True)
        expect_one_of(at.key("relation"), row["relation"], RELATIONS)
        expect_text(at.key("note"), row["note"], nullable=True)
    arena_at = where.key("arena")
    arena = expect_object(arena_at, data["arena"], ("name", "url", "sha", "date",
                                                    "checker_files", "what", "families"))
    for key in ("name", "url", "sha", "what"):
        expect_text(arena_at.key(key), arena[key])
    expect_date(arena_at.key("date"), arena["date"])
    expect_count(arena_at.key("checker_files"), arena["checker_files"])
    for index, family in enumerate(expect_list(arena_at.key("families"), arena["families"])):
        at = arena_at.key("families").at(index)
        expect_object(at, family, ("name", "proved", "partial", "members", "note"))
        expect_text(at.key("name"), family["name"])
        expect_bool(at.key("proved"), family["proved"])
        members = expect_list(at.key("members"), family["members"])
        for i, member in enumerate(members):
            expect_text(at.key("members").at(i), member)
        partial = expect_list(at.key("partial"), family["partial"], nonempty=False)
        for i, member in enumerate(partial):
            expect_text(at.key("partial").at(i), member)
            if member not in members:
                raise at.key("partial").at(i).fail(f"{member!r} is not a member of the family")
        if family["proved"] and partial:
            raise at.key("partial").fail("a family with a proof lists no partial members")
        if len(set(partial)) != len(partial):
            raise at.key("partial").fail("a member is listed twice")
        expect_text(at.key("note"), family["note"], nullable=True)


def validate_verification(where: Where, data: object) -> None:
    expect_object(where, data, ("meta", "rows"))
    meta = expect_object(where.key("meta"), data["meta"], ("as_of", "steps", "states"))
    expect_date(where.key("meta").key("as_of"), meta["as_of"])
    expect_text_map(where.key("meta").key("steps"), meta["steps"])
    expect_text_map(where.key("meta").key("states"), meta["states"])
    if tuple(meta["states"]) != VERIFY_STATES:
        raise where.key("meta").key("states").fail(
            "must declare " + ", ".join(VERIFY_STATES) + " in that order")
    declared = tuple(meta["states"])
    for index, row in enumerate(expect_list(where.key("rows"), data["rows"])):
        at = where.key("rows").at(index)
        expect_object(at, row, ("checker", "url", "theorem", "commit", *VERIFY_STEPS, "note"))
        for key in ("checker", "url", "theorem"):
            expect_text(at.key(key), row[key])
        expect_text(at.key("commit"), row["commit"], nullable=True)
        for step in VERIFY_STEPS:
            # Checked against the states meta.states declares, so a value the page's
            # legend does not explain stops the run (exit 2).
            expect_one_of(at.key(step), row[step], declared)
        expect_text(at.key("note"), row["note"], nullable=True)


def expect_id_list(where: Where, value: object) -> list:
    """A possibly empty list of non-empty strings, none repeated."""
    items = expect_list(where, value, nonempty=False)
    for i, item in enumerate(items):
        expect_text(where.at(i), item)
    if len(set(items)) != len(items):
        raise where.fail("an id is listed twice")
    return items


def validate_checking_taken_in(where: Where, data: object) -> None:
    expect_object(where, data, ("meta", "milestones", "tasks"))
    meta_at = where.key("meta")
    meta = expect_object(meta_at, data["meta"], ("what", "repository", "repository_url",
                                                 "file", "file_url", "page_url", "commit",
                                                 "group", "taken_in"))
    for key in ("what", "repository", "repository_url", "file", "file_url", "page_url",
                "commit", "group"):
        expect_text(meta_at.key(key), meta[key])
    expect_date(meta_at.key("taken_in"), meta["taken_in"])
    for index, row in enumerate(expect_list(where.key("milestones"), data["milestones"])):
        at = where.key("milestones").at(index)
        expect_object(at, row, ("id", "title", "true_when", "reached_by", "note"))
        for key in ("id", "title", "true_when"):
            expect_text(at.key(key), row[key])
        expect_id_list(at.key("reached_by"), row["reached_by"])
        expect_text(at.key("note"), row["note"], nullable=True)
    for index, row in enumerate(expect_list(where.key("tasks"), data["tasks"])):
        at = where.key("tasks").at(index)
        expect_object(at, row, ("id", "subgroup", "what", "state", "covered_by", "related",
                                "note"))
        for key in ("id", "subgroup", "what"):
            expect_text(at.key(key), row[key])
        expect_one_of(at.key("state"), row["state"], TAKEN_IN_STATES)
        expect_id_list(at.key("covered_by"), row["covered_by"])
        expect_id_list(at.key("related"), row["related"])
        expect_text(at.key("note"), row["note"], nullable=True)


VALIDATORS = {
    "milestones": validate_milestones,
    "upstream": validate_upstream,
    "verification": validate_verification,
    "checking-taken-in": validate_checking_taken_in,
}


def cell(value: object) -> str:
    """One Markdown table cell: never empty, never containing a raw pipe or newline."""
    if value is None:
        return "-"
    text = " ".join(str(value).split())
    if not text:
        return "-"
    return text.replace("|", "\\|")


def table(headers: list[str], rows: list[list[object]]) -> list[str]:
    """A GitHub-flavoured Markdown table as a list of lines."""
    out = ["| " + " | ".join(headers) + " |"]
    out.append("|" + "|".join("---" for _ in headers) + "|")
    for row in rows:
        if len(row) != len(headers):
            raise DataError(f"row has {len(row)} cells, want {len(headers)}: {row!r}")
        out.append("| " + " | ".join(cell(v) for v in row) + " |")
    return out


def page(path: str, depth: int, anchor: str = "") -> str:
    """A link to a repository file, written as its path from the root, that
    resolves from a file `depth` directories down (README.md is 0, docs/*.md 1)."""
    if depth == 1 and path.startswith("docs/"):
        target = path[len("docs/"):]
    else:
        target = "../" * depth + path
    return f"[{path}]({target}{'#' + anchor if anchor else ''})"


def link(name: str, url: str | None) -> str:
    return f"[{name}]({url})" if url else name


def github_anchor(heading: str) -> str:
    """The anchor GitHub derives from a heading's text: lowercase, every character
    that is not a letter, digit, space, hyphen or underscore dropped, spaces turned
    to hyphens. Plain string functions, not a pattern."""
    kept = "".join(ch for ch in heading.strip().lower()
                   if ch.isalnum() or ch in " -_")
    return kept.replace(" ", "-")


def unfenced_lines(text: str):
    """(line number, left-stripped line) for every line outside a fenced code block."""
    fence = ""
    for number, line in enumerate(text.split("\n"), 1):
        stripped = line.lstrip()
        if fence:
            if (stripped.startswith(fence)
                    and not stripped[len(fence):].strip(fence[0]).strip()):
                fence = ""
            continue
        if stripped.startswith(("```", "~~~")):
            char = stripped[0]
            fence = char * (len(stripped) - len(stripped.lstrip(char)))
            continue
        yield number, stripped


def heading_text(line: str) -> str | None:
    """The text of an ATX heading line (`## Title`), or None if it is not one."""
    hashes = len(line) - len(line.lstrip("#"))
    if not 1 <= hashes <= 6:
        return None
    rest = line[hashes:]
    if rest and not rest.startswith((" ", "\t")):
        return None
    return rest.strip().rstrip("#").strip()


def stamp(sources: list[str]) -> list[str]:
    names = ", ".join(f"`data/{s}.json`" for s in sources)
    return ["", f"<sub>Generated from {names} by `scripts/render.py`.</sub>"]


def checked_milestones() -> dict:
    data = load("milestones")
    seen: set[str] = set()
    for m in data["milestones"]:
        if m["id"] in seen:
            raise DataError(f"data/milestones.json: the id {m['id']!r} appears twice")
        seen.add(m["id"])
        if m["state"] not in MILESTONE_STATES:
            raise DataError(f"data/milestones.json: {m['id']} has the unknown state "
                            f"{m['state']!r}")
        if m["state"] == "done" and not m.get("date"):
            raise DataError(f"data/milestones.json: {m['id']} is done but has no date")
        if m["state"] == "in progress" and not m.get("started"):
            raise DataError(f"data/milestones.json: {m['id']} is in progress but has no "
                            "started date")
    return data


def checked_upstream() -> dict:
    data = load("upstream")
    for row in data["checkers"]:
        if row["relation"] not in RELATIONS:
            raise DataError(f"data/upstream.json: {row['name']} has the unknown relation "
                            f"{row['relation']!r}")
    arena = data["arena"]
    counted = sum(len(f["members"]) for f in arena["families"])
    if counted != arena["checker_files"]:
        raise DataError(f"data/upstream.json: the arena families list {counted} checkers "
                        f"but checker_files says {arena['checker_files']}")
    names = [n for f in arena["families"] for n in f["members"]]
    repeated = sorted(n for n, k in Counter(names).items() if k > 1)
    if repeated:
        raise DataError(f"data/upstream.json: checkers in two families: {repeated}")
    return data


def checked_verification() -> dict:
    data = load("verification")
    if tuple(data["meta"]["steps"]) != VERIFY_STEPS:
        raise DataError("data/verification.json: meta.steps must list "
                        + ", ".join(VERIFY_STEPS) + " in that order")
    for row in data["rows"]:
        for step in VERIFY_STEPS:
            if row.get(step) not in VERIFY_STATES:
                raise DataError(f"data/verification.json: {row['checker']} step {step} "
                                f"has the unknown state {row.get(step)!r}")
    return data


def checked_taken_in() -> dict:
    """The taken-in checking work, cross-checked against data/milestones.json.

    Every milestone id in a task's covered_by and related lists must exist here; a task
    is never both covered by and related to one milestone; every reached_by id is a
    listed task; no task id and no taken-in milestone id repeats; no two section
    headings share a GitHub anchor (the page-wide check is in render_file).
    """
    data = load("checking-taken-in")
    ours = {m["id"] for m in checked_milestones()["milestones"]}
    tasks = [t["id"] for t in data["tasks"]]
    repeated = sorted(n for n, k in Counter(tasks).items() if k > 1)
    if repeated:
        raise DataError(f"data/checking-taken-in.json: tasks listed twice: {repeated}")
    taken = [m["id"] for m in data["milestones"]]
    repeated = sorted(n for n, k in Counter(taken).items() if k > 1)
    if repeated:
        raise DataError(f"data/checking-taken-in.json: milestones listed twice: {repeated}")
    anchors = [github_anchor(h) for h in checking_headings(data)]
    shared = sorted(n for n, k in Counter(anchors).items() if k > 1)
    if shared:
        raise DataError("data/checking-taken-in.json: two sections would share the "
                        f"heading anchor {shared}")
    for m in data["milestones"]:
        unknown = [t for t in m["reached_by"] if t not in tasks]
        if unknown:
            raise DataError(f"data/checking-taken-in.json: {m['id']} is reached by "
                            f"tasks not listed: {unknown}")
    for t in data["tasks"]:
        for key in ("covered_by", "related"):
            unknown = [i for i in t[key] if i not in ours]
            if unknown:
                raise DataError(f"data/checking-taken-in.json: {t['id']} {key} names "
                                f"milestones not in data/milestones.json: {unknown}")
        both = sorted(set(t["covered_by"]) & set(t["related"]))
        if both:
            raise DataError(f"data/checking-taken-in.json: {t['id']} is both covered by "
                            f"and related to {both}")
    return data


# --------------------------------------------------------------------------
# block renderers
#
# Each takes the depth of the file it is being rendered into and returns a list
# of lines. Registered in BLOCKS at the bottom.
# --------------------------------------------------------------------------


def proof_classes(arena: dict) -> tuple[int, int, int]:
    """Arena checkers counted by class: with a proof about the checker, partial
    verification, differential testing only. The three always sum to checker_files."""
    total = sum(len(f["members"]) for f in arena["families"])
    proved = sum(len(f["members"]) for f in arena["families"] if f["proved"])
    partial = sum(len(f["partial"]) for f in arena["families"])
    if total != arena["checker_files"] or proved + partial > total:
        raise DataError("data/upstream.json: the arena's proof classes do not add up")
    return proved, partial, total - proved - partial


def block_readme_milestones(depth: int) -> list[str]:
    """How many milestones are met of how many set, the most recently met with
    their date, and those in progress. The README changes exactly when one of
    those shown fields changes."""
    milestones = checked_milestones()["milestones"]
    met = [m for m in milestones if m["state"] == "done"]
    going = [m for m in milestones if m["state"] == "in progress"]
    waiting = [m for m in milestones if m["state"] == "not started"]
    out = [f"**{len(met)} of the {len(milestones)} milestones** set so far are met."]
    if met:
        latest = max(m["date"] for m in met)
        out.extend(["", f"The most recent, first met on {latest}:", ""])
        out.extend(f"- **{m['id']}**: {m['title']}" for m in met if m["date"] == latest)
    if going:
        out.extend(["", "In progress:", ""])
        out.extend(f"- **{m['id']}**: {m['title']}" for m in going)
    if waiting:
        out.extend(["", f"Not started ({len(waiting)}): "
                    + ", ".join(m["id"] for m in waiting) + "."])
    out.append("")
    out.append(f"Pass conditions and dates: {page('docs/progress.md', depth, 'milestones')}.")
    out.extend(stamp(["milestones"]))
    return out


def block_progress_status(depth: int) -> list[str]:
    milestones = checked_milestones()
    upstream = checked_upstream()
    verification = checked_verification()
    taken_in = checked_taken_in()

    counts = Counter(m["state"] for m in milestones["milestones"])
    taken_states = Counter(t["state"] for t in taken_in["tasks"])
    steps = Counter(row[s] for row in verification["rows"] for s in VERIFY_STEPS)
    relations = Counter(row["relation"] for row in upstream["checkers"])
    arena = upstream["arena"]
    proved, partial, differential = proof_classes(arena)

    rows: list[list[object]] = [
        ["Milestones", len(milestones["milestones"]),
         ", ".join(f"{counts.get(s, 0)} {s}" for s in MILESTONE_STATES if counts.get(s)),
         page("docs/progress.md", depth, "milestones")],
        [f"Checks of upstream's claims (step results across {len(verification['rows'])} "
         "checkers)",
         len(verification["rows"]) * len(VERIFY_STEPS),
         ", ".join(f"{steps.get(s, 0)} {s}" for s in VERIFY_STATES if steps.get(s)),
         page("docs/verification.md", depth)],
        ["Related projects followed", len(upstream["checkers"]),
         ", ".join(f"{relations.get(r, 0)} {r}" for r in RELATIONS if relations.get(r)),
         page("docs/upstream.md", depth)],
        ["Lean Kernel Arena checkers", arena["checker_files"],
         f"{proved} with a proof about the checker, {partial} partial verification, "
         f"{differential} differential only",
         page("docs/upstream.md", depth, "the-lean-kernel-arena")],
        [f"Checking tasks of the Principia formalization tracked here (states as its "
         f"roadmap records them at `{taken_in['meta']['commit']}`)",
         len(taken_in["tasks"]),
         ", ".join(f"{taken_states.get(s, 0)} {s}" for s in TAKEN_IN_STATES
                   if taken_states.get(s)),
         page("docs/progress.md", depth, "checking-work-for-the-principia-formalization")],
    ]
    # The latest of the four files' dates: the summary is as new as its newest source.
    latest = max(milestones["meta"]["as_of"], verification["meta"]["as_of"],
                 upstream["meta"]["as_of"], taken_in["meta"]["taken_in"])
    out = [f"As of **{latest}**.", ""]
    out.extend(table(["What", "Count", "Breakdown", "Detail"], rows))
    out.extend(stamp(["milestones", "verification", "upstream", "checking-taken-in"]))
    return out


def ids_cell(ids: list[str]) -> str | None:
    return ", ".join(ids) if ids else None


def checking_others(data: dict) -> list[str]:
    """The taken-in tasks that reach neither taken-in milestone, in file order."""
    reached = {i for m in data["milestones"] for i in m["reached_by"]}
    return [t["id"] for t in data["tasks"] if t["id"] not in reached]


def checking_headings(data: dict) -> list[str]:
    """The section headings block_progress_checking renders, in order."""
    headings = [m["title"] for m in data["milestones"]]
    if checking_others(data):
        headings.append(OTHER_CHECKING_HEADING)
    return headings


def block_quote(text: str) -> list[str]:
    """A Markdown block quote of text, every line prefixed, blank lines included.
    CRLF and lone CR are read as line breaks first, as a re-read of the page reads them,
    so a render and the --check after it agree."""
    lines = text.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    return [f"> {line}" if line else ">" for line in lines]


def block_progress_checking(depth: int) -> list[str]:
    """One headed section per taken-in milestone, titled exactly as that milestone, and
    one for the taken-in tasks that reach neither. Each lists its tasks with the state
    the source roadmap records and this record's milestones that cover or relate to it."""
    data = checked_taken_in()
    meta = data["meta"]
    tasks = {t["id"]: t for t in data["tasks"]}
    source =(f"{link(meta['file'], meta['file_url'])} of "
              f"{link(meta['repository'], meta['repository_url'])} at commit "
              f"`{meta['commit']}`")
    out = [meta["what"], "",
           (f"Source: {source}, group {link(meta['group'], meta['page_url'])}, "
            f"taken in on {meta['taken_in']}. The milestone ids in the last columns are "
            f"this record's own ({page('docs/progress.md', depth, 'milestones')}).")]

    def section(heading: str, intro: list[str], ids: list[str]) -> None:
        out.extend(["", f"### {heading}", ""])
        out.extend(intro)
        out.extend(table(["Task", "What", "Subgroup there", f"State there at "
                          f"`{meta['commit']}`", "Covered here by", "Related here",
                          "Notes"],
                         [[f"`{t['id']}`", t["what"], t["subgroup"], t["state"],
                           ids_cell(t["covered_by"]), ids_cell(t["related"]), t["note"]]
                          for t in (tasks[i] for i in ids)]))

    for m in data["milestones"]:
        intro = [f"That roadmap's milestone `{m['id']}`. As it states it, the milestone "
                 "holds when:", "", *block_quote(m["true_when"]), ""]
        if m["note"]:
            intro.extend([m["note"], ""])
        intro.extend(["The tasks that reach it there:", ""])
        section(m["title"], intro, m["reached_by"])
    others = checking_others(data)
    if others:
        section(OTHER_CHECKING_HEADING,
                [f"The tasks of {meta['group']} that reach neither milestone above.", ""],
                others)
    out.extend(stamp(["checking-taken-in"]))
    return out


def block_progress_milestones(depth: int) -> list[str]:
    milestones = checked_milestones()
    out = [milestones["meta"]["what"], ""]
    out.extend(table(["", "Milestone", "Pass condition", "State", "First met", "Started",
                      "Evidence", "Notes"],
                     [[m["id"], m["title"], m["pass"], m["state"], m.get("date"),
                       m.get("started"), m["evidence"], m.get("note")]
                      for m in milestones["milestones"]]))
    out.extend(stamp(["milestones"]))
    return out


def block_upstream_checkers(depth: int) -> list[str]:
    upstream = checked_upstream()
    out = [upstream["meta"]["measured"], ""]
    out.extend(table(["Project", "What its repository states", "What it trusts",
                      "Last commit", "Licence", "Relation here", "Notes"],
                     [[link(r["name"], r["url"]), r["claim"], r["trusts"],
                       f"`{r['sha']}`, {r['date']}", r.get("licence"), r["relation"],
                       r.get("note")]
                      for r in upstream["checkers"]]))
    out.append("")
    out.extend(table(["Relation", "Means"],
                     [[k, v] for k, v in upstream["meta"]["relations"].items()]))
    out.extend(stamp(["upstream"]))
    return out


def proof_cell(family: dict) -> str:
    """yes, no, or which members are partial verification and which have no proof."""
    if family["proved"]:
        return "yes"
    if not family["partial"]:
        return "no"
    rest = [m for m in family["members"] if m not in family["partial"]]
    text = "partial verification: " + ", ".join(family["partial"])
    return text + (f"; no: {', '.join(rest)}" if rest else "")


def block_upstream_families(depth: int) -> list[str]:
    upstream = checked_upstream()
    arena = upstream["arena"]
    proved = [f["name"] for f in arena["families"] if f["proved"]]
    partial = [n for f in arena["families"] for n in f["partial"]]
    if proved:
        noun = "family has" if len(proved) == 1 else "families have"
        proof = f"Only the {', '.join(proved)} {noun} a proof about the checker"
    else:
        proof = "No family has a proof about the checker"
    if partial:
        verb = "is" if len(partial) == 1 else "are"
        proof += f"; {', '.join(partial)} {verb} partial verification"
    proof += "; the others are checked by differential testing only."
    counts = proof_classes(arena)
    out = [(f"{link(arena['name'], arena['url'])}: last commit `{arena['sha']}`, "
            f"{arena['date']}; {arena['checker_files']} checker files. {arena['what']} "
            f"{proof} By class: {counts[0]} with a proof about the checker, {counts[1]} "
            f"partial verification, {counts[2]} differential only."), ""]
    out.extend(table(["Family", "Checkers", "Proof about the checker", "Members", "Notes"],
                     [[f["name"], len(f["members"]), proof_cell(f),
                       ", ".join(f["members"]), f.get("note")]
                      for f in arena["families"]]))
    out.extend(stamp(["upstream"]))
    return out


def block_verification_summary(depth: int) -> list[str]:
    """One sentence per checker on where our own runs stand, drawn from the data so
    that no hand-written page can say "every step pending" after a step has run."""
    verification = checked_verification()
    parts = []
    for row in verification["rows"]:
        name = row["checker"] + (f" at `{row['commit']}`" if row.get("commit") else "")
        # Results first, then what is still pending.
        order = [s for s in VERIFY_STATES if s != "pending"] + ["pending"]
        by_state = [(state, [s for s in VERIFY_STEPS if row[s] == state])
                    for state in order]
        by_state = [(state, steps) for state, steps in by_state if steps]
        if len(by_state) == 1:
            parts.append(f"{name}: every step {by_state[0][0]}")
        else:
            parts.append(f"{name}: " + "; ".join(f"{', '.join(steps)} {state}"
                                                 for state, steps in by_state))
    return [f"Our own runs, as of {verification['meta']['as_of']} "
            f"({page('docs/verification.md', depth)}): " + ". ".join(parts) + "."]


def block_verification_table(depth: int) -> list[str]:
    verification = checked_verification()
    meta = verification["meta"]
    out = table(["Step", "Pass condition"], [[k, v] for k, v in meta["steps"].items()])
    out.append("")
    out.extend(table(["State", "Means"], [[k, v] for k, v in meta["states"].items()]))
    out.append("")
    out.append(f"As of **{meta['as_of']}**.")
    out.append("")
    out.extend(table(["Checker", "Main theorem", "Commit", *VERIFY_STEPS, "Notes"],
                     [[link(r["checker"], r["url"]), r["theorem"],
                       f"`{r['commit']}`" if r.get("commit") else None,
                       *(r[s] for s in VERIFY_STEPS), r.get("note")]
                      for r in verification["rows"]]))
    out.extend(stamp(["verification"]))
    return out


def chart_block(name: str):
    """The <picture> pair for one chart: GitHub shows the file matching its theme."""
    def block(depth: int) -> list[str]:
        alt, _ = charts.chart_specs(load)[name]
        prefix = "charts/" if depth == 1 else "../" * depth + "docs/charts/"
        return [
            "<picture>",
            f'  <source media="(prefers-color-scheme: dark)" srcset="{prefix}{name}-dark.svg">',
            (f'  <img alt="{escape(alt, quote=True)}" src="{prefix}{name}-light.svg" '
             'width="880">'),
            "</picture>",
        ]
    return block


BLOCKS = {
    "readme-milestones": block_readme_milestones,
    "progress-status": block_progress_status,
    "progress-milestones": block_progress_milestones,
    "progress-checking": block_progress_checking,
    "upstream-checkers": block_upstream_checkers,
    "upstream-families": block_upstream_families,
    "verification-summary": block_verification_summary,
    "verification-table": block_verification_table,
    "chart-milestones": chart_block("milestones"),
    "chart-upstream-families": chart_block("upstream-families"),
}

# Every file with generated regions, and exactly the blocks it must carry, in order. A
# marker removed, renamed, moved to another page or repeated fails the run, so a page
# cannot silently stop being checked.
TARGETS = {
    "README.md": ("chart-milestones", "readme-milestones"),
    "docs/progress.md": ("chart-milestones", "progress-status", "progress-milestones",
                         "progress-checking"),
    "docs/upstream.md": ("verification-summary", "upstream-checkers", "chart-upstream-families",
                         "upstream-families"),
    "docs/verification.md": ("verification-table",),
}


# --------------------------------------------------------------------------
# marker handling
# --------------------------------------------------------------------------


def marker_name(line: str, suffix: str) -> str | None:
    """The block name on a marker line, or None if this is not one.

    Fixed-string, not a pattern: a line either is exactly a marker or is not.
    The prefix is reserved: a line that begins with it but does not end with a
    complete start or end suffix is a marker error, not ordinary text, so a
    damaged marker cannot leave a stale region that --check passes over.
    """
    text = line.strip()
    if not text.startswith(START_PREFIX):
        return None
    if not text.endswith(START_SUFFIX) and not text.endswith(END_SUFFIX):
        raise DataError(f"malformed generated marker (a line beginning {START_PREFIX!r} "
                        f"must end {START_SUFFIX!r} or {END_SUFFIX!r}): {text!r}")
    if not text.endswith(suffix):
        return None
    name = text[len(START_PREFIX):-len(suffix)]
    if not name or any(ch.isspace() for ch in name):
        raise DataError(f"malformed generated marker: {text!r}")
    return name


def render_file(relative: str) -> str:
    """The file's content with every generated region replaced."""
    path = REPO / relative
    if not path.exists():
        raise DataError(f"missing target file: {relative}")
    original = path.read_text(encoding="utf-8")
    depth = len(Path(relative).parts) - 1

    out: list[str] = []
    lines = original.split("\n")
    index = 0
    seen: list[str] = []

    while index < len(lines):
        line = lines[index]
        name = marker_name(line, START_SUFFIX)
        if name is None:
            stray = marker_name(line, END_SUFFIX)
            if stray is not None:
                raise DataError(f"{relative}: end marker for {stray!r} with no start marker")
            out.append(line)
            index += 1
            continue

        if name not in BLOCKS:
            raise DataError(f"{relative}: unknown generated block {name!r}; "
                            f"known blocks: {', '.join(sorted(BLOCKS))}")
        if name in seen:
            raise DataError(f"{relative}: generated block {name!r} appears twice")
        seen.append(name)

        out.append(line)
        index += 1
        closed = False
        while index < len(lines):
            inner_start = marker_name(lines[index], START_SUFFIX)
            if inner_start is not None:
                raise DataError(f"{relative}: start marker for {inner_start!r} inside the "
                                f"open block {name!r} (nested or repeated start marker)")
            inner_end = marker_name(lines[index], END_SUFFIX)
            if inner_end == name:
                closed = True
                break
            if inner_end is not None:
                raise DataError(f"{relative}: end marker for {inner_end!r} inside the open "
                                f"block {name!r} (mismatched end marker)")
            index += 1
        if not closed:
            raise DataError(f"{relative}: generated block {name!r} is never closed")

        out.extend(BLOCKS[name](depth))
        out.append(lines[index])
        index += 1

    expected = TARGETS[relative]
    if tuple(seen) != expected:
        raise DataError(f"{relative}: generated blocks {seen} differ from the expected "
                        f"{list(expected)}")
    rendered = "\n".join(out)
    if "progress-checking" in expected:
        check_section_anchors(relative, rendered)
    return rendered


def check_section_anchors(relative: str, rendered: str) -> None:
    """Each section heading of the taken-in work, and the parent heading above them, has
    a GitHub anchor no other heading on its page has, so the links to it land on it and
    not on a namesake."""
    anchors = Counter(github_anchor(text) for _, line in unfenced_lines(rendered)
                      if (text := heading_text(line)) is not None)
    for heading in [CHECKING_PARENT_HEADING, *checking_headings(checked_taken_in())]:
        if anchors[github_anchor(heading)] == 0:
            raise DataError(f"{relative}: no heading on the page has the anchor "
                            f"#{github_anchor(heading)} of {heading!r}, which links point at")
        if anchors[github_anchor(heading)] != 1:
            raise DataError(f"{relative}: the section heading {heading!r} shares its anchor "
                            f"#{github_anchor(heading)} with another heading on the page")


def check_other_pages() -> None:
    """Refuse a marker line on a Markdown page that is not in TARGETS.

    Only TARGETS pages are rendered and checked, so a marker anywhere else would
    look generated and never be. A line beginning the reserved prefix on any other
    page at the root or under docs/ is exit 2, unless it sits in a fenced code block.
    """
    pages = sorted(REPO.glob("*.md")) + sorted((REPO / "docs").rglob("*.md"))
    for path in pages:
        relative = path.relative_to(REPO).as_posix()
        if relative in TARGETS:
            continue
        for number, text in unfenced_lines(path.read_text(encoding="utf-8")):
            if text.startswith(START_PREFIX):
                raise DataError(f"{relative}:{number}: a generated marker on a page that is "
                                "not in TARGETS, so it would never be rendered or checked")


def render_charts() -> dict[str, str]:
    """docs/charts/<name>-<theme>.svg -> its content, drawn from the data."""
    out = {}
    for name, (_, draw) in charts.chart_specs(load).items():
        for theme, colours in charts.THEMES.items():
            out[f"docs/charts/{name}-{theme}.svg"] = draw(colours)
    return out


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Render the generated tables in README.md and docs/, and the "
                    "charts in docs/charts/, from data/*.json.")
    parser.add_argument("--check", action="store_true",
                        help="render to memory and exit 1 if a file on disk differs; "
                             "writes nothing")
    parser.add_argument("--version", action="version",
                        version=f"render.py {VERSION} (released {RELEASED})")
    args = parser.parse_args(argv)

    try:
        check_other_pages()
        rendered = {name: render_file(name) for name in TARGETS}
        drawn = render_charts()
    except (DataError, charts.ChartError) as exc:
        print(f"render.py: {exc!s}", file=sys.stderr)
        return 2
    except (KeyError, ValueError, TypeError) as exc:
        # A missing field, a malformed date or a value of the wrong type in data/*.json.
        # Caught here so that exit 1 under --check means only "stale", never a crash.
        print(f"render.py: data error ({type(exc).__name__}): {exc!s}", file=sys.stderr)
        return 2

    unused = sorted(set(BLOCKS) - {b for blocks in TARGETS.values() for b in blocks})
    if unused:
        print("render.py: these blocks are defined but appear in no file, so a typo in a "
              "marker would go unnoticed: " + ", ".join(unused), file=sys.stderr)
        return 2

    strays = sorted(f"docs/charts/{p.name}" for p in CHARTS_DIR.glob("*.svg")
                    if f"docs/charts/{p.name}" not in drawn) if CHARTS_DIR.is_dir() else []
    if strays:
        print("render.py: these chart files are drawn from nothing in the data; remove "
              "them: " + ", ".join(strays), file=sys.stderr)
        return 2

    if args.check:
        drifted = []
        for name, content in drawn.items():
            path = REPO / name
            if not path.exists() or path.read_text(encoding="utf-8") != content:
                drifted.append(name)
                print(f"--- {name}: missing or not as drawn from the data")
        for name in TARGETS:
            current = (REPO / name).read_text(encoding="utf-8")
            if current != rendered[name]:
                drifted.append(name)
                diff = difflib.unified_diff(
                    current.split("\n"), rendered[name].split("\n"),
                    fromfile=f"{name} (on disk)", tofile=f"{name} (from data)",
                    lineterm="", n=1)
                for diff_line in diff:
                    print(diff_line)
        if drifted:
            print(file=sys.stderr)
            print(f"render.py --check: {len(drifted)} file(s) differ from the data: "
                  + ", ".join(drifted), file=sys.stderr)
            print("Run `python3 scripts/render.py` and commit the result.", file=sys.stderr)
            return 1
        print(f"render.py --check: {len(TARGETS)} page(s) and {len(drawn)} chart(s) match "
              "the data.")
        return 0

    changed = []
    CHARTS_DIR.mkdir(exist_ok=True)
    for name, content in drawn.items():
        path = REPO / name
        if not path.exists() or path.read_text(encoding="utf-8") != content:
            path.write_text(content, encoding="utf-8")
            changed.append(name)
    for name in TARGETS:
        path = REPO / name
        if path.read_text(encoding="utf-8") != rendered[name]:
            path.write_text(rendered[name], encoding="utf-8")
            changed.append(name)
    if changed:
        print(f"render.py: rewrote {len(changed)} file(s): " + ", ".join(changed))
    else:
        print(f"render.py: {len(TARGETS)} page(s) and {len(drawn)} chart(s) already match "
              "the data.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
