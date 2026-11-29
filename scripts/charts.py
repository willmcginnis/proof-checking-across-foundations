"""Draw the progress charts under docs/charts/ from data/*.json, as SVG text.

Each chart is drawn twice, once for GitHub's light theme and once for its dark
theme; the Markdown pages show the pair through a <picture> element. Nothing is
drawn from anything but the data files, and render.py --check compares these
files exactly as it compares the generated tables.

Colours have one meaning each across every chart:

    state   done = green, in progress = blue, not started = gray,
            superseded = pale gray
    checker has a proof about the checker = green,
            partial verification = amber,
            checked by differential testing only = violet

Besides colour: every chart has a legend; state tiles carry a glyph (filled
disc = done, half disc = in progress, ring = not started, slashed ring =
superseded); bars print their counts; and every figure is also in a table on
the page that shows the chart.

Standard library only. Output is a pure function of the data files: no clock,
no randomness, no dependence on the machine, so it is the same wherever it is
rendered. Text widths are estimated, not measured, so labels are placed with
generous room rather than packed to the edge.
"""

from __future__ import annotations

import datetime
from collections import Counter
from collections.abc import Callable
from html import escape

VERSION = "1.1.1"
RELEASED = "2026-11-29"

WIDTH = 880
TICK_GAP = 60  # px between date labels on a time axis
FONT = "system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif"

# GitHub's own page surfaces, so a chart sits flush on the page in each theme.
THEMES = {
    "light": {
        "surface": "#ffffff", "ink": "#1f2328", "ink2": "#59636e",
        "grid": "#e7e7e7", "axis": "#c2c2c2",
        "done": "#008a17", "in progress": "#257de0", "not started": "#9c9c9c",
        "superseded": "#c4c4c4",
        "proved": "#008a17", "partial": "#b35c00", "differential": "#6a4ce2",
    },
    "dark": {
        "surface": "#0d1117", "ink": "#f0f6fc", "ink2": "#9198a1",
        "grid": "#262c36", "axis": "#474747",
        "done": "#0aac23", "in progress": "#338ced", "not started": "#8b949e",
        "superseded": "#484f58",
        "proved": "#0aac23", "partial": "#e0902e", "differential": "#9887ef",
    },
}

STATES = ("done", "in progress", "not started", "superseded")

LABEL_INKS = ("#ffffff", "#0b0b0b")


class ChartError(Exception):
    """A data shape the charts cannot draw."""


# --------------------------------------------------------------------------
# primitives
# --------------------------------------------------------------------------


def luminance(hex_colour: str) -> float:
    """WCAG relative luminance of a #rrggbb colour."""
    channels = [int(hex_colour[i:i + 2], 16) / 255 for i in (1, 3, 5)]
    linear = [c / 12.92 if c <= 0.04045 else ((c + 0.055) / 1.055) ** 2.4 for c in channels]
    return 0.2126 * linear[0] + 0.7152 * linear[1] + 0.0722 * linear[2]


def contrast(a: str, b: str) -> float:
    high, low = sorted((luminance(a), luminance(b)), reverse=True)
    return (high + 0.05) / (low + 0.05)


def ink_on(fill: str) -> str:
    """White or near-black, whichever reads better on a fill."""
    return max(LABEL_INKS, key=lambda ink: contrast(ink, fill))


def text_width(text: str, size: float) -> float:
    """A deliberately generous estimate of rendered text width."""
    return len(text) * size * 0.58


def wrap(text: str, size: float, width: float) -> list[str]:
    """Word-wrap text to a width; a single long word keeps its own line."""
    lines: list[str] = []
    line = ""
    for word in text.split():
        candidate = f"{line} {word}".strip()
        if line and text_width(candidate, size) > width:
            lines.append(line)
            line = word
        else:
            line = candidate
    if line:
        lines.append(line)
    return lines


def label(x: float, y: float, text: str, fill: str, size: float = 12,
          anchor: str = "start", weight: str = "normal") -> str:
    return (f'<text x="{x:.1f}" y="{y:.1f}" fill="{fill}" font-size="{size}" '
            f'font-weight="{weight}" text-anchor="{anchor}">{escape(text)}</text>')


def rect(x: float, y: float, w: float, h: float, fill: str, radius: float = 0) -> str:
    return (f'<rect x="{x:.1f}" y="{y:.1f}" width="{max(w, 0):.1f}" '
            f'height="{h:.1f}" rx="{radius}" fill="{fill}"/>')


def glyph(cx: float, cy: float, state: str, colour: str, surface: str) -> str:
    """The shape that carries a state besides its colour."""
    r = 4.5
    if state == "done":
        return f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{r}" fill="{colour}"/>'
    ring = (f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{r - 0.75}" fill="{surface}" '
            f'stroke="{colour}" stroke-width="1.5"/>')
    if state == "in progress":
        half = (f'<path d="M{cx:.1f},{cy - r:.1f} A{r},{r} 0 0 1 {cx:.1f},{cy + r:.1f} Z" '
                f'fill="{colour}"/>')
        return ring + half
    if state == "superseded":
        slash = (f'<line x1="{cx - 3:.1f}" y1="{cy + 3:.1f}" x2="{cx + 3:.1f}" y2="{cy - 3:.1f}" '
                 f'stroke="{colour}" stroke-width="1.5"/>')
        return ring + slash
    if state == "not started":
        return ring
    raise ChartError(f"no shape for the state {state!r}")


def legend(x: float, y: float, entries: list[tuple[str, str, str | None]],
           theme: dict, glyphs: bool) -> tuple[list[str], float]:
    """One row of legend entries; returns the parts and the row's end x."""
    parts: list[str] = []
    for key, text, state in entries:
        if glyphs and state is not None:
            parts.append(glyph(x + 5, y - 4, state, theme[key], theme["surface"]))
        else:
            parts.append(rect(x, y - 9, 10, 10, theme[key], radius=2))
        parts.append(label(x + 16, y, text, theme["ink2"]))
        x += 16 + text_width(text, 12) + 18
    return parts, x


def document(title: str, description: str, height: float, body: list[str],
             theme: dict) -> str:
    head = (f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" '
            f'height="{height:.0f}" viewBox="0 0 {WIDTH} {height:.0f}" role="img" '
            f'font-family="{FONT}">')
    return "\n".join([
        head,
        f"<title>{escape(title)}</title>",
        f"<desc>{escape(description)}</desc>",
        rect(0, 0, WIDTH, height, theme["surface"]),
        *body,
        "</svg>",
        "",
    ])


def heading(title: str, subtitle: str, theme: dict) -> list[str]:
    return [label(16, 26, title, theme["ink"], size=15, weight="600"),
            label(16, 46, subtitle, theme["ink2"])]


# --------------------------------------------------------------------------
# the charts
# --------------------------------------------------------------------------


def state_parts(rows: list[dict]) -> list[tuple[str, int]]:
    counts = Counter(row["state"] for row in rows)
    unknown = set(counts) - set(STATES)
    if unknown:
        raise ChartError(f"state words the charts have no colour for: {sorted(unknown)}")
    return [(state, counts.get(state, 0)) for state in STATES]


def milestones_chart(milestones: dict, theme: dict) -> str:
    rows = milestones["milestones"]
    counts = state_parts(rows)
    as_of = datetime.date.fromisoformat(milestones["meta"]["as_of"])
    if any(m["state"] == "done" and not m.get("date") for m in rows):
        raise ChartError("a milestone marked done has no date")
    # The step line is history: every recorded first-met date counts, whatever the
    # milestone's state is now (a milestone met and later superseded was still met).
    met = []
    for m in rows:
        if m.get("date") and m["state"] not in ("done", "superseded"):
            raise ChartError(f"milestone {m['id']} has a first-met date but is "
                             f"{m['state']}, not met")
        if m.get("date"):
            when = datetime.date.fromisoformat(m["date"])
            if when > as_of:
                raise ChartError(f"milestone {m['id']} was first met on {when}, after the "
                                 f"snapshot date {as_of}")
            met.append(when)
    met.sort()
    if not met:
        raise ChartError("no milestone has been met, so there is nothing to plot")
    total = len(rows)
    done_now = sum(1 for m in rows if m["state"] == "done")
    body = heading(f"Milestones: {done_now} of the {total} set so far are met",
                   f"Each tile is one milestone, in the order they were set. "
                   f"As of {as_of.isoformat()}. From data/milestones.json.", theme)

    # The track: one tile per milestone.
    tile_w = (WIDTH - 32 - 2 * (total - 1)) / total
    y = 64
    for index, m in enumerate(rows):
        x = 16 + index * (tile_w + 2)
        state = m["state"]
        body.append(rect(x, y, tile_w, 26, theme[state], radius=4))
        ink = ink_on(theme[state])
        body.append(label(x + tile_w / 2, y + 17, m["id"], ink, size=11,
                          anchor="middle", weight="600"))
        body.append(glyph(x + tile_w / 2, y + 38, state, theme[state], theme["surface"]))
    entries = [(s, f"{s} ({n})", s) for s, n in counts if n]
    parts, _ = legend(16, y + 64, entries, theme, glyphs=True)
    body.extend(parts)

    # The step chart: milestones met, counted by the date each was first met.
    top, bottom, left, right = y + 96, y + 296, 56, WIDTH - 110
    if met[0] == datetime.date.min:
        # render.py refuses any date before 2000-01-01; this keeps the step back safe
        # for any other caller.
        raise ChartError(f"the first-met date {met[0]} is too early to plot")
    start = met[0] - datetime.timedelta(days=1)
    span = max((as_of - start).days, 1)

    def px(day: datetime.date) -> float:
        return left + (right - left) * (day - start).days / span

    def py(count: int) -> float:
        return bottom - (bottom - top) * count / total

    for tick in (t for t in range(0, total + 1, 5) if total - t >= 3 or t == total):
        body.append(f'<line x1="{left}" x2="{right}" y1="{py(tick):.1f}" y2="{py(tick):.1f}" '
                    f'stroke="{theme["grid"]}" stroke-width="1"/>')
        body.append(label(left - 8, py(tick) + 4, str(tick), theme["ink2"], size=11,
                          anchor="end"))
    body.append(f'<line x1="{left}" x2="{right}" y1="{py(total):.1f}" y2="{py(total):.1f}" '
                f'stroke="{theme["axis"]}" stroke-width="1"/>')
    body.append(label(right - 4, py(total) + 14, f"{total} set as of {as_of.isoformat()}",
                      theme["ink2"], size=11, anchor="end"))
    body.append(f'<line x1="{left}" x2="{right}" y1="{bottom}" y2="{bottom}" '
                f'stroke="{theme["axis"]}" stroke-width="1"/>')
    # Ticks on Mondays, thinned so labels stay at least TICK_GAP px apart as the
    # span grows; the as-of date is labelled unless a tick already sits too close.
    mondays = [start + datetime.timedelta(days=d) for d in range(span + 1)
               if (start + datetime.timedelta(days=d)).weekday() == 0]
    ticks: list[datetime.date] = []
    for day in mondays:
        if not ticks or px(day) - px(ticks[-1]) >= TICK_GAP:
            ticks.append(day)
    if not ticks or px(as_of) - px(ticks[-1]) >= TICK_GAP:
        ticks.append(as_of)
    for day in ticks:
        body.append(label(px(day), bottom + 18, f"{day:%b} {day.day}", theme["ink2"],
                          size=11, anchor="middle"))

    steps = sorted(Counter(met).items())
    points = [(px(start), py(0))]
    count = 0
    for when, added in steps:
        points.append((px(when), py(count)))
        count += added
        points.append((px(when), py(count)))
    points.append((px(as_of), py(count)))
    path = " ".join(f"{a:.1f},{b:.1f}" for a, b in points)
    area = f"{path} {px(as_of):.1f},{bottom} {px(start):.1f},{bottom}"
    body.append(f'<polygon points="{area}" fill="{theme["done"]}" fill-opacity="0.10"/>')
    body.append(f'<polyline points="{path}" fill="none" stroke="{theme["done"]}" '
                f'stroke-width="2" stroke-linejoin="round" stroke-linecap="round"/>')
    count = 0
    for when, added in steps:
        count += added
        body.append(f'<circle cx="{px(when):.1f}" cy="{py(count):.1f}" r="4" '
                    f'fill="{theme["done"]}" stroke="{theme["surface"]}" stroke-width="2"/>')
    body.append(label(px(as_of) + 8, py(count) + 4, f"{count} first met", theme["ink"],
                      size=12, weight="600"))
    body.append(label(16, top - 8, "Milestones first met, counted by date",
                      theme["ink2"], size=12))

    height = bottom + 34
    superseded = [m["id"] for m in rows if m["state"] == "superseded"]
    description = (f"{done_now} of {total} milestones met as of {as_of.isoformat()}. "
                   "First met, by date: "
                   + "; ".join(f"{when.isoformat()}: {added}" for when, added in steps)
                   + ". Not yet met: "
                   + ", ".join(f"{m['id']} ({m['state']})" for m in rows
                               if m["state"] not in ("done", "superseded")) + "."
                   + (f" Superseded: {', '.join(superseded)}." if superseded else ""))
    return document("Milestones", description, height, body, theme)


CLASS_WORDS = {
    "proved": "with a proof about the checker",
    "partial": "partial verification",
    "differential": "differential testing only",
}


def family_segments(family: dict) -> list[tuple[str, int]]:
    """A family's checkers by proof class, in bar order, omitting empty classes."""
    n = len(family["members"])
    if family["proved"] is True:
        return [("proved", n)]
    if family["proved"] is not False:
        raise ChartError(f"family {family['name']!r}: proved must be true or false")
    partial = len(family["partial"])
    return [(key, count) for key, count in (("partial", partial),
                                            ("differential", n - partial)) if count]


def families_chart(upstream: dict, theme: dict) -> str:
    """The Lean Kernel Arena's checkers, one bar per code family."""
    arena = upstream["arena"]
    families = arena["families"]
    total = sum(len(f["members"]) for f in families)
    largest = max(len(f["members"]) for f in families)
    body = heading(f"Lean Kernel Arena: {total} checkers, by code family",
                   f"Measured {upstream['meta']['as_of']} from the arena's checker files "
                   f"(last commit {arena['sha']}). From data/upstream.json.", theme)
    parts, _ = legend(16, 72, [("proved", "has a proof about the checker", None),
                               ("partial", "partial verification", None),
                               ("differential", "differential testing only", None)],
                      theme, glyphs=False)
    body.extend(parts)
    label_w, bar_x = 220, 236
    bar_room = WIDTH - bar_x - 60
    names_w = WIDTH - bar_x - 16
    y = 92.0
    lines: list[str] = []
    for family in families:
        n = len(family["members"])
        segments = family_segments(family)
        for i, line in enumerate(wrap(family["name"], 12, label_w - 16)):
            body.append(label(16, y + 15 + 14 * i, line, theme["ink"], weight="600"))
        w = bar_room * n / largest
        x = float(bar_x)
        for key, count in segments:
            seg_w = bar_room * count / largest
            body.append(rect(x, y + 2, seg_w, 20, theme[key],
                             radius=3 if len(segments) == 1 else 0))
            x += seg_w
        body.append(label(bar_x + w + 8, y + 16, str(n), theme["ink"], weight="600"))
        names = wrap(", ".join(family["members"]), 11, names_w)
        for i, line in enumerate(names):
            body.append(label(bar_x, y + 38 + 14 * i, line, theme["ink2"], size=11))
        y += 34 + 14 * len(names) + 8
        classes = ", ".join(f"{count} {CLASS_WORDS[key]}" for key, count in segments)
        lines.append(f"{family['name']}: {n} ({', '.join(family['members'])}; {classes})")
    description = (f"{total} arena checkers as of {upstream['meta']['as_of']}. "
                   + "; ".join(lines) + ".")
    return document("Lean Kernel Arena checkers by code family", description, y + 4,
                    body, theme)


# --------------------------------------------------------------------------
# entry point for render.py
# --------------------------------------------------------------------------


def chart_specs(load: Callable[[str], dict]) -> dict[str, tuple[str, Callable]]:
    """name -> (alt text, draw(theme) -> svg). `load` reads a data file by name."""
    milestones = load("milestones")
    upstream = load("upstream")

    met = sum(1 for m in milestones["milestones"] if m["state"] == "done")
    total = len(milestones["milestones"])
    families = upstream["arena"]["families"]
    checkers = sum(len(f["members"]) for f in families)
    proved = [f["name"] for f in families if f["proved"]]
    partial = [n for f in families for n in f["partial"]]
    if proved:
        noun = "family" if len(proved) == 1 else "families"
        marked = f"the {', '.join(proved)} {noun}, whose members have a proof about the checker"
    else:
        marked = "no family with a proof about the checker"
    if partial:
        marked += f", and {', '.join(partial)} as partial verification"
    return {
        "milestones": (
            (f"Milestone chart: tiles show each of the {total} milestones in the order set, "
             f"by its state now ({met} met); a step line counts milestones by the date each "
             "was first met. Every milestone is also in the table of docs/progress.md."),
            lambda theme: milestones_chart(milestones, theme)),
        "upstream-families": (
            (f"Bar chart: the Lean Kernel Arena's {checkers} checkers in {len(families)} "
             f"code families, marking {marked}. The same counts and names are in the "
             "family table of docs/upstream.md."),
            lambda theme: families_chart(upstream, theme)),
    }
