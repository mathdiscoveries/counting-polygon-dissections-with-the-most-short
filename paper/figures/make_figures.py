#!/usr/bin/env python3
"""Generate publication-quality 300-DPI figures from compute.py plot_data.json."""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path
from typing import Dict, List, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

FIG_DIR = Path(__file__).resolve().parent
PAPER_DIR = FIG_DIR.parent
sys.path.insert(0, str(PAPER_DIR))
import compute  # noqa: E402

NUMBERS_PATH = PAPER_DIR / "numbers.json"

# Palette: high-contrast print/screen safe
NAVY = "#1B2A4A"
SLATE = "#4A5568"
CORAL = "#C84B31"
TEAL = "#1F7A8C"
GOLD = "#D99B26"
AMBER = "#B45309"
LIGHT_BG = "#F8FAFC"
GRID_GRAY = "#CBD5E1"
PURPLE = "#6B46C1"


def poly_coords(n: int, radius: float = 1.0, start_angle: float = math.pi) -> Dict[int, Tuple[float, float]]:
    """Place vertex 0 at left (angle pi) and proceed clockwise around the convex n-gon."""
    coords: Dict[int, Tuple[float, float]] = {}
    for k in range(n):
        ang = start_angle - 2.0 * math.pi * k / n
        coords[k] = (radius * math.cos(ang), radius * math.sin(ang))
    return coords


def draw_polygon_base(
    ax: plt.Axes,
    coords: Dict[int, Tuple[float, float]],
    n: int,
    label_radius: float = 1.19,
    special_labels: Dict[int, str] | None = None,
    highlight_nodes: Dict[int, Tuple[str, str]] | None = None,
) -> None:
    xs = [coords[i][0] for i in range(n)] + [coords[0][0]]
    ys = [coords[i][1] for i in range(n)] + [coords[0][1]]
    ax.fill(xs, ys, color=LIGHT_BG, zorder=1)
    ax.plot(xs, ys, color=NAVY, linewidth=1.7, zorder=2)

    special_labels = special_labels or {}
    highlight_nodes = highlight_nodes or {}

    for i in range(n):
        x, y = coords[i]
        if i in highlight_nodes:
            fc, ec = highlight_nodes[i]
            ax.scatter([x], [y], s=78, facecolor=fc, edgecolor=ec, linewidth=1.6, zorder=6)
        else:
            ax.scatter([x], [y], s=32, facecolor="white", edgecolor=NAVY, linewidth=1.3, zorder=5)
        lx, ly = x * label_radius, y * label_radius
        lbl = special_labels.get(i, str(i))
        if len(lbl) > 2 and abs(x) > 0.7:
            lx = x * (label_radius + 0.14)
        weight = "bold" if i in highlight_nodes else "normal"
        col = highlight_nodes[i][1] if i in highlight_nodes else NAVY
        ax.text(lx, ly, lbl, ha="center", va="center", fontsize=8.5, fontweight=weight, color=col, zorder=7)


def make_hero(data: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(10.8, 3.05), dpi=300, gridspec_kw={"width_ratios": [1.05, 1.35]}
    )
    fig.patch.set_facecolor("white")

    # Panel A: 10-gon (m=5) alternating-slant ladder with optional rungs
    n = 10
    coords = poly_coords(n, radius=1.0, start_angle=math.pi)
    slants = [tuple(e) for e in data["ladder_m5_edges"]]
    rungs = [tuple(e) for e in data["ladder_m5_rungs"]]

    # Draw optional rungs (dashed teal)
    for u, v in rungs:
        ax1.plot(
            [coords[u][0], coords[v][0]],
            [coords[u][1], coords[v][1]],
            color=TEAL,
            linestyle=(0, (4, 3)),
            linewidth=1.55,
            alpha=0.85,
            zorder=3,
        )
    # Draw forced alternating slants (solid coral)
    for u, v in slants:
        ax1.plot(
            [coords[u][0], coords[v][0]],
            [coords[u][1], coords[v][1]],
            color=CORAL,
            linewidth=2.3,
            zorder=4,
        )

    draw_polygon_base(
        ax1,
        coords,
        n,
        label_radius=1.22,
        special_labels={0: "0 (u)", 5: "5 (v)"},
        highlight_nodes={0: ("#FDE68A", CORAL), 5: ("#FDE68A", CORAL)},
    )
    ax1.set_xlim(-1.52, 1.52)
    ax1.set_ylim(-1.35, 1.38)
    ax1.set_aspect("equal")
    ax1.axis("off")
    ax1.set_title("(a) Alternating-slant ladder on the 10-gon ($m = 5$)", fontsize=9.8, fontweight="bold", color=NAVY, pad=6)

    # Compact legend below/inside panel A
    from matplotlib.lines import Line2D
    handles_a = [
        Line2D([0], [0], color=CORAL, lw=2.3, label="Forced slants ($m-2 = 3$)"),
        Line2D([0], [0], color=TEAL, lw=1.55, ls="--", label="Free rungs (16 subsets)"),
    ]
    ax1.legend(
        handles=handles_a,
        loc="lower center",
        bbox_to_anchor=(0.5, -0.10),
        ncol=2,
        frameon=False,
        fontsize=7.8,
        handlelength=1.8,
        columnspacing=1.0,
    )

    # Panel B: Exact extremal count E(2m) vs formula m * 2^m for m = 2..8
    series = data["even_series"]
    ms = np.array([row["m"] for row in series])
    exact = np.array([row["exact_extremal"] for row in series])
    formula = np.array([row["formula_m_2m"] for row in series])

    ax2.axvspan(1.65, 3.55, color="#FEF3C7", alpha=0.55, zorder=0)
    ax2.axvline(3.55, color=AMBER, linestyle=":", linewidth=1.1, zorder=1)

    ax2.plot(ms, formula, linestyle="--", marker="s", markersize=5.2, color=SLATE, linewidth=1.4, label=r"Closed form $m \cdot 2^m$", zorder=3)
    ax2.plot(ms, exact, linestyle="-", marker="o", markersize=6.4, color=CORAL, linewidth=2.1, label=r"Exact count $E(2m)$", zorder=4)

    ax2.set_yscale("log")
    ax2.set_xlim(1.65, 8.45)
    ax2.set_ylim(1.25, 6500)
    ax2.set_xticks(ms)
    ax2.set_xticklabels([f"{m}\n({2*m}-gon)" for m in ms], fontsize=7.8)
    ax2.set_ylabel("Extremal dissections (log scale)", fontsize=8.8, color=NAVY)
    ax2.grid(True, which="major", axis="y", color=GRID_GRAY, linestyle="-", linewidth=0.6, alpha=0.7)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    # Clean data labels
    for m_val, ex_val, f_val in zip(ms, exact, formula):
        if m_val == 2:
            ax2.annotate(f"{ex_val}", (m_val, ex_val), xytext=(11, -3), textcoords="offset points", ha="left", va="center", fontsize=8.0, fontweight="bold", color=CORAL)
            ax2.annotate(f"{f_val}", (m_val, f_val), xytext=(0, 8), textcoords="offset points", ha="center", fontsize=7.5, color=SLATE)
        elif m_val == 3:
            ax2.annotate(f"{ex_val}", (m_val, ex_val), xytext=(10, -12), textcoords="offset points", ha="center", fontsize=7.8, fontweight="bold", color=CORAL)
            ax2.annotate(f"{f_val}", (m_val, f_val), xytext=(-9, 8), textcoords="offset points", ha="center", fontsize=7.5, color=SLATE)
        else:
            ax2.annotate(f"{ex_val:,}", (m_val, ex_val), xytext=(0, 8), textcoords="offset points", ha="center", fontsize=7.5, fontweight="bold", color=CORAL)

    ax2.text(2.6, 1950, "Small-case\noverlap\n($m = 2, 3$)", ha="center", va="top", fontsize=7.6, color=AMBER, fontweight="bold")
    ax2.text(5.75, 2.25, r"Unique extremal pair ($m \geq 4$): $E(2m) = m \cdot 2^m$", ha="center", va="bottom", fontsize=7.8, color=NAVY, bbox=dict(boxstyle="round,pad=0.25", fc="#F1F5F9", ec=GRID_GRAY, lw=0.8))

    ax2.legend(loc="lower right", frameon=True, facecolor="white", edgecolor=GRID_GRAY, fontsize=7.8, bbox_to_anchor=(0.99, 0.27))
    ax2.set_title("(b) Exact count of maximizing $2m$-gon dissections vs. $m \\cdot 2^m$", fontsize=9.8, fontweight="bold", color=NAVY, pad=6)

    fig.tight_layout(w_pad=1.8)
    out = FIG_DIR / "hero_alternating_ladders.png"
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.08)
    plt.close(fig)
    print("Wrote", out)


def make_body_figure(data: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.35), dpi=300)
    fig.patch.set_facecolor("white")

    # Panel A: Hexagon (m=3) double-counted single long diagonal {1, 4}
    n6 = 6
    c6 = poly_coords(n6, radius=1.0, start_angle=math.pi)
    # Single diagonal (1, 4)
    ax1.plot([c6[1][0], c6[4][0]], [c6[1][1], c6[4][1]], color=CORAL, linewidth=2.6, zorder=4)
    # Dashed connectors indicating the two antipodal extremal pairs (0,3) and (2,5)
    ax1.plot([c6[0][0], c6[3][0]], [c6[0][1], c6[3][1]], color=TEAL, linestyle=":", linewidth=1.4, alpha=0.85, zorder=2)
    ax1.plot([c6[2][0], c6[5][0]], [c6[2][1], c6[5][1]], color=PURPLE, linestyle=":", linewidth=1.4, alpha=0.85, zorder=2)

    draw_polygon_base(
        ax1,
        c6,
        n6,
        label_radius=1.20,
        special_labels={0: "0", 1: "1", 2: "2", 3: "3", 4: "4", 5: "5"},
        highlight_nodes={
            0: ("#CCFBF1", TEAL),
            3: ("#CCFBF1", TEAL),
            2: ("#EDE9FE", PURPLE),
            5: ("#EDE9FE", PURPLE),
        },
    )
    ax1.text(
        0.0,
        -1.38,
        "Diagonal $\\{1,4\\}$ attains $F_4 = 3$ for both $(0,3)$ and $(2,5)$\n3 long diagonals overlap $\\Rightarrow 3 \\cdot 8 - 3 = 21$",
        ha="center",
        va="top",
        fontsize=8.1,
        color=NAVY,
        bbox=dict(boxstyle="round,pad=0.3", fc="#F8FAFC", ec=GRID_GRAY, lw=0.8),
    )
    ax1.set_xlim(-1.45, 1.45)
    ax1.set_ylim(-1.72, 1.35)
    ax1.set_aspect("equal")
    ax1.axis("off")
    ax1.set_title("(a) Hexagon overlap defect at $m = 3$", fontsize=9.8, fontweight="bold", color=NAVY, pad=6)

    # Panel B: Decagon (m=5) opposite-middle shortcut proving uniqueness (Lemma 4)
    n10 = 10
    c10 = poly_coords(n10, radius=1.0, start_angle=math.pi)
    slants = [tuple(e) for e in data["ladder_m5_edges"]]
    shortcut = data["m5_shortcut_path"]
    sc_dist = data["m5_shortcut_dist"]

    # Draw slants (muted coral)
    for u, v in slants:
        ax2.plot([c10[u][0], c10[v][0]], [c10[u][1], c10[v][1]], color=CORAL, linewidth=1.7, alpha=0.55, zorder=3)

    # Highlight the 3-step shortcut 2 -> 3 -> 6 -> 7 in bold teal
    for i in range(len(shortcut) - 1):
        u, v = shortcut[i], shortcut[i + 1]
        ax2.plot([c10[u][0], c10[v][0]], [c10[u][1], c10[v][1]], color=TEAL, linewidth=3.1, zorder=5)

    draw_polygon_base(
        ax2,
        c10,
        n10,
        label_radius=1.21,
        special_labels={0: "0 (u)", 5: "5 (v)", 2: "2 (u')", 7: "7 (v')"},
        highlight_nodes={
            0: ("#FDE68A", CORAL),
            5: ("#FDE68A", CORAL),
            2: ("#CCFBF1", TEAL),
            7: ("#CCFBF1", TEAL),
        },
    )
    ax2.text(
        0.0,
        -1.38,
        f"Middle pair $(2,7)$: $2\\to 3\\to 8\\to 7$ (likewise $(4,9)$: $4\\to 3\\to 8\\to 9$)\nBoth have distance {sc_dist} < 5 $\\Rightarrow$ unique extremal pair $(0,5)$",
        ha="center",
        va="top",
        fontsize=8.0,
        color=NAVY,
        bbox=dict(boxstyle="round,pad=0.3", fc="#F8FAFC", ec=GRID_GRAY, lw=0.8),
    )
    ax2.set_xlim(-1.55, 1.55)
    ax2.set_ylim(-1.72, 1.35)
    ax2.set_aspect("equal")
    ax2.axis("off")
    ax2.set_title("(b) Spine shortcut ruling out second pairs ($m = 5$)", fontsize=9.8, fontweight="bold", color=NAVY, pad=6)

    fig.tight_layout(w_pad=1.6)
    out = FIG_DIR / "hexagon_and_shortcut.png"
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.08)
    plt.close(fig)
    print("Wrote", out)


def make_transfer_rungs_figure(data: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.8, 3.10), dpi=300, gridspec_kw={"width_ratios": [1.08, 1.05]})
    fig.patch.set_facecolor("white")

    # Panel A: Layer-by-layer Stern transfer trace on 10-gon (m=5)
    layers = np.array([1, 2, 3, 4, 5])
    alt_sums = np.array([x + y for x, y in data["alt_m5_layers"]] + [data["alt_m5_layers"][-1][0] + data["alt_m5_layers"][-1][1]])
    same_sums = np.array([x + y for x, y in data["same_m5_layers"]] + [data["same_m5_layers"][-1][0] + data["same_m5_layers"][-1][1]])
    # Show layer-i totals x_i + y_i for i = 1..4 (note at i=4, x_4+y_4 = sigma(u,v) = 8 vs 5!)
    xs_l = np.array([1, 2, 3, 4])
    alt_s = np.array([x + y for x, y in data["alt_m5_layers"]])
    same_s = np.array([x + y for x, y in data["same_m5_layers"]])

    ax1.plot(xs_l, alt_s, marker="o", markersize=6.8, linewidth=2.3, color=CORAL, label="Alternating slants ($\\sigma = F_6 = 8$)", zorder=4)
    ax1.plot(xs_l, same_s, marker="s", markersize=6.0, linewidth=2.0, linestyle="--", color=TEAL, label="Same-direction slants ($\\sigma = 5$)", zorder=3)

    for i, ((ax_v, ay_v), (sx_v, sy_v)) in enumerate(zip(data["alt_m5_layers"], data["same_m5_layers"]), 1):
        ax1.annotate(f"({ax_v},{ay_v})\nsum={ax_v+ay_v}", (i, ax_v + ay_v), xytext=(0, 10), textcoords="offset points", ha="center", va="bottom", fontsize=7.5, fontweight="bold", color=CORAL)
        if i >= 3:
            ax1.annotate(f"({sx_v},{sy_v})\nsum={sx_v+sy_v}", (i, sx_v + sy_v), xytext=(0, -16), textcoords="offset points", ha="center", va="top", fontsize=7.4, color=TEAL)

    ax1.set_xlim(0.65, 4.45)
    ax1.set_ylim(0.5, 10.6)
    ax1.set_xticks(xs_l)
    ax1.set_xticklabels([f"Layer {i}" for i in xs_l], fontsize=8.0)
    ax1.set_ylabel("Layer sum $x_i + y_i$", fontsize=8.8, color=NAVY)
    ax1.grid(True, axis="y", color=GRID_GRAY, linewidth=0.6, alpha=0.7)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", edgecolor=GRID_GRAY, fontsize=7.5)
    ax1.set_title("(a) Stern transfer evolution on the 10-gon ($m = 5$)", fontsize=9.5, fontweight="bold", color=NAVY, pad=6)

    # Panel B: Binomial rung-count distribution E_j(2m) = 2m * C(m-1, j) for m = 4, 5
    h4 = data["rung_hist_m4"]
    h5 = data["rung_hist_m5"]
    js = np.arange(len(h5))
    w = 0.36
    bars5 = ax2.bar(js + w / 2, h5, width=w, color=CORAL, alpha=0.90, edgecolor=NAVY, linewidth=0.7, label="$m = 5$ (10-gon, total 160)")
    bars4 = ax2.bar(js[:len(h4)] - w / 2, h4, width=w, color=TEAL, alpha=0.88, edgecolor=NAVY, linewidth=0.7, label="$m = 4$ (8-gon, total 64)")

    for b in bars5:
        v = int(b.get_height())
        ax2.annotate(f"{v}", (b.get_x() + b.get_width() / 2, v), xytext=(0, 3), textcoords="offset points", ha="center", va="bottom", fontsize=7.6, fontweight="bold", color=CORAL)
    for b in bars4:
        v = int(b.get_height())
        ax2.annotate(f"{v}", (b.get_x() + b.get_width() / 2, v), xytext=(0, 3), textcoords="offset points", ha="center", va="bottom", fontsize=7.6, fontweight="bold", color=TEAL)

    ax2.set_xlim(-0.55, 4.6)
    ax2.set_ylim(0, 72)
    ax2.set_xticks(js)
    ax2.set_xticklabels(["0\n(rung-free)", "1", "2", "3\n($m=4$ tri.)", "4\n($m=5$ tri.)"], fontsize=7.5)
    ax2.set_xlabel("Number of horizontal rungs $j$", fontsize=8.5, color=NAVY)
    ax2.set_ylabel("Extremal dissections $2m\\binom{m-1}{j}$", fontsize=8.5, color=NAVY)
    ax2.grid(True, axis="y", color=GRID_GRAY, linewidth=0.6, alpha=0.7)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.legend(loc="upper right", frameon=True, facecolor="white", edgecolor=GRID_GRAY, fontsize=7.5)
    ax2.set_title("(b) Binomial rung decomposition ($m = 4, 5$)", fontsize=9.5, fontweight="bold", color=NAVY, pad=6)

    fig.tight_layout(w_pad=1.6)
    out = FIG_DIR / "transfer_and_rungs.png"
    fig.savefig(out, dpi=300, bbox_inches="tight", pad_inches=0.08)
    plt.close(fig)
    print("Wrote", out)


def main() -> None:
    vals = json.loads(NUMBERS_PATH.read_text())["values"]
    def get_int(key: str) -> int:
        return int(vals[key]["raw"])

    even_series = []
    for m in range(2, 9):
        n = 2 * m
        ex = get_int(f"ext_count_n{n}") if m <= 5 else get_int(f"global_count_m{m}")
        even_series.append({
            "m": m,
            "n": n,
            "fib_max": get_int(f"fib_m{m}"),
            "formula_m_2m": m * (1 << m),
            "exact_extremal": ex,
            "fixed_pair": get_int(f"fp_count_m{m}"),
        })

    data = {
        "even_series": even_series,
        "ladder_m5_edges": [list(e) for e in compute.build_alt_ladder(5, 0, 0, 0)],
        "ladder_m5_rungs": [[1, 9], [2, 8], [3, 7], [4, 6]],
        "m5_shortcut_path": [2, 3, 8, 7],
        "m5_shortcut_dist": get_int("shortcut_m5_dist"),
        "alt_m5_layers": [(get_int(f"alt_m5_l{i}_x"), get_int(f"alt_m5_l{i}_y")) for i in range(1, 5)],
        "same_m5_layers": [(get_int(f"same_m5_l{i}_x"), get_int(f"same_m5_l{i}_y")) for i in range(1, 5)],
        "rung_hist_m4": [get_int(f"rung_hist_m4_j{j}") for j in range(4)],
        "rung_hist_m5": [get_int(f"rung_hist_m5_j{j}") for j in range(5)],
    }
    make_hero(data)
    make_body_figure(data)
    make_transfer_rungs_figure(data)


if __name__ == "__main__":
    main()
