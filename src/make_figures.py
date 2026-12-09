#!/usr/bin/env python3
"""Generate 3 publication-quality vector PDF figures for the general-graph Tuza mad < 249/35 paper."""

import json
import math
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import numpy as np

ROOT = Path("/srv/work/lenovo-ym/hilo4-gen2/tuza_general_mad7/package")
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.2,
    "figure.dpi": 300,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

# Palette (colorblind-safe academic)
C_NAVY = "#1B365D"
C_TEAL = "#008080"
C_CORAL = "#D9534F"
C_GOLD = "#D99B26"
C_SLATE = "#4A5568"
C_LIGHT = "#EDF2F7"
C_GREEN = "#2E7D32"


def draw_graph(ax, pos, edges, highlight_edges=None, highlight_color=C_CORAL,
               node_colors=None, labels=None, title="", subtitle=""):
    highlight_set = {tuple(sorted(e)) for e in (highlight_edges or [])}
    for u, v in edges:
        x1, y1 = pos[u]
        x2, y2 = pos[v]
        if tuple(sorted((u, v))) in highlight_set:
            ax.plot([x1, x2], [y1, y2], color=highlight_color, lw=2.3, zorder=2)
        else:
            ax.plot([x1, x2], [y1, y2], color="#94A3B8", lw=1.15, zorder=1)
    for u, (x, y) in pos.items():
        fc = (node_colors or {}).get(u, C_NAVY)
        ax.scatter([x], [y], s=190, color=fc, edgecolors="white", linewidths=1.2, zorder=3)
        lbl = (labels or {}).get(u, str(u))
        ax.text(x, y, lbl, ha="center", va="center", color="white", fontsize=8, fontweight="bold", zorder=4)
    ax.set_title(title, pad=6, fontweight="bold", color="#1A202C")
    if subtitle:
        ax.text(0.5, -0.10, subtitle, transform=ax.transAxes, ha="center", va="top", fontsize=8.0, color=C_SLATE)
    ax.set_aspect("equal")
    ax.axis("off")
    xs = [p[0] for p in pos.values()]
    ys = [p[1] for p in pos.values()]
    pad = 0.35
    ax.set_xlim(min(xs) - pad, max(xs) + pad)
    ax.set_ylim(min(ys) - pad, max(ys) + pad)


# ============================================================================
# FIGURE 1: 1-Vertex Link Classification & Full-Link Clearing of W_4 (d=5,6,7)
# ============================================================================
fig, axes = plt.subplots(1, 3, figsize=(11.2, 3.6))

# Panel (a): W_4 Full-Link Clearing (|P|=4, |F|=8 = |E(W_4)|)
pos_w4 = {
    0: (0.0, 0.0),      # hub of W4
    1: (-0.85, 0.75),
    2: (0.85, 0.75),
    3: (0.85, -0.75),
    4: (-0.85, -0.75),
}
w4_edges = [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(4,1)]
# Shade the 2 internal triangles (0,1,2) and (0,3,4) and highlight the 2 star matching edges (1,4) and (2,3)
t1 = patches.Polygon([pos_w4[0], pos_w4[1], pos_w4[2]], closed=True, facecolor="#FEEBC8", alpha=0.75, zorder=0)
t2 = patches.Polygon([pos_w4[0], pos_w4[3], pos_w4[4]], closed=True, facecolor="#FEEBC8", alpha=0.75, zorder=0)
axes[0].add_patch(t1)
axes[0].add_patch(t2)
draw_graph(
    axes[0], pos_w4, w4_edges,
    highlight_edges=[(1,4), (2,3)], highlight_color=C_TEAL,
    node_colors={0: C_CORAL, 1: C_NAVY, 2: C_NAVY, 3: C_NAVY, 4: C_NAVY},
    labels={0: "h", 1: "1", 2: "2", 3: "3", 4: "4"},
    title=r"(a) Full-Link Clearing of $W_4$ ($d=5$)",
    subtitle=r"$|E(W_4)|=8 = 2\nu(W_4+v)$: $P=\{h12,h34,v14,v23\}$"
)

# Panel (b): The 2 surviving d=5 links (K5-e, K5) and 3 surviving d=6 links (K222, K6-e, K6)
ax_b = axes[1]
d_vals = [4, 5, 6, 7]
tot = [11, 34, 156, 1044]
star_surv = [0, 3, 4, 117]
full_surv = [0, 2, 3, 73]
x = np.arange(len(d_vals))
w = 0.27
b1 = ax_b.bar(x - w, tot, width=w, color="#CBD5E0", edgecolor=C_SLATE, lw=0.7, label="All atlas graphs")
b2 = ax_b.bar(x, star_surv, width=w, color=C_GOLD, edgecolor="#8B5E00", lw=0.7, label="Star-irreducible")
b3 = ax_b.bar(x + w, full_surv, width=w, color=C_NAVY, edgecolor="#0F203B", lw=0.7, label=r"$N[v]$-irreducible")
ax_b.set_yscale("symlog", linthresh=5)
ax_b.set_xticks(x)
ax_b.set_xticklabels([f"$d={d}$" for d in d_vals])
ax_b.set_ylabel("Non-isomorphic links (symlog)")
ax_b.set_title("(b) 1-Vertex Link Collapse ($d \\leq 7$)", fontweight="bold", color="#1A202C")
ax_b.grid(axis="y", ls="--", alpha=0.4)
for bar, val in zip(b2, star_surv):
    ax_b.text(bar.get_x() + bar.get_width()/2, val + (0.4 if val < 10 else val*0.12), str(val),
              ha="center", va="bottom", fontsize=7.5, color="#8B5E00", fontweight="bold")
for bar, val in zip(b3, full_surv):
    ax_b.text(bar.get_x() + bar.get_width()/2, val + (0.4 if val < 10 else val*0.12), str(val),
              ha="center", va="bottom", fontsize=7.5, color=C_NAVY, fontweight="bold")
ax_b.legend(loc="upper left", frameon=True, framealpha=0.95)
ax_b.set_ylim(0, 2600)

# Panel (c): Distribution of forced deg >= 8 neighbors across all 73 d=7 links (from k>=4 ONLY!)
ax_c = axes[2]
c7_bins = [4, 5, 6, 7]
c7_counts = [2, 15, 34, 22]
bars_c = ax_c.bar(c7_bins, c7_counts, width=0.55, color=[C_CORAL, C_GOLD, C_TEAL, C_NAVY],
                  edgecolor="#1A202C", lw=0.8)
ax_c.set_xticks(c7_bins)
ax_c.set_xticklabels([f"$\\geq {k}$" if k == 4 else f"${k}$" for k in c7_bins])
ax_c.set_xlabel(r"Forced $V_{\geq 8}$-neighbors of $v \in V_7$ ($k \geq 4$ only)")
ax_c.set_ylabel("Number of $d=7$ links (out of 73)")
ax_c.set_title(r"(c) Exact $c_7 = 4$ Floor Across All 73 Links", fontweight="bold", color="#1A202C")
ax_c.grid(axis="y", ls="--", alpha=0.4)
for bar, val in zip(bars_c, c7_counts):
    ax_c.text(bar.get_x() + bar.get_width()/2, val + 0.8, str(val), ha="center", va="bottom",
              fontsize=8.5, fontweight="bold", color="#1A202C")
ax_c.annotate(r"Only $K_{3,2,2}$ \& $K_7-K_3$", xy=(4, 2.5), xytext=(4.15, 19),
              arrowprops=dict(arrowstyle="->", color=C_CORAL, lw=1.1),
              fontsize=7.8, color=C_CORAL, fontweight="bold")
ax_c.set_ylim(0, 41)

plt.tight_layout()
plt.savefig(FIG_DIR / "fig1_general_links_and_clearing.pdf", bbox_inches="tight")
plt.close(fig)

# ============================================================================
# FIGURE 2: Heavy/Light Dichotomy at d=5, Pair/Core Collapse, and k>=4 (7,7)
# ============================================================================
fig, axes = plt.subplots(1, 2, figsize=(10.8, 3.8), gridspec_kw={"width_ratios": [1.05, 1.35]})

# Panel (a): K5-e Heavy vs Light schematic
ax = axes[0]
pos_k5e = {
    "v": (0.0, 0.0),
    "h1": (-1.1, 0.95),
    "h2": (0.0, 1.25),
    "h3": (1.1, 0.95),
    "l1": (-0.95, -0.95),
    "l2": (0.95, -0.95),
}
# Edges of K5-e + v
k5e_heavy_edges = [("v","h1"),("v","h2"),("v","h3")]
k5e_light_edges = [("v","l1"),("v","l2")]
link_e = [("h1","h2"),("h2","h3"),("h1","h3"),
          ("l1","h1"),("l1","h2"),("l1","h3"),
          ("l2","h1"),("l2","h2"),("l2","h3")]
for u, v in link_e:
    ax.plot([pos_k5e[u][0], pos_k5e[v][0]], [pos_k5e[u][1], pos_k5e[v][1]], color="#CBD5E0", lw=1.0, zorder=1)
for u, v in k5e_heavy_edges:
    ax.plot([pos_k5e[u][0], pos_k5e[v][0]], [pos_k5e[u][1], pos_k5e[v][1]], color=C_CORAL, lw=2.6, zorder=2)
for u, v in k5e_light_edges:
    ax.plot([pos_k5e[u][0], pos_k5e[v][0]], [pos_k5e[u][1], pos_k5e[v][1]], color=C_TEAL, lw=2.3, ls="--", zorder=2)
# Missing edge l1-l2
ax.plot([pos_k5e["l1"][0], pos_k5e["l2"][0]], [pos_k5e["l1"][1], pos_k5e["l2"][1]], color="#A0AEC0", lw=1.0, ls=":", zorder=1)
ax.text(0.0, -1.07, "missing edge", ha="center", va="top", fontsize=7.5, color=C_SLATE, style="italic")

ncols = {"v": C_GOLD, "h1": C_CORAL, "h2": C_CORAL, "h3": C_CORAL, "l1": C_TEAL, "l2": C_TEAL}
nlbls = {"v": r"$v$", "h1": r"$h_1$", "h2": r"$h_2$", "h3": r"$h_3$", "l1": r"$\ell_1$", "l2": r"$\ell_2$"}
for u, (x0, y0) in pos_k5e.items():
    ax.scatter([x0], [y0], s=290, color=ncols[u], edgecolors="white", lw=1.3, zorder=3)
    ax.text(x0, y0, nlbls[u], ha="center", va="center", color="white", fontsize=8.5, fontweight="bold", zorder=4)

ax.text(0.0, 1.55, r"3 heavy neighbors ($c=4$): all in $V_{\geq 9}$, send $\beta=\frac{3}{5}$",
        ha="center", va="bottom", fontsize=8.0, color=C_CORAL, fontweight="bold")
ax.text(0.0, -1.38, r"2 light neighbors ($c=3$): $\leq 1$ in $V_7$, $\geq 1$ in $V_{\geq 8}$ sends $\alpha=\frac{11}{35}$",
        ha="center", va="top", fontsize=8.0, color=C_TEAL, fontweight="bold")
ax.set_title(r"(a) Heavy/Light Dichotomy on $H_v = K_5 - e$", fontweight="bold", color="#1A202C", pad=8)
ax.set_xlim(-1.65, 1.65)
ax.set_ylim(-1.65, 1.85)
ax.axis("off")

# Panel (b): Complete Cluster Witness Reduction Census (4,540 verified witnesses!)
ax2 = axes[1]
cats = [
    r"1v $d\leq 7$ (non-star)",
    r"Pairs $(5,5),(5,6),(6,6)$",
    r"Pairs $(6,7)$",
    r"Pairs $(5,7)$ + $(7,5,7)$",
    r"$(5,8)$ codeg $4$ ($2^{15}$)",
    r"$d=8$ ($n_5=3$)",
    r"$d=9$ heavy caps",
    r"$(7,7)$ codeg $k\geq 4$",
]
reduced_vals = [46, 8, 166, 148, 145, 71, 1348, 2608]
surv_vals = [78, 0, 0, 1, 0, 0, 0, 3]
y = np.arange(len(cats))
bars = ax2.barh(y, reduced_vals, color=C_NAVY, height=0.62, edgecolor="#0F203B", lw=0.7)
ax2.set_xscale("symlog", linthresh=20)
ax2.set_yticks(y)
ax2.set_yticklabels(cats)
ax2.invert_yaxis()
ax2.set_xlabel("Independently verified cluster reduction witnesses (symlog)")
ax2.set_title("(b) Exhaustive Zero-Float Witness Census (4,540 Total)", fontweight="bold", color="#1A202C")
ax2.grid(axis="x", ls="--", alpha=0.4)
for bar, rv, sv in zip(bars, reduced_vals, surv_vals):
    tag = f" {rv} reduced  (0 surv)" if sv == 0 else f" {rv} reduced  ({sv} surv)"
    col = C_GREEN if sv == 0 else C_CORAL
    ax2.text(rv * 1.12 + 1.5, bar.get_y() + bar.get_height()/2, tag,
             va="center", ha="left", fontsize=7.8, color=col, fontweight="bold")
ax2.set_xlim(0, 18000)

plt.tight_layout()
plt.savefig(FIG_DIR / "fig2_heavy_light_and_k456.pdf", bbox_inches="tight")
plt.close(fig)

# ============================================================================
# FIGURE 3: Discharging Tightness Profile at 249/35 & General-Graph Frontier
# ============================================================================
fig, axes = plt.subplots(1, 2, figsize=(10.8, 3.7), gridspec_kw={"width_ratios": [1.25, 1.0]})

# Panel (a): Minimum final charge per degree d=5..13 vs 249/35 = 7.1143
ax1 = axes[0]
degs = [5, 6, 7, 8, 9, 10, 11, 12, 13]
# Exact minimum final charges in our discharging (denominator 70 -> /70 for plotting only!)
min_charges = [
    498/70,   # d=5 (K5-e tight)
    498/70,   # d=6 (tight)
    498/70,   # d=7 (c7=4 tight)
    501/70,   # d=8 (2 light + 1 deg6 + 1 deg7 -> 501/70)
    498/70,   # d=9 (3 heavy + 3 deg7 AND 2 heavy + 2 light + 2 deg7 -> 498/70 tight!)
    520/70,   # d=10 (4 heavy + 6 deg7 -> 520/70)
    548/70,   # d=11 (5 heavy + 6 deg7 -> 548/70)
    616/70,   # d=12 (5 heavy + 7 deg7 -> 616/70)
    644/70,   # d=13 (6 heavy + 7 deg7 -> 644/70)
]
colors_d = [C_CORAL if abs(v - 498/70) < 1e-9 else C_NAVY for v in min_charges]
ax1.bar(degs, min_charges, width=0.62, color=colors_d, edgecolor="#1A202C", lw=0.8)
ax1.axhline(7.0, color=C_SLATE, ls=":", lw=1.4, label=r"Puleo (2015) barrier: $\mathrm{mad} = 7$")
ax1.axhline(249/35, color=C_CORAL, ls="--", lw=1.6, label=r"New theorem: $\mathrm{mad} = 249/35 \approx 7.1143$")
ax1.set_xticks(degs)
ax1.set_xlabel("Vertex degree $d$")
ax1.set_ylabel("Minimum final charge $c^*(v)$")
ax1.set_title(r"(a) Exact Discharging Floor by Degree (5 Tight Families at $498/70$)", fontweight="bold", color="#1A202C")
ax1.set_ylim(6.7, 9.6)
ax1.grid(axis="y", ls="--", alpha=0.4)
for d, v in zip(degs, min_charges):
    lbl = r"$\frac{249}{35}$" if abs(v - 498/70) < 1e-9 else f"{v:.2f}"
    ax1.text(d, v + 0.06, lbl, ha="center", va="bottom", fontsize=7.6,
             color=C_CORAL if abs(v - 498/70) < 1e-9 else C_NAVY, fontweight="bold")
ax1.legend(loc="upper left", frameon=True, framealpha=0.95)

# Panel (b): Historical MAD frontier for Tuza's Conjecture (General Graphs vs K4-free)
ax2 = axes[1]
milestones = [
    ("Planar / $\\mathrm{mad}<6$\n(Tuza 1990)", 6.0, "#94A3B8"),
    ("General graphs\n(Puleo 2015)", 7.0, C_GOLD),
    ("General graphs\n(This work: $249/35$)", 249/35, C_CORAL),
    ("$K_4$-free (companion\nARR-2026-0A6X...)", 67/7, C_TEAL),
]
ys = np.arange(len(milestones))
vals = [m[1] for m in milestones]
cols = [m[2] for m in milestones]
bars2 = ax2.barh(ys, vals, height=0.52, color=cols, edgecolor="#1A202C", lw=0.8)
ax2.set_yticks(ys)
ax2.set_yticklabels([m[0] for m in milestones])
ax2.invert_yaxis()
ax2.set_xlabel(r"Maximum average degree threshold $\mathrm{mad}(G)$")
ax2.set_title("(b) Tuza's Conjecture $\\mathrm{mad}(G)$ Frontier", fontweight="bold", color="#1A202C")
ax2.set_xlim(0, 11.4)
ax2.grid(axis="x", ls="--", alpha=0.4)
for bar, val in zip(bars2, vals):
    ax2.text(val + 0.14, bar.get_y() + bar.get_height()/2, f"{val:.4f}",
             va="center", ha="left", fontsize=8.3, fontweight="bold", color="#1A202C")

plt.tight_layout()
plt.savefig(FIG_DIR / "fig3_discharging_249_35_frontier.pdf", bbox_inches="tight")
plt.close(fig)

# Also print exact explicit witnesses for Appendix A of paper.tex!
core = json.loads((ROOT / "data" / "core_witnesses.json").read_text(encoding="utf-8"))
print("=== EXPLICIT WITNESSES FOR APPENDIX A ===")
for label, rec in [
    ("W4 (d=5, G50)", core["1v_nonstar_witnesses"]["5"]["G50"]),
    ("K6-2e (d=6, G206)", core["1v_nonstar_witnesses"]["6"]["G206"]),
]:
    print(f"{label}: n={rec['n']}, |P|={len(rec['P'])}, |F|={len(rec['F'])}, P={rec['P']}, F={rec['F']}")
for pkey in ("5_5", "5_6", "6_6"):
    for i, rec in enumerate(core["pairs"][pkey]["witnesses"]):
        print(f"Pair ({pkey}) #{i} ({rec['h1']}-{rec['h2']}, k={rec['k']}, n={rec['n']}): |P|={len(rec['P'])}, |F|={len(rec['F'])}, P={rec['P']}, F={rec['F']}")
for rec in core["triple_757"]:
    print(f"Triple (7,5,7) ov={rec['overlap']} (n={rec['n']}): |P|={len(rec['P'])}, |F|={len(rec['F'])}, P={rec['P']}, F={rec['F']}")
print("ALL 3 PUBLICATION VECTOR PDF FIGURES GENERATED!")
