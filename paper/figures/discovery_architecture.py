"""Section 1 figure: discovery and logical proof architecture of the paper.

Standalone 6-tier wide box-and-arrow DAG with zero crossing connectors.
Writes discovery_architecture.png (4.65 x 3.35 in, 300 DPI).
"""

# Standard Library
import os

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.patheffects as pe  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyArrowPatch  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
plt.rcParams.update({
    'font.size': 8,
    'font.family': 'serif',
    'mathtext.fontset': 'cm',
})

BLUE = '#dbe7f3'
TEAL = '#d7efe8'
RED = '#f6dedb'
AMBER = '#f9ebd2'
GREY = '#ececec'

# (key, x, y, w, h, text, colour) on a 100 x 91 wide canvas.
# Left outer rail x=2.2, middle rail x=49.8, right outer rail x=97.6.
BOXES = [
    ('search', 22.8, 83.6, 34.5, 11.2,
     'Motivation (dashed):\n'
     'rational search, falsification,\n'
     'and literature audit', GREY),
    ('defs', 69.5, 83.6, 49.0, 11.2,
     'Defs. 1\u20135: yield axioms (S,H,M,N,C),\n'
     r'distortion $\Delta_{\mathrm{dual}}$, survival $c_k$, $B_n$, $Q_n^*$',
     BLUE),
    ('owa', 26.8, 67.3, 42.2, 11.4,
     'Thms. 7\u20139: L-estimator parity\n'
     r'even $\Delta_{\mathrm{dual}}=\infty$; odd concave min $(r+1)^2$',
     BLUE),
    ('gcv', 72.8, 67.3, 42.2, 11.4,
     r'Thm. 10: even-$n$ Geom-CVaR' '\n'
     r'$\psi^{\mathrm{GC}}_{2r}$, $\Delta_{\mathrm{dual}}=r(r+1)$',
     BLUE),
    ('trade', 26.8, 51.0, 42.2, 11.8,
     'Thm. 11: universal trade-off\n'
     r'$D_+ D_-^{1/2}\geq\frac{n-k}{n-2k}c_k$; $B_n$ equality',
     TEAL),
    ('half', 72.8, 51.0, 42.2, 11.8,
     'Thm. 12: half-sample wall\n'
     'Pts. 1\u20132: ' r'$c_k>0\Rightarrow D_+=\infty$'
     '; Pt. 3: ' r'$\sqrt{u}$',
     RED),
    ('lem1', 26.8, 34.6, 42.2, 11.2,
     'Lemma 13 (classical): parallel-sum\n'
     'recurrence & Marcus\u2013Lopes',
     AMBER),
    ('qstar', 72.8, 34.6, 42.2, 11.2,
     r'Thm. 14: $Q_n^*$ self-dual, max $k_{\max}$,' '\n'
     r'and exact survival gaps to $B_n$',
     TEAL),
    ('cliffs', 34.5, 19.6, 57.6, 11.2,
     r'Thm. 15: filtered cliffs & $M_{\mathrm{AM}}^+\!\to\!+\infty$ vs.' '\n'
     r'analytic $Q_n^*, 1/Q_n^*$ on $\Omega_n$ & zero-face slopes',
     RED),
    ('comp', 79.8, 19.6, 28.2, 11.2,
     'Props. 16\u201317:\n'
     r'$\rho^{\pm(n-1)}$ merge' '\n'
     r'& MM($\tau$) gap',
     GREY),
    ('lean', 49.8, 5.6, 88.2, 9.2,
     'Lean 4 kernel: 11/11 compared declarations,\n'
     '0 sorry, 0 native_decide, standard axioms only',
     GREY),
]


def draw_ortho_arrow(ax, pts, style='solid'):
    """Draw a clean polyline ending in an arrowhead."""
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    if len(pts) > 2:
        ax.plot(xs[:-1], ys[:-1], lw=0.8, color='0.26', linestyle=style,
                solid_joinstyle='round')
    ax.add_patch(FancyArrowPatch(
        pts[-2], pts[-1], arrowstyle='-|>', mutation_scale=8.0,
        lw=0.8, color='0.26', linestyle=style,
    ))


def main():
    fig, ax = plt.subplots(figsize=(4.65, 3.35))
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 91)
    ax.axis('off')

    for key, x, y, w, h, text, col in BOXES:
        ax.add_patch(FancyBboxPatch(
            (x - w / 2, y - h / 2), w, h,
            boxstyle='round,pad=0.35,rounding_size=1.3',
            fc=col, ec='0.35', lw=0.7,
        ))
        fs = {'lean': 7.5, 'search': 7.2, 'comp': 7.2,
              'defs': 7.3, 'cliffs': 7.3, 'owa': 6.9}.get(key, 7.4)
        lsp = {'trade': 1.25, 'cliffs': 1.25, 'lean': 1.22}.get(key, 1.18)
        ax.text(x, y, text, ha='center', va='center', fontsize=fs,
                linespacing=lsp)

    # Motivation -> Defs (dashed horizontal)
    draw_ortho_arrow(ax, [(40.4, 83.6), (44.6, 83.6)], style='dashed')

    # Defs -> Thm 11 (upper channel y=76.0 -> left outer rail x=2.2)
    draw_ortho_arrow(ax, [
        (47.0, 77.6), (47.0, 76.0), (2.2, 76.0), (2.2, 51.0), (5.3, 51.0)
    ])

    # Defs -> Thms 7-9 (clean diagonal strictly right of x=47.0)
    draw_ortho_arrow(ax, [(60.0, 77.6), (45.0, 73.4)])

    # Defs -> Thm 10 (short vertical)
    draw_ortho_arrow(ax, [(72.8, 77.6), (72.8, 73.4)])

    # Defs -> Thm 12 (outer right rail x=97.6, sole right-rail connector)
    draw_ortho_arrow(ax, [
        (94.4, 83.6), (97.6, 83.6), (97.6, 51.0), (94.3, 51.0)
    ])

    # Thms 7-9 -> Thm 10
    draw_ortho_arrow(ax, [(48.3, 67.3), (51.3, 67.3)])

    # Thm 10 -> Thm 14 (clean center rail x=49.8 -> upper gap y=43.2 -> top of Thm 14)
    draw_ortho_arrow(ax, [
        (56.0, 61.2), (56.0, 59.2), (49.8, 59.2),
        (49.8, 43.2), (61.0, 43.2), (61.0, 40.6)
    ])

    # Thm 11 -> Thm 14 (lower gap y=41.8 -> top of Thm 14, zero crossing)
    draw_ortho_arrow(ax, [
        (42.5, 44.7), (42.5, 41.8), (54.5, 41.8), (54.5, 40.6)
    ])

    # Thm 12 (Pts. 1-2) -> Thm 14
    draw_ortho_arrow(ax, [(72.8, 44.7), (72.8, 40.6)])
    ax.text(74.4, 42.7, 'Pts. 1\u20132', ha='left', va='center', fontsize=6.4,
            color='0.2', path_effects=[
                pe.withStroke(linewidth=1.6, foreground='white')])

    # Lemma 13 -> Thm 14
    draw_ortho_arrow(ax, [(48.3, 34.6), (51.3, 34.6)])

    # Lemma 13 -> Thm 15 and Thm 14 -> Thm 15
    draw_ortho_arrow(ax, [(26.8, 28.6), (26.8, 25.6)])
    draw_ortho_arrow(ax, [(61.5, 28.6), (55.0, 25.6)])

    # Thm 15 -> Lean 4 and Props 16-17 -> Lean 4
    draw_ortho_arrow(ax, [(34.5, 13.6), (34.5, 10.6)])
    draw_ortho_arrow(ax, [(79.8, 13.6), (79.8, 10.6)])

    fig.subplots_adjust(left=0.01, right=0.99, bottom=0.01, top=0.99)
    fig.savefig(os.path.join(HERE, 'discovery_architecture.png'), dpi=300)


if __name__ == '__main__':
    main()
