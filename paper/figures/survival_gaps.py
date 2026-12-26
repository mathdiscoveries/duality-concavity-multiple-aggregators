"""Body figure: exact survival-factor slack between B_n and Q_n^* across n.

Standalone script: recomputes every plotted value from exact rationals.
Writes survival_gaps.png (3.35 in x 2.35 in at 300 DPI) next to this script.
"""

# Standard Library
from fractions import Fraction as Fr
import math
import os

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
plt.rcParams.update({
    'font.size': 8,
    'font.family': 'serif',
    'mathtext.fontset': 'cm',
})

NAVY = '#1f4e79'
TEAL = '#117864'
AMBER = '#b9770e'
CRIMSON = '#b03a2e'


def c_b(n, k):
    return float(Fr(n - 2 * k, n - k))


def c_q(n, k):
    r = n // 2
    if n % 2 == 1:
        return float(Fr(r + 1 - k, r + 1))
    return math.sqrt(float(Fr((r - k) * (r + 1 - k), r * (r + 1))))


def main():
    fig, ax = plt.subplots(figsize=(3.35, 2.35))

    for n_val, col, sty, lbl in [
        (5, NAVY, 'o-', r'$n=5$ (odd)'),
        (9, TEAL, 's-', r'$n=9$ (odd)'),
    ]:
        r = n_val // 2
        ks = list(range(1, r + 1))
        xs = [k / n_val for k in ks]
        gaps = [c_b(n_val, k) - c_q(n_val, k) for k in ks]
        ax.plot(xs, gaps, sty, color=col, ms=3.8, lw=1.1, label=lbl)

    for n_val, col, sty, lbl in [
        (4, AMBER, 'D--', r'$n=4$ (even)'),
        (8, CRIMSON, '^--', r'$n=8$ (even)'),
    ]:
        r = n_val // 2
        ks = list(range(1, r))
        xs = [k / n_val for k in ks]
        gaps = [c_b(n_val, k) - c_q(n_val, k) for k in ks]
        ax.plot(xs, gaps, sty, color=col, ms=3.8, lw=1.1, label=lbl)

    ax.axhline(0.0, color='0.55', lw=0.7, ls=':')
    ax.annotate(r'exact tie at $k=r$' '\n' r'(odd $n=2r+1$)',
                (0.40, 0.0), xytext=(0.105, 0.014),
                fontsize=6.6, color=NAVY,
                arrowprops=dict(arrowstyle='->', lw=0.6, color='0.35'))
    ax.annotate(r'$(4,1)$:' '\n' r'$2/3-1/\sqrt{3}$',
                (0.25, c_b(4, 1) - c_q(4, 1)), xytext=(0.302, 0.070),
                ha='center', va='center', fontsize=6.2, linespacing=1.08,
                color=AMBER,
                arrowprops=dict(arrowstyle='->', lw=0.6, color='0.35'))

    ax.set_xlim(0.08, 0.48)
    ax.set_ylim(-0.008, 0.145)
    ax.set_xlabel(r'failure fraction $k/n$ ($1\leq k < n/2$)', labelpad=2)
    ax.set_ylabel(r'survival gap $c_k(B_n) - c_k(Q_n^*)$', labelpad=2)
    ax.set_title(r'Survival slack of closed-form $Q_n^*$ below $B_n$',
                 fontsize=7.9, pad=18)
    ax.legend(loc='lower center', bbox_to_anchor=(0.48, 1.01), ncol=4,
              fontsize=5.65, frameon=False, handlelength=1.15,
              handletextpad=0.32, columnspacing=0.62)
    ax.spines['top'].set_visible(False)
    ax.spines['right'].set_visible(False)
    ax.tick_params(labelsize=7.2)

    fig.subplots_adjust(left=0.19, right=0.98, bottom=0.19, top=0.79)
    fig.savefig(os.path.join(HERE, 'survival_gaps.png'), dpi=300)


if __name__ == '__main__':
    main()
