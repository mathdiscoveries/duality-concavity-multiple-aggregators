"""Page-1 graphical abstract: duality-distortion dichotomy and survival frontier.

Standalone script: recomputes every plotted value with exact rationals.
Writes hero.png (6.51 in x 1.65 in at 300 DPI) next to this script.
"""

# Standard Library
from fractions import Fraction as Fr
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
CRIMSON = '#b03a2e'
AMBER = '#b9770e'
TEAL = '#117864'


def main():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.51, 1.65))

    # Left panel: Duality distortion Delta_dual across n = 2..10
    odd_n = [3, 5, 7, 9]
    owa_min = [(n // 2 + 1) ** 2 for n in odd_n]
    even_n = [2, 4, 6, 8, 10]
    gc_dist = [(n // 2) * (n // 2 + 1) for n in even_n]
    all_n = list(range(2, 11))

    ax1.semilogy(odd_n, owa_min, 'o-', color=CRIMSON, ms=3.5, lw=1.0,
                 label=r'Coherent OWA $C_{r+1}$ (odd $n$; $\infty$ even)')
    ax1.semilogy(even_n, gc_dist, 'D--', color=AMBER, ms=3.2, lw=1.0,
                 label=r'Geom-CVaR $\psi^{\mathrm{GC}}_{2r}$ (even $n$)')
    ax1.semilogy(all_n, [1.0] * len(all_n), 's-', color=NAVY, ms=2.8, lw=1.1,
                 label=r'Self-dual $B_n,\, Q_n^*$ ($\Delta_{\mathrm{dual}}=1$)')

    ax1.set_xticks(all_n)
    ax1.set_xlim(1.6, 10.4)
    ax1.set_ylim(0.72, 165.0)
    ax1.set_yticks([1, 4, 12, 30, 100])
    ax1.set_yticklabels(['1', '4', '12', '30', '100'])
    ax1.set_xlabel(r'peer count $n$', labelpad=1.5)
    ax1.set_ylabel(r'duality distortion $\Delta_{\mathrm{dual}}$', labelpad=1.5)
    ax1.set_title('Concave duality distortion: parity wall vs. self-duality',
                  fontsize=8, pad=3)
    ax1.legend(loc='upper left', fontsize=6.3, frameon=False,
               handlelength=1.6, borderaxespad=0.15, labelspacing=0.20)

    # Right panel: Zero-earnings survival curve at n = 9 (r = 4)
    n_val = 9
    r_val = 4
    ks = [1, 2, 3, 4, 5]
    cB = [float(max(Fr(n_val - 2 * k, n_val - k), Fr(0))) for k in ks]
    cQ = [float(Fr(r_val + 1 - k, r_val + 1)) if k <= r_val else 0.0
          for k in ks]

    ax2.axvspan(4.5, 5.4, color='#f2e6e4', alpha=0.85, zorder=0)
    ax2.fill_between(ks[:4], cQ[:4], cB[:4], color='#d6eaf8', alpha=0.65,
                     zorder=1)
    ax2.plot(ks, cB, 'o-', color=NAVY, ms=3.5, lw=1.1, zorder=3,
             label=r'Optimal $B_9$: $(9-2k)_+/(9-k)$')
    ax2.plot(ks, cQ, '^--', color=TEAL, ms=3.5, lw=1.0, zorder=4,
             label=r'Closed-form $Q_9^*$: $(5-k)_+/5$')

    ax2.annotate(r'exact tie $1/5$', (4, 0.2), xytext=(-8, 22),
                 textcoords='offset points', ha='center', fontsize=6.6,
                 color=NAVY,
                 arrowprops=dict(arrowstyle='->', lw=0.65, color='0.35'))
    ax2.text(4.95, 0.56, r'$k\geq n/2$' '\n' r'$c_k=0$', ha='center',
             va='center', fontsize=6.8, color=CRIMSON)

    ax2.set_xticks(ks)
    ax2.set_xlim(0.7, 5.4)
    ax2.set_ylim(-0.04, 1.02)
    ax2.set_xlabel(r'zero-earnings peers $k$ ($n=9$)', labelpad=1.5)
    ax2.set_ylabel(r'survival factor $c_k(\psi)$', labelpad=1.5)
    ax2.set_title('Survival ceiling for concave self-dual yield aggregators',
                  fontsize=7.0, x=0.48, pad=3)
    ax2.legend(loc='lower left', fontsize=6.3, frameon=False,
               handlelength=1.6, borderaxespad=0.2, labelspacing=0.22)

    for ax in (ax1, ax2):
        ax.spines['top'].set_visible(False)
        ax.spines['right'].set_visible(False)
        ax.tick_params(labelsize=7.2, pad=2)

    fig.subplots_adjust(left=0.075, right=0.985, bottom=0.24, top=0.86,
                        wspace=0.24)
    fig.savefig(os.path.join(HERE, 'hero.png'), dpi=300)


if __name__ == '__main__':
    main()
