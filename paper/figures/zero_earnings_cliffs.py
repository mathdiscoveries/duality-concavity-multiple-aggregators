"""Body figure: zero-earnings cliffs vs. real-analytic continuation and caveat.

Standalone script: evaluates exact formulas for Theorem 15.
Writes zero_earnings_cliffs.png (6.51 in x 2.32 in at 300 DPI) next to script.
"""

# Standard Library
import math
import os

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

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


def elem_sym_arr(vals, k):
    dp = [0.0] * (k + 1)
    dp[0] = 1.0
    for v in vals:
        for j in range(k, 0, -1):
            dp[j] = dp[j] + dp[j - 1] * v
    return dp[k]


def main():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.51, 2.02))

    # Left panel: n=5 peers, P_i = 100, E_1..4 = 10 (y_1..4 = 0.1), E_5 = eps
    eps_neg = np.linspace(-2.5, -0.02, 160)
    y_top = 33.2
    # dense near the divergence so the AM branch reaches the frame top
    eps_pos = np.concatenate([np.geomspace(0.05, 1.5, 600),
                              np.linspace(1.5, 6.2, 240)[1:]])
    eps_all = np.linspace(-2.5, 6.2, 320)

    hm_neg = np.full_like(eps_neg, 4.0 / 0.4)  # 10.0
    hm_pos = 5.0 / (0.4 + eps_pos / 100.0)

    am_neg = np.full_like(eps_neg, 10.0)
    am_pos = (40.0 + 100.0 / eps_pos) / 5.0
    am_mask = am_pos <= y_top

    m5_star = []
    for e in eps_all:
        y = [0.1, 0.1, 0.1, 0.1, e / 100.0]
        m5_star.append(elem_sym_arr(y, 2) / elem_sym_arr(y, 3))

    ax1.axvline(0.0, color='0.55', lw=0.7, ls=':')
    ax1.plot(eps_pos[am_mask], am_pos[am_mask], color=AMBER, lw=1.0, ls='-.',
             label=r'Filtered AM $M_{\mathrm{AM}}^+$')
    ax1.plot(eps_neg, am_neg, color=AMBER, lw=1.0, ls='-.')
    # arrowhead on the branch at the frame top: M_AM^+ = 8 + 20/eps
    ax1.annotate('', xy=(20.0 / (y_top - 8.0), y_top),
                 xytext=(20.0 / (y_top - 2.2 - 8.0), y_top - 2.2),
                 arrowprops=dict(arrowstyle='-|>', lw=1.0, color=AMBER,
                                 mutation_scale=7.5, shrinkA=0, shrinkB=0))
    ax1.text(1.05, y_top - 1.2, r'$\to+\infty$', fontsize=7.4, color=AMBER,
             ha='left', va='center',
             bbox=dict(fc='white', ec='none', pad=0.6))
    ax1.plot(eps_pos, hm_pos, color=CRIMSON, lw=1.1, ls='--',
             label=r'Filtered HM / Agg ($4/5$ cliff)')
    ax1.plot(eps_neg, hm_neg, color=CRIMSON, lw=1.1, ls='--')
    ax1.plot(eps_all, m5_star, color=NAVY, lw=1.35,
             label=r'Analytic $M_5^* = 1/Q_5^*$ (smooth)')

    ax1.plot([0.0], [12.5], 'o', mfc='white', mec=CRIMSON, ms=4.2, zorder=5)
    ax1.plot([0.0], [10.0], 'o', mfc=CRIMSON, mec=CRIMSON, ms=4.0, zorder=5)
    ax1.plot([0.0], [15.0], 'o', mfc=NAVY, mec=NAVY, ms=4.0, zorder=5)
    ax1.annotate('', xy=(0.0, 10.35), xytext=(0.0, 12.15),
                 arrowprops=dict(arrowstyle='->', lw=0.9, color=CRIMSON))
    ax1.annotate(r'$-20\%$ cliff ($12.5\to 10$)',
                 (0.0, 10.0), xytext=(0.85, 8.2), fontsize=7.0, color=CRIMSON,
                 arrowprops=dict(arrowstyle='->', lw=0.65, color=CRIMSON))
    ax1.annotate(r'$M_5^*(0)=15$,' '\n' r'$dM_5^*/d\varepsilon = -5/4$',
                 (0.0, 15.0), xytext=(-2.56, 24.0), fontsize=6.7, color=NAVY,
                 arrowprops=dict(arrowstyle='->', lw=0.65, color='0.35'))

    ax1.set_xlim(-2.6, 6.2)
    ax1.set_ylim(7.2, y_top)
    ax1.set_xlabel(r'fifth peer earnings $E_5=\varepsilon$ ($P_i=100,\,E_{1\dots 4}=10$)',
                   labelpad=2)
    ax1.set_ylabel(r'implied peer multiple', labelpad=2)
    ax1.set_title(r'Zero-earnings cliffs vs. real-analytic $M_5^*$',
                  fontsize=8, pad=5)
    ax1.legend(loc='upper right', bbox_to_anchor=(1.02, 0.90), fontsize=6.1,
               frameon=False, handlelength=1.35, labelspacing=0.22)

    # Right panel: Admissible nonnegative zero base point vs. signed Omega_4 caveat
    t_neg = np.linspace(-0.28, 0.0, 100)
    t_pos = np.linspace(0.0, 0.34, 120)
    t_grid = np.linspace(-0.28, 0.34, 220)
    q4_good_neg = np.sqrt((1.0 + 3.0 * t_neg) / (3.0 + t_neg))
    q4_good_pos = np.sqrt((1.0 + 3.0 * t_pos) / (3.0 + t_pos))
    q4_bad = np.sqrt((4.0 - 7.0 * t_grid) / (2.0 + t_grid))

    ax2.axvline(0.0, color='0.55', lw=0.7, ls=':')
    ax2.plot(t_pos, q4_good_pos, color=TEAL, lw=1.35,
             label=r'$(1,1,1,t)$, $t\geq 0$ ($\mathbb{R}_{\geq 0}^4\cap\Omega_4$)')
    ax2.plot(t_neg, q4_good_neg, color=TEAL, lw=1.15, ls=':',
             label=r'$(1,1,1,t)$, $t<0$ ($\Omega_4$)')
    ax2.plot(t_grid, q4_bad, color=CRIMSON, lw=1.2, ls='--',
             label=r'$(4,-1,-1,t)\in\Omega_4$')
    ax2.plot([0.0], [math.sqrt(1.0 / 3.0)], 'o', color=TEAL, ms=3.8, zorder=5)
    ax2.plot([0.0], [math.sqrt(2.0)], 'o', color=CRIMSON, ms=3.8, zorder=5)

    ax2.annotate(r'base $(1,1,1,0)$,' '\n' r'slope $+\frac{4}{3\sqrt{3}}>0$',
                 (0.0, math.sqrt(1.0 / 3.0)), xytext=(-0.29, 0.84),
                 fontsize=7.0, color=TEAL,
                 arrowprops=dict(arrowstyle='->', lw=0.65, color='0.35'))
    ax2.annotate(r'$(4,-1,-1,0)$,' '\n' r'slope $-\frac{9}{4\sqrt{2}}<0$',
                 (0.0, math.sqrt(2.0)), xytext=(0.06, 1.58),
                 fontsize=7.0, color=CRIMSON,
                 arrowprops=dict(arrowstyle='->', lw=0.65, color='0.35'))

    ax2.set_xlim(-0.30, 0.37)
    ax2.set_ylim(-0.08, 2.15)
    ax2.set_xlabel(r'zero-coordinate perturbation $t = y_4$', labelpad=2)
    ax2.set_ylabel(r'central quotient $Q_4^*(y)$', labelpad=2)
    ax2.set_title(r'Monotonicity at $(1,1,1,0)$ vs. signed caveat',
                  fontsize=8, pad=4)
    ax2.legend(loc='lower right', bbox_to_anchor=(1.02, 0.0), fontsize=6.2,
               frameon=False, handlelength=1.25, handletextpad=0.4,
               labelspacing=0.18, borderaxespad=0.22)

    for ax in (ax1, ax2):
        ax.spines['top'].set_visible(False)
        ax.spines['right'].set_visible(False)
        ax.tick_params(labelsize=7.2)

    fig.subplots_adjust(left=0.075, right=0.985, bottom=0.22, top=0.86,
                        wspace=0.24)
    fig.savefig(os.path.join(HERE, 'zero_earnings_cliffs.png'), dpi=300)


if __name__ == '__main__':
    main()
