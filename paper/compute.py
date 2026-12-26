"""Hermetic exact computation script for the yield-multiple duality paper.

Every algebraic identity, table entry, worked example, and rounded decimal
interval is computed deterministically in exact rational (`Fraction`) or
certified integer-root arithmetic without reading any manuscript or metadata
file.
"""

# Standard Library
from decimal import Decimal
from decimal import ROUND_CEILING
from decimal import ROUND_FLOOR
from fractions import Fraction as Fr
from math import comb
from math import isqrt

# First Party
from ouropen_emit import Emitter

WITNESS_LINES = 8  # physical lines in the Section 1 witness box


def elem_sym(y, k):
    """Exact k-th elementary symmetric polynomial e_k(y) via DP."""
    if k == 0:
        return Fr(1)
    if k < 0 or k > len(y):
        return Fr(0)
    dp = [Fr(0)] * (k + 1)
    dp[0] = Fr(1)
    for v in y:
        for j in range(k, 0, -1):
            dp[j] = dp[j] + dp[j - 1] * v
    return dp[k]


def l_est(w, y):
    """Exact L-estimator / OWA psi_w(y) on Fractions."""
    ys = sorted(y)
    return sum(wi * yi for wi, yi in zip(w, ys))


def cvar(y, m):
    """Exact lower-m tail average C_m(y) on Fractions."""
    ys = sorted(y)
    return sum(ys[:m]) / m


def parallel_sum(a, b):
    """Exact parallel sum a || b = ab / (a + b)."""
    return (a * b) / (a + b)


def q_star_odd(y):
    """Exact Q_{2r+1}^*(y) = e_{r+1}(y) / e_r(y)."""
    r = len(y) // 2
    return elem_sym(y, r + 1) / elem_sym(y, r)


def q_star_even_sq(y):
    """Exact Q_{2r}^*(y)^2 = e_{r+1}(y) / e_{r-1}(y)."""
    r = len(y) // 2
    return elem_sym(y, r + 1) / elem_sym(y, r - 1)


def h_score(u):
    """Exact inversion-antisymmetric concave score h(u) on Fractions."""
    if u <= 1:
        return u - Fr(1)
    return Fr(1) - Fr(1) / u


def dec_rat(x, rounding, digits=4):
    """Exact outward decimal rendering of a Fraction via integer division."""
    scale = 10**digits
    num = x.numerator * scale
    den = x.denominator
    q, rem = divmod(num, den)
    if rounding == ROUND_FLOOR:
        scaled = q
        assert scaled * den <= num < (scaled + 1) * den
    elif rounding == ROUND_CEILING:
        scaled = q if rem == 0 else q + 1
        assert (scaled - 1) * den < num <= scaled * den
    else:
        raise ValueError(f'Unsupported rounding mode: {rounding}')
    return Decimal(scaled).scaleb(-digits)


def sqrt_rat_bounds(x, digits=4):
    """Certified exact rational outward decimal bounds for sqrt(x), x >= 0.

    Uses integer square root on scaled numerator/denominator so that
    lo^2 <= x <= hi^2 holds with strict exact integer verification.
    """
    assert x >= 0
    scale = 10**digits
    p = x.numerator
    q = x.denominator
    # floor(scale * sqrt(p / q)) = isqrt((scale^2 * p) // q)
    # Wait: floor(sqrt(A / B)) = isqrt(A // B) for all integers A >= 0, B > 0!
    num_scaled = scale * scale * p
    lo_int = isqrt(num_scaled // q)
    # Exact check: lo_int^2 * q <= scale^2 * p < (lo_int + 1)^2 * q
    assert lo_int * lo_int * q <= num_scaled
    assert num_scaled < (lo_int + 1) * (lo_int + 1) * q
    if lo_int * lo_int * q == num_scaled:
        hi_int = lo_int
    else:
        hi_int = lo_int + 1
    assert hi_int * hi_int * q >= num_scaled
    lo_dec = Decimal(lo_int) / Decimal(scale)
    hi_dec = Decimal(hi_int) / Decimal(scale)
    fmt = Decimal(1) / Decimal(scale)
    return lo_dec.quantize(fmt), hi_dec.quantize(fmt)


def b_mean_bracket(y, steps=80):
    """Certified exact Fraction bracket [lo, hi] for B_n(y) via bisection."""
    pos = [v for v in y if v > 0]
    assert 2 * len(pos) > len(y)
    lo = min(pos) / Fr(1000)
    hi = max(pos) * Fr(2)
    while sum(h_score(v / lo) for v in y) <= 0:
        lo /= Fr(2)
    while sum(h_score(v / hi) for v in y) >= 0:
        hi *= Fr(2)
    for _ in range(steps):
        mid = (lo + hi) / Fr(2)
        val = sum(h_score(v / mid) for v in y)
        if val > 0:
            lo = mid
        elif val < 0:
            hi = mid
        else:
            return mid, mid
    assert sum(h_score(v / lo) for v in y) >= 0
    assert sum(h_score(v / hi) for v in y) <= 0
    return lo, hi


def witness():
    """The Section 1 witness box, executed statement for statement."""
    from itertools import combinations as C
    from math import prod
    e = lambda v, k: sum(prod(t) for t in C(v, k))
    q5 = lambda v: e(v, 3) / e(v, 2)
    y = [Fr(2), Fr(3), Fr(5), Fr(7), Fr(11)]
    u = [Fr(1), Fr(1), Fr(1), Fr(1), Fr(0)]
    return q5(y) * q5([1 / x for x in y]), q5(u)


def check_theorems_1_to_4(e):
    """Verify Theorems 7-10 across n = 2..10 in exact rational arithmetic."""
    even_cases = 0
    for r in range(1, 6):
        n = 2 * r
        M = Fr(10**4)
        y = [Fr(1)] * r + [M] * r
        y_inv = [Fr(1) / v for v in y]
        for s in range(1, n + 1):
            w = [Fr(0)] * n
            w[0] = Fr(1, 2)
            w[s - 1] += Fr(1, 2)
            prod = l_est(w, y) * l_est(w, y_inv)
            if s >= r + 1:
                e.check(f't1_even_n{n}_s{s}_upper',
                        prod >= (w[s - 1]**2) * M)
            else:
                e.check(f't1_even_n{n}_s{s}_lower', prod == Fr(1) / M)
            even_cases += 1

    odd_cases = 0
    gc_dists = {}
    cvar_dists = {}
    for r in range(1, 6):
        n = 2 * r + 1
        w_cvar = [Fr(1, r + 1)] * (r + 1) + [Fr(0)] * r
        cvar_d = w_cvar[r]**(-2)
        cvar_dists[n] = cvar_d
        e.check(f't3_cvar_minimax_r{r}', cvar_d == Fr((r + 1)**2))
        M = Fr(10**4)
        z = [Fr(1) / M] * r + [Fr(1)] + [M] * r
        z_inv = [Fr(1) / v for v in z]
        prod = l_est(w_cvar, z) * l_est(w_cvar, z_inv)
        e.check(f't2_self_recip_r{r}',
                prod == (w_cvar[r] + (1 - w_cvar[r]) / M)**2)
        # Non-concavity of the sample median
        u = [Fr(1, 2)] * r + [Fr(1)] * (r + 1)
        v = [Fr(1)] * (r + 1) + [Fr(1, 2)] * r
        w_med = [Fr(0)] * r + [Fr(1)] + [Fr(0)] * r
        e.check(f't2_med_nonconcave_r{r}',
                l_est(w_med, [a + b for a, b in zip(u, v)]) == Fr(3, 2))
        # Adjacent weight-inversion non-concavity witness (Theorem 9)
        for k in range(1, n):
            w_bad = [Fr(0)] * n
            w_bad[k - 1] = Fr(1, 4)
            w_bad[k] = Fr(3, 4)
            uu = [Fr(1)] * (k - 1) + [Fr(1), Fr(2)] + [Fr(2)] * (n - k - 1)
            vv = [Fr(1)] * (k - 1) + [Fr(2), Fr(1)] + [Fr(2)] * (n - k - 1)
            mid = [(a + b) / Fr(2) for a, b in zip(uu, vv)]
            diff = l_est(w_bad, mid) - (l_est(w_bad, uu) + l_est(w_bad, vv)) / 2
            e.check(f't3_nonanti_n{n}_k{k}',
                    diff == (w_bad[k - 1] - w_bad[k]) / Fr(2) and diff < 0)
        odd_cases += 1

    # Theorem 10: Geometric-CVaR on even n = 2, 4, 6, 8, 10
    for r in range(1, 6):
        M = Fr(10**3)
        z = ([Fr(1, M * M)] * (r - 1) + [Fr(1, M), M]
             + [M * M] * (r - 1))
        z_inv = [Fr(1) / v for v in z]
        prod_sq = (cvar(z, r) * cvar(z, r + 1)
                   * cvar(z_inv, r) * cvar(z_inv, r + 1))
        expected = ((1 + Fr(r - 1, M))
                    * (1 + Fr(1, M * M) + Fr(r - 1, M**3))
                    / Fr(r * (r + 1)))
        gc_dists[2 * r] = r * (r + 1)
        e.check(f't4_geom_cvar_r{r}', prod_sq == expected * expected)

    # Emit Table 1: Duality distortion comparison for n = 2..10
    rows = []
    for n in range(2, 11):
        r = n // 2
        kmax = (n - 1) // 2
        if n % 2 == 1:
            owa_str = f'${(r + 1)**2}$'
            gc_str = '--'
        else:
            owa_str = r'$\infty$'
            gc_str = f'${r * (r + 1)}$'
        rows.append(
            f'{n} & {kmax} & {owa_str} & {gc_str} & $1$ & $1$ \\\\'
        )
    e.emit_table('duality_table_rows', '\n'.join(rows))
    e.emit('t1_even_cases', even_cases,
           note='Even-n support cases verified in Theorem 7')
    e.emit('t1_nmax', 10,
           note='input_param: maximum even n in Theorem 7 and Table 1')
    e.emit('t2_odd_dims', odd_cases,
           note='Odd dimensions verified in Theorems 8-9')
    e.emit('gc_n4_dist', gc_dists[4], note='Geom-CVaR distortion at n=4')
    e.emit('gc_n6_dist', gc_dists[6], note='Geom-CVaR distortion at n=6')
    e.emit('gc_n10_dist', gc_dists[10], note='Geom-CVaR distortion at n=10')
    e.emit('cvar_n5_dist', cvar_dists[5],
           note='Coherent OWA minimax distortion at n=5')
    e.emit('cvar_n9_dist', cvar_dists[9],
           note='Coherent OWA minimax distortion at n=9')


def check_theorems_5_to_7(e):
    """Verify Theorems 11-12, Lemma 13, Theorem 14, and exact survival gaps."""
    # Theorems 11 & 14: exact survival curves and gaps for n = 3..20
    pair_count = 0
    max_n_checked = 0
    checked_pairs = {}
    for n in range(3, 21):
        max_n_checked = n
        r = n // 2
        kmax = (n - 1) // 2
        for k in range(1, kmax + 1):
            cB = Fr(n - 2 * k, n - k)
            # Exact score-sum zero check at t = cB on (1_{n-k}, 0_k)
            y_zero = [Fr(1)] * (n - k) + [Fr(0)] * k
            score_sum = sum(h_score(v / cB) for v in y_zero)
            e.check(f't5_B_root_n{n}_k{k}', score_sum == 0)
            # Exact binomial ratio check for Q_n^* on (1_{n-k}, 0_k)
            p = n - k
            if n % 2 == 1:
                cQ = Fr(comb(p, r + 1), comb(p, r))
                e.check(f't7_Q_odd_n{n}_k{k}', cQ == Fr(r + 1 - k, r + 1))
                gap = cB - cQ
                pred = Fr(k * (r - k), (2 * r + 1 - k) * (r + 1))
                e.check(f't7_gap_odd_n{n}_k{k}', gap == pred)
                if k == r:
                    e.check(f't7_gap_odd_zero_n{n}', gap == 0)
                else:
                    e.check(f't7_gap_odd_pos_n{n}_k{k}', gap > 0)
                checked_pairs[(n, k)] = {'cB': cB, 'cQ': cQ, 'gap': gap}
            else:
                cQ_sq = Fr(comb(p, r + 1), comb(p, r - 1))
                e.check(f't7_Q_even_n{n}_k{k}',
                        cQ_sq == Fr((r - k) * (r + 1 - k), r * (r + 1)))
                d = r - k
                gap_sq = cB * cB - cQ_sq
                pred_sq = Fr(d * (r - d) * ((3 * d - 1) * r + d * (d + 1)),
                             (r + d)**2 * r * (r + 1))
                e.check(f't7_gap_even_n{n}_k{k}',
                        gap_sq == pred_sq and gap_sq > 0)
                checked_pairs[(n, k)] = {
                    'cB': cB,
                    'cQ_sq': cQ_sq,
                    'gap_sq': gap_sq,
                }
            pair_count += 1

    # Theorem 11 heterogeneous B_n certified self-duality & superadditivity
    u5 = [Fr(1, 5), Fr(1, 2), Fr(1), Fr(3), Fr(8)]
    v5 = [Fr(2), Fr(1, 4), Fr(5, 2), Fr(1, 2), Fr(1)]
    lo_u, hi_u = b_mean_bracket(u5)
    lo_uinv, hi_uinv = b_mean_bracket([Fr(1) / x for x in u5])
    e.check('t5_B5_selfdual_bracket',
            lo_u * lo_uinv <= Fr(1) <= hi_u * hi_uinv
            and hi_u * hi_uinv - lo_u * lo_uinv < Fr(1, 10**18))
    lo_v, hi_v = b_mean_bracket(v5)
    lo_uv, hi_uv = b_mean_bracket([a + b for a, b in zip(u5, v5)])
    e.check('t5_B5_superadd_bracket', lo_uv >= hi_u + hi_v)

    # Theorem 12 exact half-sample rate at even n = 2r (u = 1/4, 1/9, 1/16)
    for r in range(1, 7):
        n = 2 * r
        for denom in (2, 3, 4):
            u = Fr(1, denom * denom)
            rt = Fr(1, denom)
            yv = [Fr(1)] * r + [u] * r
            e.check(f't6_B_half_r{r}_d{denom}',
                    sum(h_score(x / rt) for x in yv) == 0)
            e.check(f't6_Q_half_r{r}_d{denom}',
                    q_star_even_sq(yv) == u)

    # Lemma 13 parallel-sum recurrence and superadditivity defect (n = 2..8)
    lem1_checks = 0
    for n in range(2, 9):
        y = [Fr(2 * i + 3, i + 2) for i in range(n)]
        for k in range(2, n + 1):
            lhs = elem_sym(y, k) / elem_sym(y, k - 1)
            rhs = sum(
                parallel_sum(
                    y[i],
                    elem_sym(y[:i] + y[i + 1:], k - 1)
                    / elem_sym(y[:i] + y[i + 1:], k - 2),
                )
                for i in range(n)
            ) / Fr(k)
            e.check(f'lem1_rec_n{n}_k{k}', lhs == rhs)
            lem1_checks += 1
    # Exact parallel-sum superadditivity identity check
    for (a, b, c, d) in [(Fr(1), Fr(2), Fr(3), Fr(5)),
                         (Fr(2, 3), Fr(7, 4), Fr(5, 2), Fr(1, 6))]:
        lhs = parallel_sum(a + c, b + d) - (parallel_sum(a, b)
                                            + parallel_sum(c, d))
        rhs = (a * d - b * c)**2 / ((a + b) * (c + d) * (a + b + c + d))
        e.check(f'lem1_par_id_{a}_{b}', lhs == rhs and lhs >= 0)

    # Emit Table 2: Survival comparison B_n vs Q_n^*
    spec_pairs = [(3, 1), (4, 1), (5, 1), (5, 2), (6, 1), (6, 2),
                  (7, 1), (7, 2), (7, 3), (8, 1), (8, 2), (8, 3)]
    srows = []
    for (n, k) in spec_pairs:
        r = n // 2
        cB = Fr(n - 2 * k, n - k)
        cB_str = f'${cB.numerator}/{cB.denominator}$'
        if n % 2 == 1:
            cQ = Fr(r + 1 - k, r + 1)
            cQ_str = f'${cQ.numerator}/{cQ.denominator}$'
            gap = cB - cQ
            if gap == 0:
                gap_str = '$0$'
                sq_str = '$0$'
            else:
                gap_str = f'${gap.numerator}/{gap.denominator}$'
                sq = cB * cB - cQ * cQ
                sq_str = f'${sq.numerator}/{sq.denominator}$'
        else:
            cQ_sq = Fr((r - k) * (r + 1 - k), r * (r + 1))
            lo_q, hi_q = sqrt_rat_bounds(cQ_sq, digits=4)
            cQ_str = (f'$\\sqrt{{{cQ_sq.numerator}/{cQ_sq.denominator}}}$'
                      f' ($[{lo_q}, {hi_q}]$)')
            sq = cB * cB - cQ_sq
            sq_str = f'${sq.numerator}/{sq.denominator}$'
            # Outward bounds on cB - cQ = cB - sqrt(cQ_sq):
            # lo_gap = cB - hi_q (rounded down), hi_gap = cB - lo_q (rounded up)
            # Even better, compute exact rational bounds on cB - sqrt(cQ_sq)
            lo_b = dec_rat(cB, ROUND_FLOOR)
            hi_b = dec_rat(cB, ROUND_CEILING)
            gap_lo = lo_b - hi_q
            gap_hi = hi_b - lo_q
            gap_str = f'$[{gap_lo}, {gap_hi}]$'
        srows.append(
            f'$({n}, {k})$ & {cB_str} & {cQ_str} & {gap_str} & {sq_str} \\\\'
        )
    e.emit_table('survival_table_rows', '\n'.join(srows))

    # Emit specific headline numbers referenced in text directly from checked_pairs
    e.emit('t57_pairs_checked', pair_count,
           note='Admissible (n, k) pairs verified for n = 3..20')
    e.emit('t57_nmax', max_n_checked,
           note='input_param: maximum n verified for survival & gap checks')
    e.emit('lem1_rec_checks', lem1_checks,
           note='Nonbase (n, k) parallel-sum recurrence checks for n = 2..8')
    e.emit('c1_B4', checked_pairs[(4, 1)]['cB'], note='c_1(B_4)')
    c1_Q4_sq = checked_pairs[(4, 1)]['cQ_sq']
    e.emit('c1_Q4_sq', c1_Q4_sq, note='c_1(Q_4^*)^2')
    lo_q4, hi_q4 = sqrt_rat_bounds(c1_Q4_sq, digits=4)
    e.emit('c1_Q4_lo', lo_q4, tex=str(lo_q4), note='lower 4dp bound on 1/sqrt(3)')
    e.emit('c1_Q4_hi', hi_q4, tex=str(hi_q4), note='upper 4dp bound on 1/sqrt(3)')
    e.emit('gap_sq_4_1', checked_pairs[(4, 1)]['gap_sq'],
           note='c_1(B_4)^2 - c_1(Q_4^*)^2 = 1/9')
    e.emit('c1_B5', checked_pairs[(5, 1)]['cB'], note='c_1(B_5)')
    e.emit('c1_Q5', checked_pairs[(5, 1)]['cQ'], note='c_1(Q_5^*)')
    e.emit('gap_5_1', checked_pairs[(5, 1)]['gap'],
           note='c_1(B_5) - c_1(Q_5^*) = 1/12')
    e.emit('c2_B5', checked_pairs[(5, 2)]['cB'],
           note='c_2(B_5) = c_2(Q_5^*) = 1/3')
    e.emit('c2_B6', checked_pairs[(6, 2)]['cB'], note='c_2(B_6)')
    e.emit('c2_Q6_sq', checked_pairs[(6, 2)]['cQ_sq'], note='c_2(Q_6^*)^2')
    e.emit('gap_sq_6_2', checked_pairs[(6, 2)]['gap_sq'],
           note='c_2(B_6)^2 - c_2(Q_6^*)^2 = 1/12')


def check_def3_and_theorem_8(e):
    """Verify Remark 6 heterogeneous counterexample & Theorem 15."""
    # Remark 6 counterexample: y^(0) = (1, 1/100, 1) -> (1, 1/100, 0) on Q_3^*
    t = Fr(1, 100)
    y0 = [Fr(1), t, Fr(1)]
    y1 = [Fr(1), t, Fr(0)]
    q0 = q_star_odd(y0)
    q1 = q_star_odd(y1)
    infl = q0 / q1
    e.check('def3_infl_exact', infl == Fr(3434, 67))
    e.check('def3_scale_bound', q1 >= t * Fr(1, 2))
    e.emit('def3_t', t, note='Heterogeneous survivor low yield t = 1/100')
    e.emit('def3_infl', infl, note='Exact multiple inflation 3434/67')
    e.emit('def3_infl_lo', dec_rat(infl, ROUND_FLOOR),
           tex=str(dec_rat(infl, ROUND_FLOOR)),
           note='3434/67 rounded down to 4 decimals')
    e.emit('def3_infl_hi', dec_rat(infl, ROUND_CEILING),
           tex=str(dec_rat(infl, ROUND_CEILING)),
           note='3434/67 rounded up to 4 decimals')

    # Theorem 15: worked n=5 zero-earnings crossing example
    # P = (100, 100, 100, 100, 100), E = (10, 10, 10, 10, eps)
    # y = (1/10, 1/10, 1/10, 1/10, eps/100)
    P5 = [Fr(100)] * 5
    E_surv = [Fr(10)] * 4
    y_surv = [E_surv[i] / P5[i] for i in range(4)]
    lim_hm_plus = Fr(5) / sum(y_surv)
    lim_hm_minus = Fr(4) / sum(y_surv)
    e.check('t8_hm_cliff', lim_hm_minus / lim_hm_plus == Fr(4, 5))
    lim_agg_plus = sum(P5) / sum(E_surv)
    lim_agg_minus = sum(P5[:4]) / sum(E_surv)
    e.check('t8_agg_cliff', lim_agg_minus / lim_agg_plus == Fr(4, 5))
    # Q_5^* at y = (1/10, 1/10, 1/10, 1/10, 0)
    y_cross = y_surv + [Fr(0)]
    q5_zero = q_star_odd(y_cross)
    m5_zero = Fr(1) / q5_zero
    # Exact derivative dQ_5^*/dy_5 at y_cross: 1 - E_3 E_1 / E_2^2
    E1 = elem_sym(y_surv, 1)
    E2 = elem_sym(y_surv, 2)
    E3 = elem_sym(y_surv, 3)
    dQ5_zero = Fr(1) - (E3 * E1) / (E2 * E2)
    dM5_zero = -dQ5_zero / (q5_zero * q5_zero)
    e.check('t8_q5_zero', q5_zero == Fr(1, 15))
    e.check('t8_m5_zero', m5_zero == Fr(15))
    e.check('t8_dQ5_zero', dQ5_zero == Fr(5, 9))
    e.check('t8_dM5_zero', dM5_zero == Fr(-125))
    dM5_deps = dM5_zero / P5[4]
    e.check('t8_dM5_deps', dM5_deps == Fr(-5, 4))

    e.emit('t8_ex_P', P5[0].numerator,
           note='input_param: equal peer market cap in n=5 cliff example')
    e.emit('t8_ex_E', E_surv[0].numerator,
           note='input_param: surviving peer earnings in n=5 cliff example')
    e.emit('t8_hm_plus', lim_hm_plus, note='M_HM^+ limit as eps -> 0+ at n=5')
    e.emit('t8_hm_minus', lim_hm_minus, note='M_HM^+ limit as eps -> 0- at n=5')
    e.emit('t8_cliff_ratio', Fr(4, 5), note='Exact (n-1)/n cliff ratio at n=5')
    e.emit('t8_q5_zero', q5_zero, note='Q_5^* at (1/10,1/10,1/10,1/10,0)')
    e.emit('t8_m5_zero', m5_zero, note='M_5^* = 1/Q_5^* at zero crossing')
    e.emit('t8_dQ5_zero', dQ5_zero, note='dQ_5^*/dy_5 at zero crossing')
    e.emit('t8_dM5_zero', dM5_zero, note='dM_5^*/dy_5 at zero crossing')
    e.emit('t8_dM5_deps', dM5_deps, note='dM_5^*/dE_5 at zero crossing')

    # Simultaneous-zero Newton slope check across n = 3..12
    slope_checks = 0
    for n in range(3, 13):
        r = n // 2
        kmax = (n - 1) // 2
        for num_zeros in range(1, kmax + 1):
            p = n - num_zeros
            # Check both all-equal and heterogeneous positive survivors
            for surv in ([Fr(1)] * p, [Fr(i + 1, 5) for i in range(p)]):
                js = [r + 1] if n % 2 == 1 else [r, r + 1]
                for j in js:
                    Ej = elem_sym(surv, j)
                    Ejm1 = elem_sym(surv, j - 1)
                    Ejm2 = elem_sym(surv, j - 2)
                    slope = Fr(1) - (Ej * Ejm2) / (Ejm1 * Ejm1)
                    lb = Fr(1) - Fr((j - 1) * (p - j + 1), j * (p - j + 2))
                    e.check(f't8_newton_n{n}_z{num_zeros}_j{j}_{surv[0]}',
                            slope >= lb and lb > 0)
                    slope_checks += 1
    e.emit('t8_slope_checks', slope_checks,
           note='Simultaneous-zero positive slope checks for n = 3..12')
    e.emit('t8_nmax', 12,
           note='input_param: maximum n checked for simultaneous-zero slopes')

    # Signed-domain caveat witness: y_bad = (4, -1, -1, 0) in Omega_4
    y_bad = [Fr(4), Fr(-1), Fr(-1), Fr(0)]
    e1_bad = elem_sym(y_bad, 1)
    e3_bad = elem_sym(y_bad, 3)
    # Updating coord 4 to t: e_3(4,-1,-1,t) = 4 - 7t, e_1(4,-1,-1,t) = 2 + t
    # Derivative of (4 - 7t)/(2 + t) at t=0 is (-7*2 - 4*1)/4 = -18/4 = -9/2
    deriv_ratio = Fr(-7 * 2 - 4, 2 * 2)
    e.check('t8_bad_omega4', e1_bad == 2 and e3_bad == 4)
    e.check('t8_bad_deriv', deriv_ratio == Fr(-9, 2))
    # dQ_4^*/dy_4 = (-9/2) / (2 * sqrt(2)) = -9 / (4 sqrt(2)) = -sqrt(81/32)
    lo_d, hi_d = sqrt_rat_bounds(Fr(81, 32), digits=4)
    e.emit('t8_bad_e1', e1_bad, note='e_1(4, -1, -1, 0)')
    e.emit('t8_bad_e3', e3_bad, note='e_3(4, -1, -1, 0)')
    e.emit('t8_bad_deriv_ratio', deriv_ratio,
           note='d(e_3/e_1)/dy_4 at (4, -1, -1, 0)')
    e.emit('t8_bad_dQ_lo', -hi_d, tex=str(-hi_d),
           note='Lower 4dp bound on -9/(4 sqrt(2))')
    e.emit('t8_bad_dQ_hi', -lo_d, tex=str(-lo_d),
           note='Upper 4dp bound on -9/(4 sqrt(2))')


def check_propositions_9_and_10(e):
    """Verify Companion Propositions 16 and 17 in exact rational arithmetic."""
    # Proposition 16: 3-peer merge envelope at rho = 5/3
    rho = Fr(5, 3)
    pairs = [(Fr(50), Fr(5)), (Fr(120), Fr(10)), (Fr(300), Fr(25))]
    agg = sum(v for v, _ in pairs) / sum(x for _, x in pairs)
    lo_env = agg / (rho**2)
    hi_env = agg * (rho**2)
    e.check('p9_agg', agg == Fr(47, 4))
    e.check('p9_env_order', lo_env < agg < hi_env)
    e.emit('p9_rho', rho, note='Example merge distortion rho = 5/3')
    e.emit('p9_v1', pairs[0][0].numerator, note='input_param: firm 1 value')
    e.emit('p9_x1', pairs[0][1].numerator, note='input_param: firm 1 earnings')
    e.emit('p9_v2', pairs[1][0].numerator, note='input_param: firm 2 value')
    e.emit('p9_x2', pairs[1][1].numerator, note='input_param: firm 2 earnings')
    e.emit('p9_v3', pairs[2][0].numerator, note='input_param: firm 3 value')
    e.emit('p9_x3', pairs[2][1].numerator, note='input_param: firm 3 earnings')
    e.emit('p9_agg', agg, note='Aggregate ratio sum V / sum X = 47/4')
    e.emit('p9_lo', lo_env, note='Lower 3-firm merge envelope rho^-2 * agg')
    e.emit('p9_hi', hi_env, note='Upper 3-firm merge envelope rho^2 * agg')

    # Proposition 17: 2-peer MM(tau) perpetual-debt tax-shield gap (matches Sanity.lean)
    tau = Fr(1, 4)
    firms = [(Fr(100), Fr(40), Fr(12)), (Fr(200), Fr(80), Fr(28))]
    phi0 = sum(P + D for P, D, _ in firms) / sum(X for _, _, X in firms)
    phit = sum(P + (1 - tau) * D for P, D, _ in firms) / sum(
        X for _, _, X in firms
    )
    gap = phi0 - phit
    e.check('p10_phi0', phi0 == Fr(21, 2))
    e.check('p10_phit', phit == Fr(39, 4))
    e.check('p10_gap',
            gap == Fr(3, 4)
            and gap == tau * sum(D for _, D, _ in firms)
            / sum(X for _, _, X in firms))
    # Recapitalization invariance check on firm 1: D' = 80 -> P' = 100 - 30 = 70
    firms_recap = [(Fr(70), Fr(80), Fr(12)), (Fr(200), Fr(80), Fr(28))]
    phit_recap = sum(P + (1 - tau) * D for P, D, _ in firms_recap) / sum(
        X for _, _, X in firms_recap
    )
    e.check('p10_recap_inv', phit_recap == phit)
    e.emit('p10_tau', tau, note='Example corporate tax rate tau = 1/4')
    e.emit('p10_p1', firms[0][0].numerator, note='input_param: firm 1 equity')
    e.emit('p10_d1', firms[0][1].numerator, note='input_param: firm 1 debt')
    e.emit('p10_x1', firms[0][2].numerator, note='input_param: firm 1 earnings')
    e.emit('p10_p2', firms[1][0].numerator, note='input_param: firm 2 equity')
    e.emit('p10_d2', firms[1][1].numerator, note='input_param: firm 2 debt')
    e.emit('p10_x2', firms[1][2].numerator, note='input_param: firm 2 earnings')
    e.emit('p10_phi0', phi0,
           note='Gross equity-plus-debt multiple Phi_0 = 21/2')
    e.emit('p10_phit', phit, note='MM(1/4) enterprise multiple Phi_{1/4} = 39/4')
    e.emit('p10_gap', gap, note='Exact gap Phi_0 - Phi_{1/4} = 3/4')


def check_n3_nonuniqueness(e):
    """Exact n=3, y=(1,2,3) comparison of Q_3^* and B_3 (Section 8)."""
    y = [Fr(1), Fr(2), Fr(3)]
    q3 = q_star_odd(y)
    e.check('n3_q3_exact', q3 == Fr(11, 6) and Fr(1) < q3 < Fr(2))

    # Score sum of B_3 at t = Q_3^*(1,2,3), term by term
    summands = [h_score(yi / q3) for yi in y]
    e.check('n3_b3_summands_exact',
            summands == [Fr(-5, 11), Fr(1, 12), Fr(7, 18)])
    score = sum(summands)
    e.check('n3_b3_score_positive', score == Fr(7, 396) and score > 0)

    # On 1 < t < 2 the score sum is 1/t + 1 - (1/2 + 1/3) t, so clearing 6t
    # gives 5 t^2 - 6 t - 6 = 0 with positive root (3 + sqrt(9 + 30)) / 5.
    a = 6 * (1 / y[1] + 1 / y[2])
    e.check('n3_b3_quadratic_coefficients', a == Fr(5))
    for t in (Fr(6, 5), Fr(3, 2), q3, Fr(19, 10)):
        direct = sum(h_score(yi / t) for yi in y)
        e.check(f'n3_b3_quadratic_form_at_{t}',
                6 * t * direct == -(a * t * t - 6 * t - 6))
    radicand = 3 * 3 + 6 * a
    e.check('n3_b3_radicand', radicand == Fr(39))
    # Exact arithmetic in Q(sqrt(radicand)): t = u + v sqrt(radicand)
    u, v = Fr(3) / a, Fr(1) / a
    t2_rat, t2_irr = u * u + v * v * radicand, 2 * u * v
    e.check('n3_b3_root_exact',
            a * t2_rat - 6 * u - 6 == 0 and a * t2_irr - 6 * v == 0)

    # q3 < (3 + sqrt(radicand)) / 5 < 2 by squaring positive quantities
    e.check('n3_b3_strict_order',
            0 < a * q3 - 3 and (a * q3 - 3)**2 < radicand < (2 * a - 3)**2)

    s_lo, s_hi = sqrt_rat_bounds(radicand, digits=8)
    lo = dec_rat((Fr(3) + Fr(s_lo)) / a, ROUND_FLOOR)
    hi = dec_rat((Fr(3) + Fr(s_hi)) / a, ROUND_CEILING)
    e.check('n3_b3_outward_bracket',
            (a * Fr(lo) - 3)**2 <= radicand <= (a * Fr(hi) - 3)**2
            and Fr(1) < q3 < Fr(lo) < Fr(hi) < Fr(2))
    b_lo, b_hi = b_mean_bracket(y)
    e.check('n3_b3_bisection_agrees', Fr(lo) <= b_lo <= b_hi <= Fr(hi))

    # Both attain the k=1 ceiling (n-2k)/(n-k) = 1/2 at the only index k=1
    e.check('n3_both_attain_c1',
            q_star_odd([Fr(1), Fr(1), Fr(0)]) == Fr(1, 2)
            and sum(h_score(x / Fr(1, 2))
                    for x in (Fr(1), Fr(1), Fr(0))) == 0)

    e.emit('n3_q3_123', q3, note='Q_3^*(1,2,3) = 11/6')
    e.emit('n3_b3_term1', summands[0], note='h(1/t) at t = 11/6')
    e.emit('n3_b3_term2', summands[1], note='h(2/t) at t = 11/6')
    e.emit('n3_b3_term3', summands[2], note='h(3/t) at t = 11/6')
    e.emit('n3_b3_score_at_q3', score,
           note='B_3 score sum at t = Q_3^*(1,2,3)')
    e.emit('n3_b3_radicand', radicand.numerator,
           note='Radicand in B_3(1,2,3) = (3 + sqrt(39))/5')
    e.emit('n3_b3_123_lo', lo, tex=str(lo),
           note='Outward lower bound for B_3(1,2,3)')
    e.emit('n3_b3_123_hi', hi, tex=str(hi),
           note='Outward upper bound for B_3(1,2,3)')


def main() -> None:
    e = Emitter()
    check_theorems_1_to_4(e)
    check_theorems_5_to_7(e)
    check_def3_and_theorem_8(e)
    check_propositions_9_and_10(e)
    check_n3_nonuniqueness(e)

    # Section 1 witness box check
    prod_w, surv_w = witness()
    e.check('witness_self_dual', prod_w == Fr(1))
    e.check('witness_zero_surv', surv_w == Fr(2, 3))
    e.emit('witness_prod', prod_w, note='Witness box Q_5^*(y)*Q_5^*(y^-1)')
    e.emit('witness_surv', surv_w, note='Witness box Q_5^*(1,1,1,1,0)')
    e.emit('witness_lines', WITNESS_LINES,
           note='input_param: lines in the Section 1 witness box')
    e.emit('total_checks', len(e.checks),
           note='Total exact assertions executed by compute.py')
    e.save()


if __name__ == '__main__':
    main()
