"""Exact checks and bracketed numerical values for this manuscript.

Part 1 checks, in rational arithmetic, the matrix identities, polynomial
output-law bounds (including the elementary upper bound D(P_1 W_0 || P_2 W_0)
<= (1/2) log(1 / (2 eps))), and constants used in the written proof. Part 2
evaluates the simplified exponent at moderate values of eps, alpha, and lambda:
exact zero is returned on the analytically vanishing edges a_0 = 0 or b_0 = 0
(which include the three vanishing corners), and
otherwise a feasible upper bound is paired with a floating-point Lagrangian
dual lower estimate (not a rigorous outward-rounded certificate). Part 2 uses
binary64 arithmetic, and no theorem in the manuscript depends on it.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction
import math

# First Party
from ouropen_emit import Emitter


HALF = Fraction(1, 2)


# Part 1: exact arithmetic. A polynomial in eps is its coefficient tuple.

def padd(p: tuple, q: tuple) -> tuple:
    size = max(len(p), len(q))
    p = tuple(p) + (Fraction(0),) * (size - len(p))
    q = tuple(q) + (Fraction(0),) * (size - len(q))
    return tuple(x + y for x, y in zip(p, q))


def pmul(p: tuple, q: tuple) -> tuple:
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return tuple(out)


def ptrim(p: tuple) -> tuple:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return tuple(out)


def poly(*coeffs) -> tuple:
    return tuple(Fraction(c) for c in coeffs)


def witness_polynomials() -> tuple:
    e, big = poly(0, 1), poly(1, -2)
    half, less = poly(HALF), poly(HALF, -1)
    p1, p2 = [big, e, e], [e, big, e]
    w0 = [[less, e, half], [e, less, half], [e, e, big]]
    w1 = [[big, e, e], [big, e, e], [e, big, e]]
    return p1, p2, w0, w1


def output_law(p: list, w: list) -> list:
    out = []
    for z in range(3):
        total = poly(0)
        for x in range(3):
            total = padd(total, pmul(p[x], w[x][z]))
        out.append(ptrim(total))
    return out


def peval(p: tuple, x: Fraction) -> Fraction:
    return sum((c * x ** i for i, c in enumerate(p)), Fraction(0))


def exp_lower(n: int, terms: int) -> Fraction:
    """Partial sum of the exponential series: a rational lower bound."""
    total, term = Fraction(0), Fraction(1)
    for i in range(terms):
        total += term
        term = term * n / (i + 1)
    return total


def exact_checks(em: Emitter) -> None:
    p1, p2, w0, w1 = witness_polynomials()
    one = poly(1)
    for name, rows in (('p1', [p1]), ('p2', [p2]), ('w0', w0), ('w1', w1)):
        for i, row in enumerate(rows):
            total = poly(0)
            for entry in row:
                total = padd(total, entry)
            em.check(f'{name}_row{i}_sums_to_one', ptrim(total) == one)

    p1w0, p2w0 = output_law(p1, w0), output_law(p2, w0)
    p1w1, p2w1 = output_law(p1, w1), output_law(p2, w1)
    em.check('second_channel_output_laws_agree', p1w1 == p2w1)
    middle = poly(HALF, HALF, -2)
    em.check('first_channel_last_symbol', p1w0[2] == p2w0[2] == middle)
    em.check('p2w0_first_symbol', p2w0[0] == poly(0, Fraction(3, 2), -2))
    em.check('p1w0_second_symbol', p1w0[1] == poly(0, Fraction(3, 2), -2))
    em.check('p1w0_first_symbol', p1w0[0] == poly(HALF, -2, 4))
    em.check('p2w0_second_symbol', p2w0[1] == poly(HALF, -2, 4))
    tail = ptrim(padd(p1w1[1], p1w1[2]))
    em.check('p1w1_tail', tail == poly(0, 3, -3))

    # Elementary upper-bound polynomial checks on (0, 1/8]:
    # p1w0[0] < 1/2, p2w0[0] >= (5/4) eps > eps, and p1w0[1] < p2w0[1].
    for eps_q in (Fraction(1, 1000), Fraction(1, 16), Fraction(1, 8)):
        tag = f'eps_{eps_q.denominator}'
        em.check(f'ub_p1w0_0_lt_half_{tag}', peval(p1w0[0], eps_q) < HALF)
        em.check(f'ub_p2w0_0_ge_5quarter_eps_{tag}',
                 peval(p2w0[0], eps_q) >= Fraction(5, 4) * eps_q)
        em.check(f'ub_p1w0_1_lt_p2w0_1_{tag}',
                 peval(p1w0[1], eps_q) < peval(p2w0[1], eps_q))

    # exp(260) > 8 and 3 exp(-5) <= 1/2 from partial exponential sums.
    em.check('eps_at_most_one_eighth', exp_lower(260, 3) > 8)
    em.check('tail_budget', Fraction(3) / exp_lower(5, 8) <= HALF)
    em.check('exp_one_at_least_two', exp_lower(1, 2) >= 2)

    # Every bound below is affine in eps, so the endpoints 0, 1/8 suffice.
    for x in (Fraction(0), Fraction(1, 8)):
        em.check(f'quarter_rows_{x.denominator}', HALF - x >= Fraction(1, 4))
        em.check(f'half_row_{x.denominator}', 1 - x >= HALF)

    lam = Fraction(1, 64)
    shares = [HALF / 4, HALF * HALF / 4, HALF * HALF / 2]
    em.check('constraint_shares', shares == [
        Fraction(1, 8), Fraction(1, 16), Fraction(1, 8)])
    need = min(shares) - lam
    em.check('mass_lower_bound', need == Fraction(3, 64))
    em.check('mixed_lower_bound', 256 * need - 2 * (1 + HALF + HALF) == 8)


# Part 2: bracketed numerical evaluation of the simplified exponent.

def instance(eps: float) -> tuple:
    p1 = (1 - 2 * eps, eps, eps)
    p2 = (eps, 1 - 2 * eps, eps)
    w0 = ((0.5 - eps, eps, 0.5), (eps, 0.5 - eps, 0.5),
          (eps, eps, 1 - 2 * eps))
    w1 = ((1 - 2 * eps, eps, eps), (1 - 2 * eps, eps, eps),
          (eps, 1 - 2 * eps, eps))
    return p1, p2, (w0, w1)


def mix(p: tuple, w: tuple) -> tuple:
    return tuple(p[0] * w[0][z] + p[1] * w[1][z] + p[2] * w[2][z]
                 for z in range(3))


def divergence(q: tuple, r: tuple) -> float:
    """Kullback-Leibler divergence via the nonnegative Bregman sum.

    Each summand q_z log(q_z / r_z) - q_z + r_z is nonnegative termwise,
    preventing tiny negative roundoff when sum(q) differs from sum(r) by 1 ULP.
    """
    terms = []
    for x, y in zip(q, r):
        if x > 0.0:
            terms.append(max(0.0, x * math.log(x / y) - x + y))
        else:
            terms.append(max(0.0, y))
    return math.fsum(terms)


class Exponent:
    """The simplified exponent for the witness family at one (eps, alpha)."""

    def __init__(self, eps: float, alpha: float, lam: float) -> None:
        self.alpha, self.lam = alpha, lam
        self.p1, self.p2, self.channels = instance(eps)
        self.law1 = [mix(self.p1, w) for w in self.channels]
        self.law2 = [mix(self.p2, w) for w in self.channels]

    def analytic_zero_pair(self, a0: float, b0: float) -> bool:
        """True on edges a_0 = 0 or b_0 = 0, whose exact exponent is 0 (P1 W1 = P2 W1)."""
        if a0 == 0.0:
            decoy = self.p1
        elif b0 == 0.0:
            decoy = self.p2
        else:
            return False
        for _, target, w in self.terms(a0, b0):
            out = mix(decoy, w)
            if max(abs(x - y) for x, y in zip(target, out)) > 1e-14:
                return False
        return True

    def terms(self, a0: float, b0: float) -> list:
        out = []
        for k, (a, b) in enumerate(((a0, b0), (1 - a0, 1 - b0))):
            w = self.channels[k]
            if a > 0:
                out.append((a, self.law2[k], w))
            if b > 0:
                out.append((self.alpha * b, self.law1[k], w))
        return out

    @staticmethod
    def tilt(terms: list, pt: tuple, mu: float) -> tuple:
        """Return the Lagrangian minimum over Q, and the minimizing Q."""
        s = 1 / (1 + mu)
        total, laws = 0.0, []
        for weight, target, w in terms:
            t = mix(pt, w)
            raw = [math.exp(s * math.log(r) + (1 - s) * math.log(y))
                   for r, y in zip(target, t)]
            mass = math.fsum(raw)
            total -= weight * (1 + mu) * math.log(mass)
            laws.append((weight, target, w, t,
                         tuple(x / mass for x in raw)))
        return total, laws

    @staticmethod
    def slopes(laws: list) -> list:
        """Column scores c_x; the gradient in pt is -mu * c_x."""
        return [math.fsum(weight * q[z] * w[x][z] / t[z]
                          for weight, _, w, t, q in laws for z in range(3))
                for x in range(3)]

    def best_decoy(self, terms: list, mu: float, pt: tuple) -> tuple:
        """Minimize over pt in the simplex by a log-barrier Newton method."""
        s = 1 / (1 + mu)
        barrier = 1e-2 * mu / (1 + mu)
        floor = 1e-13 * mu / (1 + mu)
        while True:
            for _ in range(60):
                _, laws = self.tilt(terms, pt, mu)
                c = self.slopes(laws)
                grad = [-mu * c[x] - barrier / pt[x] for x in range(3)]
                hess = [[0.0] * 3 for _ in range(3)]
                for weight, _, w, t, q in laws:
                    score = [sum(q[z] * w[x][z] / t[z] for z in range(3))
                             for x in range(3)]
                    for x in range(3):
                        for y in range(3):
                            hess[x][y] += weight * (1 - s) * (
                                sum(q[z] * w[x][z] * w[y][z] / t[z] ** 2
                                    for z in range(3))
                                + mu * score[x] * score[y])
                for x in range(3):
                    hess[x][x] += barrier / pt[x] ** 2
                # Eliminate the last coordinate along the simplex.
                g = [grad[i] - grad[2] for i in range(2)]
                h = [[hess[i][j] - hess[i][2] - hess[2][j] + hess[2][2]
                      for j in range(2)] for i in range(2)]
                # Equal rows of W_1 leave a flat direction; keep it solvable.
                ridge = 1e-12 * (h[0][0] + h[1][1])
                h[0][0] += ridge
                h[1][1] += ridge
                det = h[0][0] * h[1][1] - h[0][1] * h[1][0]
                step = [-(h[1][1] * g[0] - h[0][1] * g[1]) / det,
                        -(h[0][0] * g[1] - h[1][0] * g[0]) / det]
                step.append(-step[0] - step[1])
                decrement = -(g[0] * step[0] + g[1] * step[1])
                size = 1.0
                for x in range(3):
                    if step[x] < 0:
                        size = min(size, -0.95 * pt[x] / step[x])
                base = self.merit(terms, pt, mu, barrier)
                while size > 1e-12:
                    new = tuple(pt[x] + size * step[x] for x in range(3))
                    if self.merit(terms, new, mu, barrier) <= base:
                        break
                    size *= 0.5
                else:
                    break
                total = math.fsum(new)
                pt = tuple(x / total for x in new)
                if decrement < 1e-3 * barrier:
                    break
            if barrier <= floor:
                return pt
            barrier = max(barrier * 0.05, floor)

    def merit(self, terms: list, pt: tuple, mu: float,
              barrier: float) -> float:
        value, _ = self.tilt(terms, pt, mu)
        return value - barrier * math.fsum(math.log(x) for x in pt)

    def bracket(self, a0: float, b0: float) -> tuple:
        """Return ordered (lower, upper) bounds on the exponent at (a0, b0).

        Returns exact (0.0, 0.0) on the analytically vanishing edges a_0 = 0 or b_0 = 0
        (which include the three vanishing corners); otherwise combines a feasible upper
        bound with a floating-point Lagrangian dual lower estimate (not an outward-rounded certificate).
        """
        if self.analytic_zero_pair(a0, b0):
            return 0.0, 0.0
        terms = self.terms(a0, b0)
        weight = math.fsum(t[0] for t in terms)
        lo, hi = math.log(1e-6), math.log(1e6)
        pt = (1 / 3, 1 / 3, 1 / 3)
        upper, lower = math.inf, 0.0
        for _ in range(44):
            mid = 0.5 * (lo + hi)
            mu = math.exp(mid)
            start = tuple(0.999 * x + 0.001 / 3 for x in pt)
            pt = self.best_decoy(terms, mu, start)
            value, laws = self.tilt(terms, pt, mu)
            c = self.slopes(laws)
            lower = max(lower, value - mu * self.lam
                        - mu * (max(c) - weight))
            used = math.fsum(v * divergence(q, t) for v, _, _, t, q in laws)
            if used <= self.lam:
                hi = mid
                upper = min(upper, math.fsum(
                    v * divergence(q, r) for v, r, _, _, q in laws))
            else:
                lo = mid
            if upper - lower < 1e-9:
                break
        if not (math.isfinite(lower) and math.isfinite(upper)):
            raise RuntimeError(
                f'non-finite bracket at {(a0, b0)}: {(lower, upper)}')
        if lower > upper:
            raise RuntimeError(
                f'inverted bracket at {(a0, b0)}: {(lower, upper)}')
        return lower, upper


CORNERS = ((1.0, 1.0), (1.0, 0.0), (0.0, 1.0), (0.0, 0.0))
CASES = (
    ('A', 1e-2, 1.0, 1 / 64, '1', '1/64'),
    ('B', 1e-3, 1.0, 1 / 64, '1', '1/64'),
    ('C', 1e-4, 1.0, 1 / 64, '1', '1/64'),
    ('D', 1e-5, 1.0, 1 / 64, '1', '1/64'),
    ('E', 1e-6, 1.0, 1 / 64, '1', '1/64'),
    ('F', 1e-4, 1.0, 0.01, '1', '1/100'),
    ('G', 1e-4, 10.0, 0.01, '10', '1/100'),
    ('H', 1e-4, 0.5, 1 / 64, '1/2', '1/64'),
    ('I', 1e-4, 2.0, 1 / 64, '2', '1/64'),
    ('J', 1e-4, 1.0, 1 / 32, '1', '1/32'),
)


def numerical_table(em: Emitter) -> None:
    rows, all_bounds = [], []
    mixed_c_val = 0.0
    scarce_corner_val = 0.0
    scarce_mixed_val = 0.0
    scarce_interior_val = 0.0
    for key, eps, alpha, lam, alpha_tex, lam_tex in CASES:
        model = Exponent(eps, alpha, lam)
        bounds = [model.bracket(*corner) for corner in CORNERS]
        all_bounds.extend(bounds)
        em.check(f'three_corners_vanish_{key}',
                 all(lo == 0.0 and hi == 0.0 for lo, hi in bounds[1:]))
        mixed = model.bracket(1.0, 0.5)
        interior_pt = model.bracket(5 / 6, 5 / 6)
        all_bounds.extend((mixed, interior_pt))
        if key == 'C':
            mixed_c_val = mixed[0]
        # Verify the elementary feasible upper bound D(P1 W0 || P2 W0) <= (1/2) log(1/(2 eps))
        # (valid for every alpha > 0, since training terms vanish at decoy P1).
        analytic_ub = divergence(model.law1[0], model.law2[0])
        em.check(f'mixed_below_analytic_ub_{key}',
                 mixed[1] <= analytic_ub + 1e-9
                 and analytic_ub < 0.5 * math.log(1.0 / (2.0 * eps)))
        best = max(hi for _, hi in bounds)
        low = max(lo for lo, _ in bounds)
        if key == 'H':
            scarce_corner_val = best
            scarce_mixed_val = mixed[0]
            scarce_interior_val = interior_pt[0]
            em.check('scarce_alpha_corner_beats_split', low > mixed[1])
            em.check('scarce_alpha_interior_beats_corner',
                     interior_pt[0] > best)
        elif key == 'A':
            em.check('corner_wins_at_largest_eps', low > mixed[1])
        else:
            em.check(f'mixed_beats_corners_{key}', mixed[0] > best)
            em.check(f'interior_beats_corners_{key}', interior_pt[0] > best)
        exponent = round(-math.log10(eps))
        rows.append(
            f'$10^{{-{exponent}}}$ & ${alpha_tex}$ & ${lam_tex}$ & '
            f'${best:.4f}$ & ${mixed[0]:.4f}$ & '
            f'${mixed[0] - best:+.4f}$ & ${interior_pt[0]:.4f}$ \\\\')

    # Verify the interior optimum at eps = 1e-4, alpha = 1, lam = 1/64 on the 25x25 grid:
    # interior point (5/6, 5/6) strictly beats the best boundary point (a_0 = 1 or b_0 = 1).
    ref_model = Exponent(1e-4, 1.0, 1 / 64)
    interior = ref_model.bracket(5 / 6, 5 / 6)
    all_bounds.append(interior)
    grid_axis = [i / 24 for i in range(25)]
    boundary_pts = (
        [(1.0, b) for b in grid_axis]
        + [(a, 1.0) for a in grid_axis[:-1]]
        + [(0.0, b) for b in grid_axis[:-1]]
        + [(a, 0.0) for a in grid_axis[1:-1]]
    )
    boundary_bounds = [ref_model.bracket(a, b) for a, b in boundary_pts]
    all_bounds.extend(boundary_bounds)
    best_boundary_hi = max(hi for _, hi in boundary_bounds)
    best_boundary_lo = max(lo for lo, _ in boundary_bounds)
    em.check('interior_beats_boundary_at_1e4',
             interior[0] > best_boundary_hi)
    em.check('interior_beats_mixed_split_at_1e4',
             interior[0] > mixed_c_val)

    widths = [hi - lo for lo, hi in all_bounds]
    ordered = all(
        math.isfinite(lo) and math.isfinite(hi) and 0.0 <= lo <= hi
        for lo, hi in all_bounds
    )
    em.check('brackets_finite_and_ordered', ordered,
             detail=f'min_width={min(widths):.3e}, max_width={max(widths):.3e}')
    em.check('brackets_narrow', ordered and max(widths) < 1e-5,
             detail=f'{max(widths):.3e}')
    em.emit_table('moderate_rows', '\n'.join(rows))
    em.emit('decoy_limit', 2 * math.log(2), fmt='.4f',
            note='limit of the decoy bound as eps tends to zero')
    em.emit('mixed_ref_1e4', mixed_c_val, fmt='.4f',
            note='numerical: exponent at (a\', b\') for eps=1e-4, alpha=1, lam=1/64')
    em.emit('interior_max_1e4', interior[0], fmt='.4f',
            note='numerical: interior grid point (5/6, 5/6) at eps=1e-4, alpha=1, lam=1/64')
    em.emit('boundary_max_1e4', best_boundary_lo, fmt='.4f',
            note='numerical: best boundary grid point at eps=1e-4, alpha=1, lam=1/64')
    em.emit('scarce_corner', scarce_corner_val, fmt='.4f',
            note='numerical: best corner at eps=1e-4, alpha=1/2, lam=1/64')
    em.emit('scarce_mixed', scarce_mixed_val, fmt='.4f',
            note='numerical: (a\', b\') at eps=1e-4, alpha=1/2, lam=1/64')
    em.emit('scarce_interior', scarce_interior_val, fmt='.4f',
            note='numerical: (5/6, 5/6) at eps=1e-4, alpha=1/2, lam=1/64')


def check_compressors(em: Emitter) -> None:
    """Verify the four singleton preimages and both tilt estimates."""
    F = Fraction
    small = F(1, 1000)
    large = F(1, 2) - small
    first = (small, large, small, large)
    second = (large, small, large, small)
    em.check('det_sources', all(min(p) > 0 and sum(p) == 1 for p in (first, second)))
    left, right = (0, 0, 1, 2), (0, 1, 2, 2)
    em.check('det_onto', set(left) == set(right) == {0, 1, 2})
    slots = ((left, second), (right, second), (left, first), (right, first))
    exceptional = []
    for channel, source in slots:
        law = tuple(sum(q for q, y in zip(source, channel) if y == z)
                    for z in range(3))
        em.check(f'det_law_{len(exceptional)}', sorted(law) == [small, large, F(1, 2)])
        rare = law.index(small)
        em.check(f'det_singleton_{len(exceptional)}', channel.count(rare) == 1)
        exceptional.append(channel.index(rare))
    em.check('det_partition', exceptional == [3, 1, 2, 0])
    for omitted, x in enumerate(exceptional):
        for i, (channel, source) in enumerate(slots):
            if i != omitted:
                mass = sum(q for q, y in zip(source, channel)
                           if y == channel[x])
                em.check(f'det_omission_{omitted}_{i}', mass >= large)

    # exp(5) has tail from order 13 bounded by a geometric series.
    exp5_upper = sum(F(5**n, math.factorial(n)) for n in range(13))
    exp5_upper += F(5**13, math.factorial(13)) / (1 - F(5, 14))
    em.check('det_exp_upper', exp5_upper < 150)
    em.check('det_exp_lower', sum(F(7, 10)**n / math.factorial(n) for n in range(5)) > 1 / large)
    em.check('det_exp_negative', sum(F(1, 4)**n / math.factorial(n) for n in range(4)) > F(32, 25))
    event_mass = 4 * (F(7, 64) - F(1, 100))
    em.check('det_weighted_mass', event_mass == F(159, 400))
    lower = 5 * event_mass - 2 * 149 * small
    em.check('det_half_split', lower == F(3379, 2000) > F(7, 5))


def main() -> None:
    em = Emitter()
    check_compressors(em)
    exact_checks(em)
    numerical_table(em)
    em.save()


if __name__ == '__main__':
    main()
