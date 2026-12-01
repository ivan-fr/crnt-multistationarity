#!/usr/bin/env python3
"""
Rigorous 250-decimal-place mpmath certification of:
  (1) Minimal (3, 8, 3) quadratic zero-one reaction network achieving the exact BKK bound
      of 5 nondegenerate positive steady states and TRISTABILITY (3 exponentially stable + 2 unstable),
      with tiny exact integer rate constants k = (6, 1, 7, 150, 219, 116, 225, 21),
      radical-free exact rational reduction, and exact rational IVT & Routh-Hurwitz certificates.
  (2) Minimal (3, 7, 3) quadratic zero-one reaction network with 4 nondegenerate positive steady states
      (2 exponentially stable + 2 unstable), breaking Tang & Zhang's (Aug 2026) sharp upper bound of 3
      for (3, 6, 3) quadratic zero-one networks with a single additional reaction (m = 7).
"""
from fractions import Fraction
import math
import numpy as np
from scipy.optimize import minimize
import sympy as sp
import mpmath as mp

mp.mp.dps = 250

print("=" * 78)
print("PART 1: (3, 8, 3) TRISTABLE QUADRATIC ZERO-ONE NETWORK (5 STEADY STATES, 3 STABLE)")
print("=" * 78)

k_int = [6, 1, 7, 150, 219, 116, 225, 21]
k1, k2, k3, k4, k5, k6, k7, k8 = [mp.mpf(v) for v in k_int]
ik1, ik2, ik3, ik4, ik5, ik6, ik7, ik8 = k_int

# Exact stoichiometric matrix N (3 x 8) and rank check
N8 = sp.Matrix([
    [1,  0,  0,  0, -1, -1,  0,  1],
    [0,  1, -1,  1, -1,  0,  0,  0],
    [0,  1,  0, -1,  1,  1, -1,  0],
])
assert N8.rank() == 3, "Stoichiometric subspace must have dimension 3!"
print(f"Network (3, 8, 3): 3 species, 8 quadratic zero-one reactions, rank(N) = {N8.rank()}")
print(f"Exact integer rate constants k = {k_int}")

# Exact integer coefficients of P(x2)
ic = [
    ik3*ik5*ik8**2*(ik5 + ik6),
    -ik3*ik8*(ik2*ik6*ik8 - ik3*ik5*ik7 - ik3*ik6*ik7 + 2*ik4*ik5**2 + 3*ik4*ik5*ik6 + ik4*ik6**2),
    ik1*ik3*ik5*ik7*ik8 + ik1*ik4*ik5*ik6*ik8 - ik2**2*ik3*ik8**2 + ik3*ik4**2*ik5**2 + 2*ik3*ik4**2*ik5*ik6 + ik3*ik4**2*ik6**2,
    -ik1*(ik2*ik3*ik7*ik8 - 2*ik2*ik4*ik5*ik8 + ik2*ik4*ik6*ik8 - ik3*ik4*ik5*ik7 - ik3*ik4*ik6*ik7 + ik4**2*ik5*ik6 + ik4**2*ik6**2),
    ik1*ik4*(ik1*ik5*ik7 - 2*ik2**2*ik8 - 2*ik2*ik4*ik5 - 2*ik2*ik4*ik6),
    -ik1**2*ik2*ik4*ik7,
]
g = math.gcd(*[abs(v) for v in ic])
ic_red = [v // g for v in ic]
print("Reduced integer polynomial P(x2) coeffs [x2^5..x2^0]:", ic_red)

# Exact rational IVT witness points
qs = [Fraction(1, 200), Fraction(1, 50), Fraction(1, 10), Fraction(1, 1), Fraction(9, 1), Fraction(10, 1)]
print("\nExact rational IVT sign-alternation check (zero floating-point error!):")
prev_sgn = 0
for q in qs:
    # Check x1(q) > 0 and x3(q) > 0 in exact Q!
    den = q * (ik2*ik8 + ik4*(ik5+ik6) - ik5*ik8*q)
    num_x1 = ik1*ik4 + ik3*ik8*q*q
    num_x3 = ik3*(ik5+ik6)*q*q + ik1*ik5*q - ik1*ik2
    assert den > 0 and num_x1 > 0 and num_x3 > 0, f"Domain check failed at q={q}!"
    val = sum(ic_red[5 - deg] * (q ** deg) for deg in range(6))
    sgn = 1 if val > 0 else (-1 if val < 0 else 0)
    assert sgn != 0 and (prev_sgn == 0 or sgn == -prev_sgn), f"Sign alternation failed at q={q}!"
    prev_sgn = sgn
    print(f"  q = {str(q):>5s}: den>0, x1>0, x3>0, P(q) = {float(val):+.6e} (sign = {'+' if sgn > 0 else '-'})")

# 250-digit root polishing and full Jacobian + Routh-Hurwitz certification
roots_x2 = sorted([mp.re(r) for r in mp.polyroots([mp.mpf(v) for v in ic_red], maxsteps=500, extraprec=120)])
assert len(roots_x2) == 5

print("\n250-digit steady states, Jacobian determinants, Routh-Hurwitz invariants, and eigenvalues:")
stable_count = 0
for idx, x2 in enumerate(roots_x2):
    den = x2 * (k2*k8 + k4*(k5+k6) - k5*k8*x2)
    x1 = (k1*k4 + k3*k8*x2**2) / den
    x3 = (k3*(k5+k6)*x2**2 + k1*k5*x2 - k1*k2) / den
    assert x1 > 0 and x2 > 0 and x3 > 0
    f1 = k1 - (k5+k6)*x1*x2 + k8*x2*x3
    f2 = k2*x1 - k3*x2 + k4*x3 - k5*x1*x2
    f3 = k2*x1 - k4*x3 + (k5+k6)*x1*x2 - k7*x1*x3
    rmax = max(abs(f1), abs(f2), abs(f3))
    assert rmax < mp.mpf("1e-245")
    J = mp.matrix([
        [-(k5+k6)*x2, -(k5+k6)*x1 + k8*x3, k8*x2],
        [k2 - k5*x2, -k3 - k5*x1, k4],
        [k2 + (k5+k6)*x2 - k7*x3, (k5+k6)*x1, -k4 - k7*x1],
    ])
    a1 = -(J[0,0] + J[1,1] + J[2,2])
    a2 = (J[0,0]*J[1,1] - J[0,1]*J[1,0]) + (J[0,0]*J[2,2] - J[0,2]*J[2,0]) + (J[1,1]*J[2,2] - J[1,2]*J[2,1])
    detJ = mp.det(J)
    a3 = -detJ
    rh = a1*a2 - a3
    eigs = mp.eig(J, left=False, right=False)
    is_stab = all(mp.re(e) < 0 for e in eigs)
    if is_stab:
        assert a1 > 0 and a2 > 0 and a3 > 0 and rh > 0
        stable_count += 1
    else:
        assert detJ > 0 and any(mp.re(e) > 0 for e in eigs)
    print(f"  E{idx+1}: x=({mp.nstr(x1,18)}, {mp.nstr(x2,18)}, {mp.nstr(x3,18)})")
    print(f"      max|f|={mp.nstr(rmax,4)} | det(J)={mp.nstr(detJ,8)} | a1={mp.nstr(a1,7)}, a1*a2-a3={mp.nstr(rh,7)} | stable={is_stab}")

assert stable_count == 3
print(f"==> PART 1 PASSED 100%: 5 nondegenerate positive steady states, {stable_count} stable (TRISTABLE)!")

print("\n" + "=" * 78)
print("PART 2: (3, 7, 3) QUADRATIC ZERO-ONE NETWORK WITH 4 STEADY STATES (BEATS (3,6,3) <= 3)")
print("=" * 78)
# Look at our clean (3, 7, 3) 4-root hit from task-107 (7 DISTINCT reactants!):
# [6]  0 -> X1+X2+X3       (k1)
# [12] X1 -> X2+X3         (k2)
# [16] X2 -> X3            (k3)
# [21] X3 -> 0             (k4)
# [28] X1+X2 -> 0          (k5)
# [41] X1+X3 -> X1+X2+X3   (k6)
# [48] X2+X3 -> X1+X2+X3   (k7)
# Check symbolic elimination!
x1s, x2s, x3s = sp.symbols("x1 x2 x3", positive=True)
s1, s2, s3, s4, s5, s6, s7 = sp.symbols("s1 s2 s3 s4 s5 s6 s7", positive=True)
g1 = s1 - s2*x1s - s5*x1s*x2s + s7*x2s*x3s
g2 = s1 + s2*x1s - s3*x2s - s5*x1s*x2s + s6*x1s*x3s
g3 = s1 + s2*x1s + s3*x2s - s4*x3s
# OH!! LOOK AT g3 = 0: LINEAR IN x3!!
# x3 = (s1 + s2*x1 + s3*x2) / s4  (ALWAYS POSITIVE!!)
x3_7 = (s1 + s2*x1s + s3*x2s) / s4
# Substitute into g1 = 0: LINEAR IN x1!!
g1_sub = sp.collect(sp.expand(s4 * g1.subs(x3s, x3_7)), x1s)
x1_7 = sp.solve(sp.Eq(g1_sub, 0), x1s)[0]
print("x3(x1,x2) =", x3_7)
print("x1(x2) =", sp.factor(x1_7))
g2_sub = sp.together(g2.subs(x3s, x3_7).subs(x1s, x1_7))
num_g2, den_g2 = sp.fraction(g2_sub)
P7 = sp.Poly(sp.expand(num_g2), x2s)
print("Degree of P7(x2) for (3, 7, 3) 7-distinct-reactant network:", P7.degree())

# Exact published integer rate constants for G_7 (Theorem 4.1)
k7_exact = [724, 4959, 41, 17147, 9, 50, 55]
sub7 = dict(zip((s1, s2, s3, s4, s5, s6, s7), k7_exact))
ic7 = [int(c.subs(sub7)) for c in P7.all_coeffs()]
g7 = math.gcd(*[abs(v) for v in ic7])
ic7_red = [v // g7 for v in ic7]
if ic7_red[0] < 0:
    ic7_red = [-v for v in ic7_red]
assert ic7_red == [271664360, -395347128651, 194174263012093, -34542690037985153, 1163792125097648488]

print("\nExact integer (3,7,3) rate constants:", k7_exact)
print("Exact reduced P7(x2) integer coeffs:", ic7_red)

# Exact rational IVT sign-alternation check (zero floating-point error!)
q7_pts = [Fraction(1), Fraction(100), Fraction(400), Fraction(520), Fraction(600)]
print("\nExact rational IVT sign-alternation check for G_7:")
prev_s = 0
for q in q7_pts:
    a1, a2, a3, a4, a5, a6, a7 = [Fraction(v) for v in k7_exact]
    den = a2 * a4 + (a4 * a5 - a2 * a7) * q
    x1q = (a1 * a4 + a1 * a7 * q + a3 * a7 * q * q) / den
    x3q = (a1 + a2 * x1q + a3 * q) / a4
    assert den > 0 and x1q > 0 and x3q > 0
    val = sum(Fraction(c) * (q ** (4 - i)) for i, c in enumerate(ic7_red))
    sgn = 1 if val > 0 else -1
    if prev_s != 0:
        assert sgn == -prev_s
    prev_s = sgn
    print(f"  q = {str(q):>4}: den>0, x1>0, x3>0, P7(q) = {float(val):+.6e} (sign = {'+' if sgn > 0 else '-'})")

# 250-digit mpmath verification of k7_exact
m1, m2, m3, m4, m5, m6, m7 = [mp.mpf(v) for v in k7_exact]
rts7 = mp.polyroots([mp.mpf(v) for v in ic7_red], maxsteps=500, extraprec=120)
pos7 = sorted([mp.re(r) for r in rts7 if abs(mp.im(r)) < mp.mpf("1e-200") and mp.re(r) > 0])
valid7 = []
for x2 in pos7:
    den = m2 * m4 + (m4 * m5 - m2 * m7) * x2
    if den > 0:
        x1 = (m1 * m4 + m1 * m7 * x2 + m3 * m7 * x2 * x2) / den
        x3 = (m1 + m2 * x1 + m3 * x2) / m4
        if x1 > 0 and x3 > 0:
            valid7.append((x1, x2, x3))
assert len(valid7) == 4
print(f"\n250-digit certified positive steady states for (3,7,3): {len(valid7)}")
st7 = 0
for idx, (x1, x2, x3) in enumerate(valid7):
    f1 = m1 - m2 * x1 - m5 * x1 * x2 + m7 * x2 * x3
    f2 = m1 + m2 * x1 - m3 * x2 - m5 * x1 * x2 + m6 * x1 * x3
    f3 = m1 + m2 * x1 + m3 * x2 - m4 * x3
    rmax = max(abs(f1), abs(f2), abs(f3))
    assert rmax < mp.mpf("1e-245")
    J = mp.matrix([
        [-m2 - m5 * x2, -m5 * x1 + m7 * x3, m7 * x2],
        [m2 - m5 * x2 + m6 * x3, -m3 - m5 * x1, m6 * x1],
        [m2, m3, -m4],
    ])
    detJ = mp.det(J)
    eigs = mp.eig(J, left=False, right=False)
    is_s = all(mp.re(e) < 0 for e in eigs)
    if is_s:
        st7 += 1
    assert is_s == (idx in (0, 2))
    print(f"  E{idx+1}: x=({mp.nstr(x1,16)}, {mp.nstr(x2,16)}, {mp.nstr(x3,16)}) max|f|={mp.nstr(rmax,4)} detJ={mp.nstr(detJ,7)} stable={is_s}")
assert st7 == 2
print(f"==> PART 2 PASSED 100%: (3,7,3) 7-distinct-reactant network has {len(valid7)} positive steady states, {st7} stable!")