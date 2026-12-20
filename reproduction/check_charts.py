#!/usr/bin/env python3
"""Algebra of the two comparisons with [5], separate from the 128 checks.

This script uses exact rational expressions only. It checks coordinate and
coefficient identities, including the algebra at the limiting coefficients.
The sign of h, all flow arguments and the hypotheses on the limiting roots
are justified in the paper. No theorem about cycle counts is tested here.
"""
import sympy as sp


def equal(name, lhs, rhs):
    difference = sp.sympify(lhs) - sp.sympify(rhs)
    if difference.has(sp.Float):
        raise TypeError(f"{name}: inexact constant")
    residual = sp.cancel(difference)
    if residual != 0:
        raise ArithmeticError(f"{name}: residual {residual}")
    print("  OK", name)


def specialize(value, point):
    """Cancel first, and require a nonsingular rational specialization."""
    num, den = sp.cancel(value).as_numer_denom()
    den = sp.factor(den.subs(point))
    if den == 0:
        raise ZeroDivisionError("Undefined specialization")
    return sp.cancel(num.subs(point) / den)


def largest_root():
    print("Section 9.3: projection of the three-root family")
    a, b, c, e, delta, s = sp.symbols("a b c e delta s")
    X, Y, x, y = sp.symbols("X Y x y")
    G = delta * (s-a) * (s-b) * (s-c)
    a0, a1, a2 = [sp.Poly(G, s).nth(i) for i in range(3)]
    field = sp.Matrix([X+X*Y-e*Y-delta*Y**2,
                       X+Y+a0*X**2+a1*X*Y+(1+a2)*Y**2])
    M = 1 + e*c**2
    D = c-delta*c**2 + G.diff(s).subs(s, c)
    E = 1 + a2 + delta*c
    h = sp.cancel(E*M/D - (1+e*c))

    # The matrix takes (X,Y) to (x+h,y-1). Use the actual pushforward,
    # then read off coefficients in that centered basis.
    matrix = sp.Matrix([[D-c*E, E], [-c*D/M, D/M]])
    equal("Jacobian", matrix.det(), D**2/M)
    X0 = (x-E*M*y/D)/D
    Y0 = c*X0 + M*y/D
    raw = matrix * field
    centered = [sp.together(component.subs({X: X0, Y: Y0})) for component in raw]
    numerator, denominator = centered[0].as_numer_denom()
    if denominator.has(x, y):
        raise ValueError("Unexpected state-dependent denominator")
    polynomial = sp.Poly(numerator, x, y)
    linear_x, linear_y, p, B, C = [
        sp.cancel(polynomial.nth(i, j) / denominator)
        for i, j in ((1, 0), (0, 1), (2, 0), (1, 1), (0, 2))
    ]
    equal("second component in centered coordinates",
          centered[1], x-h*y+x*y)
    equal("trace at the mark", linear_x-h, 2)
    equal("coefficient p", p, (c-delta*c**2)/D)
    # Undo the centering x -> x+h and y -> y-1.
    d = linear_x + 2*p*h - B
    f = linear_y + B*h - 2*C
    j = linear_x*h - linear_y + p*h**2 - B*h + C
    equal("trace in affine coordinates", d+B-(1+2*p)*h, 2)

    # No speed of approach c -> 1 is assumed. The three quotients
    # are regular in all three variables at the displayed specialization.
    base = {c: 1, e: 0, delta: 0}
    A0, T = (1-a)*(1-b), a+b-2*a*b
    k_lim, B_lim, C_lim = [specialize(value/delta, base) for value in (1-p, B, C)]
    equal("k / delta at the limit", k_lim, A0)
    equal("B / delta at the limit", B_lim, -T)
    equal("C / delta at the limit", C_lim, -a*b)
    d_lim, j_lim, f_lim, h_lim = [specialize(value, base) for value in (d, j, f, h)]
    for name, value, expected in zip("djfh", [d_lim, j_lim, f_lim, h_lim], [2, 1, -1, 0]):
        equal(name + " at the limit", value, expected)
    return a, b, k_lim, B_lim, C_lim, d_lim, j_lim, f_lim, h_lim


def reversed_chart(limits):
    print("Section 9.3: [5, (8.1), (8.3), (9.1)]")
    a, b, k_lim, B_lim, C_lim, d_lim, j_lim, f_lim, h_lim = limits
    x, y, z, sigma = sp.symbols("x_G y_G z sigma")
    p, B, d, j, f, h = sp.symbols("p B d j f h")
    C, k, chi = -sigma**2, 1-p, 1+2*p
    lam, g = -B/sigma, -sigma*h
    # The old point is (-y,x/sigma) and the old time is -t_G.
    P = -sigma * ((-y)*x/sigma+h)
    Q = p*y**2-d*y+j+(x/sigma)*(f-B*y+C*x/sigma)
    equal("reversed first velocity", P, g+x*y)
    equal("reversed second velocity", Q, j+f*x/sigma-x**2+(-d+lam*x)*y+p*y**2)
    point = {x: sigma*z, y: (d+B*z)/chi}
    equal("line of zero divergence", (P.diff(x)+Q.diff(y)).subs(point), 0)
    barP, barQ = P.subs(point), Q.subs(point)
    N = chi*barP
    corrected = (1+p)*lam*barP/(k*chi) - barQ
    rz = point[y]
    equal("N(sigma z) / sigma", N/sigma, -chi*h+d*z+B*z**2)
    equal("N(sigma) / sigma", N.subs(z, 1)/sigma, d+B-chi*h)
    equal("Q*(sigma z)", corrected,
          (1+p)*(-B)*(-h+z*rz)/(k*chi)-j-f*z-C*z**2+(1+p)*rz**2)
    leading = sp.Poly(corrected, z).nth(2) / sigma**2
    equal("leading coefficient in x_G", leading, 1-p*(1+p)*lam**2/(k*chi**2))

    # Specialize using B/k and lambda^2/k after cancelling delta.
    R = b*(1-a)/(a*(1-b))
    equal("root ratio", R, 1+(b-a)/(a*(1-b)))
    U0 = 1-sp.Rational(2, 9)*B_lim**2/(-C_lim*k_lim)
    equal("limiting U", U0, (2-R)*(2*R-1)/(9*R))
    r0 = d_lim/3
    q0 = 2*(-B_lim)*(-h_lim+z*r0)/(3*k_lim) - j_lim - f_lim*z + 2*r0**2
    equal("Q*(0) at the limit", q0.subs(z, 0), -sp.Rational(1, 9))
    equal("Q*(sigma) at the limit", q0.subs(z, 1),
          sp.Rational(8, 9)+4*(a+b-2*a*b)/(9*(1-a)*(1-b)))


def single_direction():
    print("End of Section 8: [5, (2.2), (6.4), (7.1)]")
    x, y, p, B, C, d, j, f, h, r = sp.symbols("x y p B C d j f h r")
    chi = 1+2*p
    # Reverse x and time. Multiply the weighted divergence by y^(2+2p).
    P = p*x**2 - d*x + j + y*(f-B*x+C*y)
    Q = x*y-h
    equal("weighted divergence polynomial",
          y*(P.diff(x)+Q.diff(y))-chi*Q, -B*y**2-d*y+chi*h)
    scaled = P.subs({x: B*r*x, y: r*y})/(B*r)**2
    equal("normalized mixed coefficient", scaled.diff(x, y), -1)
    equal("normalized square coefficient", scaled.diff(y, 2)/2, C/B**2)
    L = (1-p)*C/B**2+p*(1+p)/chi**2
    equal("gap from the threshold", L+1/(4*chi**2), (B**2+4*(1-p)*C)/(4*B**2))


if __name__ == "__main__":
    reversed_chart(largest_root())
    single_direction()
