#!/usr/bin/env python3
"""Exact checks for the DH_5 manuscript. Run with Python and SymPy.

The identities are over rational function fields. Domains, signs, uniform
estimates, and theorems about flows require the proofs in the paper.
"""
import argparse
import json
from pathlib import Path

import sympy as sp

checks = {}


def zero(group, identity, expression):
    """Fail on any nonzero polynomial numerator, including under python -O."""
    if isinstance(expression, sp.MatrixBase):
        for index, component in enumerate(expression):
            zero(group, f"{identity} [{index + 1}]", component)
        return
    expression = sp.sympify(expression)
    if expression.has(sp.Float):
        raise TypeError(f"{group} / {identity}: inexact constant")
    numerator, denominator = sp.cancel(expression).as_numer_denom()
    if numerator != 0 or denominator == 0:
        raise ArithmeticError(f"{group} / {identity}: residual {numerator}/{denominator}")
    labels = checks.setdefault(group, [])
    if identity in labels:
        raise ValueError(f"duplicate identity {identity}")
    labels.append(identity)


def det(v, w):
    return v[0]*w[1] - v[1]*w[0]


# X,Y are stretched coordinates centered at the mark.
X, Y, s, u, e, a0, a1, a2, delta = sp.symbols("X Y s u e a0 a1 a2 delta")
vxy = sp.Matrix([X, Y])
A = sp.Matrix([[1, -e], [1, 1]])
Q = sp.Matrix([X*Y - delta*Y**2, a0*X**2 + a1*X*Y + (1+a2)*Y**2])
field = A*vxy + Q
M, m1, P = 1+e*s**2, 1-e*s, s-delta*s**2
G = a0+a1*s+a2*s**2+delta*s**3
H = M*P-m1*G
E = 1+a2+delta*s
D = P+G.diff(s)
line = E*M-(1+e*s)*D


def at(expression, point):
    return expression.subs(s, point)


def velocity(f):
    return f.diff(X)*field[0] + f.diff(Y)*field[1]


def normalized_geometry():
    key = "Coordinates and the two angular cubics"
    x, z, eps, C, S = sp.symbols("x z eps C S")
    conformal = sp.Matrix([x*z-delta*z**2/eps,
                            a0*eps**2*x**2+a1*eps*x*z+(1+a2)*z**2])
    zero(key, "stretch of the quadratic part",
         sp.diag(eps, 1)*conformal - Q.subs({X: eps*x, Y: z}))
    w = sp.Matrix([x, z])
    substitution = {z: eps*s*x, e: eps**2}
    zero(key, "g0 in the unstretched plane",
         (det(w, conformal)/eps - eps*x**3*G).subs(substitution))
    zero(key, "F-g0 in the unstretched plane",
         (w.dot(conformal) - det(w, conformal)/eps
          - eps*x**3*H).subs(substitution))
    chart = {X: 1/u, Y: s/u}
    zero(key, "slope speed", velocity(Y/X).subs(chart) - M-G/u)
    zero(key, "speed of inverse abscissa",
         velocity(1/X).subs(chart)+m1*u+P)
    zero(key, "equatorial angular cubic", det(vxy, Q).subs({X: 1, Y: s})-G)
    zero(key, "radial to angular ratio in polar time",
         vxy.dot(Q).subs({X: 1, Y: s})-((1+s**2)*P+s*G))
    zero(key, "rotation-invariant cubic",
         (1+e)*det(vxy, A.inv()*Q).subs({X: 1, Y: s})+H)
    rotation = sp.Matrix([[C, -S], [S, C]])
    zero(key, "invariance under common postcomposition",
         (rotation*A).inv()*(rotation*Q)-A.inv()*Q)
    R, F, T, beta = sp.symbols("R F T beta")
    ratio = R*(F*sp.cos(beta)-T*sp.sin(beta))/(F*sp.sin(beta)+T*sp.cos(beta))
    zero(key, "strict rotation derivative at the current angle",
         ratio.diff(beta).subs(beta, 0) + R*(1+(F/T)**2))
    coeff = sp.Matrix([-a0, 1-a1+e*a0, -delta-a2+e*a1, e-delta+e*a2])
    zero(key, "coefficient map of H", H-sum(coeff[i]*s**i for i in range(4)))
    zero(key, "Jacobian determinant of the coefficient map",
         coeff.jacobian([a0, a1, a2, delta]).det()-(1+e))
    zero(key, "zero of the coefficient map",
         coeff.subs({a0: 0, a1: 1, a2: 0, delta: e}))


def line_coordinates():
    key = "Affine projection and error in an invariant line"
    c, Z = sp.symbols("c Z")
    Pc, Mc, Dc, Ec, Gc, Lc = [at(f, c) for f in (P, M, D, E, G, line)]
    h = Lc/Dc
    dx, dy = field.subs(Y, Z+c*X)
    dZ = dy-c*dx
    zero(key, "normal velocity before projection",
         dZ-(Mc*X+(1+e*c)*Z+Gc*X**2+Dc*X*Z+Ec*Z**2))
    x1, y1 = Dc*X+Ec*Z, Dc*Z/Mc
    zero(key, "normal velocity including both errors",
         Dc*dZ/Mc-((x1-h)*(1+y1)+h+(Dc/Mc)*Gc*X**2))
    root_slope = (c-1)/(1+e*c)
    zero(key, "linear kernel slope", Mc+(1+e*c)*(root_slope-c))
    zero(key, "exact relation of H to the two line tests",
         (1+e*c)**3*at(H, root_slope)
         +(1+e)*((1+e*c)**2*Gc+Mc*Lc))
    zero(key, "repairing the first test by a constant", Gc.subs(a0, a0-Gc))
    Gstar = G + Lc*(s-c)/(1+e*c)
    zero(key, "preserving the chosen root", at(Gstar, c)-Gc)
    zero(key, "repairing the second test", at(E*M-(1+e*s)*(P+Gstar.diff(s)), c))
    gp, gpp = at(G.diff(s), c), at(G.diff(s, 2), c)/2
    p, k = Pc/Dc, gp/Dc
    B = Mc/Dc*(2*k*Ec-gpp)
    C = (Mc/Dc)**2*(-k*Ec**2+Ec*gpp-Dc*delta)
    zero(key, "p+k", p+k-1)
    projected = (Dc*dx+Ec*dZ).subs(a0, a0-Gc)
    nonlinear = projected-projected.diff(X).subs({X: 0, Z: 0})*X
    nonlinear -= projected.diff(Z).subs({X: 0, Z: 0})*Z
    zero(key, "three projected quadratic coefficients",
         nonlinear-(p*x1**2+B*x1*y1+C*y1**2))
    zero(key, "discriminant of the quadratic angular factor",
         B**2+4*k*C-(Mc/Dc)**2*(gpp**2-4*gp*delta))
    zero(key, "quadratic factor at the real root",
         G-Gc-(s-c)*(gp+gpp*(s-c)+delta*(s-c)**2))
    base = {a0: 0, a1: 1, a2: 0, delta: e, c: 0}
    zero(key, "exact H=0 projection at the central root",
         sp.Matrix([p, h, B-2, C+1+e]).subs(base))


def multipliers():
    key = "Multiplier and gauge derivatives"
    r, radial, angular, da, eps, alpha = sp.symbols("r F g dg eps alpha")
    dr = -r*(r+radial)/(eps*(r+angular))
    initial = r*sp.diff(dr/r, r)
    added = (dr+da)/(r+angular)+alpha*dr/r
    zero(key, "logarithmic multiplier integrand",
         initial+added-(eps*da-r-alpha*(r+radial))/(eps*(r+angular)))
    # Extract the coefficient in front of U,V after dtheta=eps ds/M.
    # cos(theta)^2=1/M, g0=eps cos(theta)^3 G. Divide by eps |cos|.
    Z = G.diff(s)-alpha*P-(3+alpha)*e*s*G/M
    for sign in (1, -1):
        g0 = sign*G/M
        F = sign*(G+H)/M
        dg = sign*(G.diff(s)-3*e*s*G/M)
        zero(key, f"half-plane integrand {sign:+}",
             (dg-u-alpha*(u+F))/((u+g0)*M)
             -(sign*Z-(1+alpha)*u)/(M*u+sign*G))
    listed = (a1+(2*a2-alpha-(3+alpha)*e*a0)*s
              +((3+alpha)*delta-(2+alpha)*e*a1)*s**2
              -e*((1+alpha)*a2+alpha)*s**3)
    zero(key, "tail polynomial", M*Z-listed)
    zero(key, "right gauge logarithmic derivative",
         -(m1*u+P)/(M*u+G)+m1/M+H/(M*(M*u+G)))
    V = sp.Symbol("V")
    F2 = V*(P-m1*V)/(M*V-G)
    zero(key, "left gauge equation", F2+m1*V/M-V*H/(M*(M*V-G)))
    zero(key, "left variation", F2.diff(V)+m1/M+H*G/(M*(M*V-G)**2))


def equator_passages():
    key = "Lower passage and phases at q=0"
    t, w, V = sp.symbols("t w V")
    chart = {X: -t/w, Y: -1/w}
    Gb = a0*t**3+a1*t**2+a2*t+delta
    Db = t**2+e-Gb/w
    fb = -(1+t)*w+1+a2+a1*t+a0*t**2
    zero(key, "speed of minus X/Y", velocity(-X/Y).subs(chart)-Db)
    zero(key, "speed of minus 1/Y", velocity(-1/Y).subs(chart)-fb)
    v = fb/Db
    dv = fb.diff(w)-(-Db.diff(t))
    zero(key, "slope trap in physical time",
         -Db*v.diff(t)+fb*v.diff(w) - (-fb.diff(t)+dv*v-Db.diff(w)*v**2))
    zero(key, "logarithmic change of angular speed",
         (-Db*Db.diff(t)+fb*Db.diff(w))/Db - (-Db.diff(t)+Db.diff(w)*v))
    zero(key, "first derivative of finite passage equation",
         v.diff(w)-(-(1+t)-v*Db.diff(w))/Db)
    zero(key, "second derivative of finite passage equation",
         v.diff(w, 2)+(2*v.diff(w)*Db.diff(w)+v*Db.diff(w, 2))/Db)
    zero(key, "limiting strip solution",
         (fb-Db).subs({w: 1-t, a0: 0, a1: 0, a2: 0, delta: 0, e: 0}))
    d_s, d_V = M-G/V, P-m1*V
    F1 = (M*w-G/s**2)/(1-delta*s-m1*s*w)
    zero(key, "left logarithmic clock", (V*d_s/(s*d_V)).subs(V, s**2*w)-F1)
    zero(key, "left exit equation", (s*(d_V/d_s/s**2-2*V/s**3)).subs(V, s**2*w)
         - ((P/s-m1*s*w)/(M-G/(s**2*w))-2*w))
    r, ell = sp.symbols("r ell")
    right = 1-s+(r-1)*sp.exp(r-s)
    left = s-1+(1-ell)*sp.exp(ell-s)
    zero(key, "limiting right orbit", right.diff(s)+s+right)
    zero(key, "limiting left orbit", left.diff(s)-s+left)
    zero(key, "right phase intercept", at(right, r))
    zero(key, "left phase intercept", at(left, ell))
    zero(key, "finite passage input derivative", left.diff(ell)+ell*sp.exp(ell-s))
    zero(key, "finite passage output derivative at r=1",
         1/right.diff(r).subs(r, 1)-sp.exp(s-1))
    zero(key, "transversality of the left exit",
         (1-2*V*d_s/(s*d_V))-(1-2*(M*V-G)/(s*(P-m1*V))))
    zero(key, "limiting logarithmic derivative of the left map",
         left.diff(ell, 2)/left.diff(ell)-(1+ell)/ell)


def exterior_cubic():
    key = "Pairing the exterior integrals at q=0"
    l, r, x, z, h = sp.symbols("l r x z h")
    a, b, gp_l, gp_r = -at(G, l), at(G, r), at(G.diff(s), l), at(G.diff(s), r)
    shift = r-l
    L = P + G.diff(s)/3
    zero(key, "linear correction", L - ((1+2*a2/3)*s+a1/3))
    zero(key, "absolute convergence after cancellation",
         L/G-P/G-G.diff(s)/(3*G))
    hp, pp = at(L, l)/at(L, r), at(P, l)/at(P, r)
    zero(key, "exact cancellation in curvature",
         gp_r-gp_l/hp-at(P, l)/at(L, l)*(gp_r-gp_l/pp))
    project = (r-l*x)/(1-x)
    cubic_x = b+(shift*gp_r-3*b)*x+(shift*gp_l-3*a)*x**2+a*x**3
    zero(key, "projective cubic", (1-x)**3*at(G, project)-cubic_x)
    zero(key, "value at the vertical", cubic_x.subs(x, 1)-delta*shift**3)
    zero(key, "linear numerator after projection",
         (1-x)*at(L, project) - at(L, r)+x*at(L, l))
    zero(key, "Jacobian", project.diff(x)-shift/(1-x)**2)
    B, C, D0, A0 = sp.symbols("B C D0 A0")
    polynomial = B+C*z+D0*z**2+z**3
    endpoints = {B: b*h**3/a, C: h**2*(shift*gp_r-3*b)/a,
                 D0: h*(shift*gp_l-3*a)/a}
    zero(key, "scaled denominator",
         h**3*cubic_x.subs(x, z/h)/a-polynomial.subs(endpoints))
    q = polynomial/A0
    qstar = sp.cancel(z**3*q.subs(z, 1/z))
    integral = (1-z)/q
    paired = integral+integral.subs(z, 1/z)/z**2
    target = (1-z)**2*((1-B)*(1-z)**2+(3*(1-B)-C+D0)*z)/(A0*q*qstar)
    zero(key, "reciprocal pairing", paired-target)

    # Translate l to zero. Write Q2(l)=q0, Q2(r)/q0=V, (r-l)=d.
    d, theta, V, q0 = sp.symbols("d theta V q0")
    c = d/(1+theta)
    Q2 = q0+(q0*(V-1)-d**2)*s/d+s**2
    exact_G = delta*(s-c)*Q2
    aa, bb = -at(exact_G, 0), at(exact_G, d)
    B1 = bb*h**3/aa
    C1 = h**2*(d*at(exact_G.diff(s), d)-3*bb)/aa
    D1 = h*(d*at(exact_G.diff(s), 0)-3*aa)/aa
    expr = (h**2*((1-theta)*V-theta)+h*(1-theta+V)+3*theta*h**3*V
            -h*(1-h*theta)*d**2/q0)
    zero(key, "ratio when the line is invariant", bb/aa-theta*V)
    zero(key, "exact invariant-line obstruction", C1-D1+3*B1-expr)
    at_one = (expr+h*(1-h*theta)*d**2/q0).subs(V, 1)
    zero(key, "affine majorant at one",
         at_one-(h**2+2*h)-theta*h*(3*h+1)*(h-1))


def projected_passages():
    key = "Dynamics at q=1"
    x, y, p, d, j, f, B, C, h = sp.symbols("x y p d j f B C h")
    t, w, z, xi, mu, n = sp.symbols("t w z xi mu n")
    dx = p*x**2+d*x+j+y*(f+B*x+C*y)
    dy = x*y+h

    def change(g):
        return g.diff(x)*dx+g.diff(y)*dy

    zero(key, "divergence divided by the weight",
         dx.diff(x)+dy.diff(y)-(1+2*p)*dy/y - (d+B*y-(1+2*p)*h/y))
    rho = xi**2/(1+xi)
    v = 1/(1+xi)
    zero(key, "height scale", xi*rho.diff(xi)/rho-1-v)
    for sign in (1, -1):
        H1 = sign*h/(xi*rho)
        strip = {x: sign*xi, y: w*rho}
        F = (p+sign*d/xi+j/xi**2+(f*v+sign*B*(1-v))*w
             + C*(1-v)**2*w**2)
        zero(key, f"log abscissa velocity {sign:+}", (dx/x**2).subs(strip)-F)
        dw = (dy/x/rho).subs(strip)-w*xi*rho.diff(xi)/rho*F
        zero(key, f"normalized height velocity {sign:+}",
             dw-((1-(1+v)*F)*w+H1))
        zero(key, f"base derivative of forcing {sign:+}",
             xi*H1.diff(xi)+(2+v)*H1)
        k = sp.Symbol("k")
        zero(key, f"equation for reference graph {sign:+}",
             ((dw-w*xi*H1.diff(xi)*F/H1)/H1
              - ((1+F)*k+1)).subs(w, H1*k))
    top = {x: u/n, y: 1/n}
    dk, k0, w1, w2 = sp.symbols("dk k0 w1 w2")
    forcing = h/(xi*rho)
    reference = rho*forcing*k0
    dref = xi*reference.diff(xi)+reference.diff(k0)*dk
    zero(key, "reference graph derivative", dref/rho-forcing*(dk-k0))
    # w1,w2 denote the two horizontal velocities F at w and at w0.
    W = rho*w-reference
    actual = rho*w+h/xi-dref*w1
    on_graph = reference+h/xi-dref*w2
    zero(key, "exact equation for W before time change",
         actual-on_graph-W*(1-dref/rho*(w1-w2)/(w-forcing*k0)))
    Fplus = p+d/xi+j/xi**2+(f*v+B*(1-v))*w+C*(1-v)**2*w**2
    zero(key, "outward orientation on a constant height section",
         (dy-w*rho.diff(xi)*dx).subs({x: xi, y: w*rho})
         -xi*rho*((1-(1+v)*Fplus)*w+forcing))
    zero(key, "upper coordinate speed", (change(x/y)/y).subs(top)
         - (-(1-p)*u**2+B*u+C+n*(d*u+f)+n**2*(j-h*u)))
    zero(key, "inverse height", (change(1/y)/y).subs(top)+u*n+h*n**3)
    out = {y: x**2*z}
    zero(key, "outgoing graph", (x*change(y/x**2)/dx).subs(out)
         - ((z+h/x**3)/(p+d/x+j/x**2+z*(f+B*x+C*x**2*z))-2*z))
    central = {x: mu*t, y: mu**2*z}
    zero(key, "horizontal central scaling", dx.subs(central)/mu**2
         - (p*t**2+d/mu*t+j/mu**2+z*(f+B*mu*t+C*mu**2*z)))
    zero(key, "vertical central scaling", dy.subs(central)/mu**3-t*z-h/mu**3)

    ell, kappa = sp.symbols("ell kappa")
    # Check the two open branches of the limiting gauge at fixed x.
    right_X = x-y+1
    slope = (y-1)/right_X
    start = -1/(1+ell)
    branch = -start*sp.exp(start-slope)
    zero(key, "slope derivative at fixed abscissa", slope.diff(y)-x/right_X**2)
    zero(key, "linear branch of the gauge", (-right_X*slope).diff(y)+1)
    zero(key, "exponential branch of the gauge",
         (right_X*branch).diff(y)+(2+slope)*branch)
    fixed_slope = sp.cancel(slope.subs(x, 0))
    junction = start.subs(ell, 0)
    zero(key, "gauge along the constant slope at x=0",
         -right_X.subs(x, 0)*junction*sp.exp(junction-fixed_slope)-1+y)
    zero(key, "right derivative at the junction",
         (2+start)*start+1-(1+start)**2)
    x0 = (ell+(ell+1)*t)*sp.exp(t)
    y0 = 1+(-1+(ell+1)*t)*sp.exp(t)
    zero(key, "departure abscissa", x0.diff(t)-1-2*x0+y0)
    zero(key, "departure height", y0.diff(t)-x0)
    R = (ell+1)*sp.exp(1/(ell+1))
    zero(key, "height-one crossing", x0.subs(t, 1/(ell+1))-R)
    zero(key, "crossing height", y0.subs(t, 1/(ell+1))-1)
    zero(key, "logarithmic derivative of crossing", ell*R.diff(ell)/R-ell**2/(1+ell)**2)
    linear = sp.Matrix([[2, -1-kappa**2], [1, 0]])
    I2 = sp.eye(2)
    fundamental = sp.exp(t)*(sp.cos(kappa*t)*I2
                               +sp.sin(kappa*t)*(linear-I2)/kappa)
    zero(key, "linear comparison flow", fundamental.diff(t)-linear*fundamental)
    zero(key, "linear half-turn", fundamental.subs(t, sp.pi/kappa)
         +sp.exp(sp.pi/kappa)*I2)


def comparison_derivatives():
    key = "Signs and rates in the return comparisons"
    gp, gl, b1, err = sp.symbols("g_right g_left dlogb1 error_prime")
    ratio = gp/gl*(1+gl*b1)/(1+gp*err)
    zero(key, "implicit derivative of the upper relation",
         -ratio/gp+1/gl+b1-err*ratio)
    gp1, gl1, db1, d2err = sp.symbols("gprime_right gprime_left d2logb1 err_second")
    # D_r = g_right * d/dr. Differentiate along r=R(l).
    directions = {gp: gp1*ratio, gl: gl1, b1: db1, err: d2err*ratio}
    derivative = sum(ratio.diff(var)*val for var, val in directions.items())
    N, Den = 1+gl*b1, 1+gp*err
    D2 = gp*(gp1*err+gp*d2err)
    second = (gp1*N/Den-gl1)/gl+(gl1*b1+gl*db1)/N-N*D2/(gl*Den**2)
    zero(key, "unestimated curvature of the inverse upper map", derivative/ratio-second)
    a, b, c, m, z = sp.symbols("a b c m z")
    # For A o return = B at a neutral point, A'=B'=m, A''=a, B''=b.
    difference = (a-b)*z**2/2
    returned = z + (b-a)*z**2/(2*m)
    residual = m*returned + a*returned**2/2 - (m*z+b*z**2/2)
    zero(key, "second jet of the inverse composition", residual.diff(z, 2).subs(z, 0))
    zero(key, "signed displacement at a neutral cycle",
         returned.diff(z, 2)+difference.diff(z, 2)/m)
    f, rate, beta = sp.symbols("f rate beta")
    td = 1/(1/rate-beta)
    zero(key, "corrected drift", f*(beta-1/rate)+f/td)
    drate, dbeta = sp.symbols("rate_derivative beta_derivative")
    zero(key, "derivative of the corrected drift",
         td.diff(rate)*drate+td.diff(beta)*dbeta
         -(drate+rate**2*dbeta)/(1-rate*beta)**2)
    # G(y) = K Psi(F_minus(Y(y))/K), y=log X. L = d log Y / dy.
    dp, dm, L, res, K = sp.symbols("Dplus Dminus L psi1 K")
    Fp, Fm, dL, ddp, ddm, psi2 = sp.symbols("Fp Fm L1 Dplus1 Dminus1 psi2")
    forward_ratio = Fp*dm/(Fm*res*L*dp)
    directions = {Fp: -Fp/dp, Fm: -Fm*L/dm, dp: ddp,
                  dm: L*ddm, res: -psi2*Fm*L/(K*dm), L: dL}
    derivative = sum(forward_ratio.diff(var)*val for var, val in directions.items())
    claimed = -(1+ddp)/dp + L*(1+ddm)/dm - dL/L + psi2*Fm*L/(K*dm*res)
    zero(key, "log derivative of inverse-to-forward ratio", derivative/forward_ratio-claimed)
    roots = (a, b, c)
    product = sp.prod(s-i for i in roots)
    residues = {i: at(P, i)/at(product.diff(s), i) for i in roots}
    zero(key, "equatorial residues", sum(residues[i]/(s-i) for i in roots)-P/product)
    zero(key, "residue sum", sum(residues.values())+delta)
    nu = at(P, c)*(b-a)/(at(P, a)*(c-b))
    zero(key, "power exponent", residues[c]/residues[a]-nu)
    nu0 = nu.subs({c: 1, delta: 0})
    zero(key, "limiting exponent", nu0-(b-a)/(a*(1-b)))
    zero(key, "example a=1/2, b=3/5",
         nu0.subs({a: sp.Rational(1, 2), b: sp.Rational(3, 5)})-sp.Rational(1, 2))


def unfolding():
    key = "Analytic changes in the seven-parameter unfolding"
    x, y, a, b, q, r, t = sp.symbols("x y a b q r t")
    variables = [a, b, q, r, t]
    origin = {var: 0 for var in variables}
    position = sp.Matrix([x+a, q*x+(1+r)*y+b])
    xx, yy = position
    pullback = (1+t)*position.jacobian([x, y]).inv()*sp.Matrix([xx*yy, yy*(yy-1)])
    columns = pullback.jacobian(variables).subs(origin)
    expected = sp.Matrix([[y, x, x**2, x*y, x*y], [0, 2*y-1, x*y-x, y**2, y**2-y]])
    zero(key, "derivative in translation, shear, scale and time", columns-expected)
    # Order monomials in each component as 1,x,y,x^2,xy,y^2.
    family = [(1, 0), (x, 0), (x**2, 0), (y**2, 0), (x*y, 0), (0, x**2), (0, x*y)]
    directions = family + [columns.col(index) for index in range(5)]
    basis = sp.Matrix([[sp.Poly(entry, x, y).coeff_monomial(monomial)
                        for entry in pair for monomial in (1, x, y, x**2, x*y, y**2)]
                       for pair in directions])
    zero(key, "determinant of the twelve directions", basis.det()-1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path,
                        help="Write a machine-readable inventory of the checked identities.")
    args = parser.parse_args()
    for check in (normalized_geometry, line_coordinates, multipliers,
                  equator_passages, exterior_cubic, projected_passages,
                  comparison_derivatives, unfolding):
        check()
    count = sum(map(len, checks.values()))
    for section, labels in checks.items():
        print(f"{len(labels):3d}  {section}")
    print(f"PASS: {count} exact scalar equalities")
    result = {"domain": "exact symbolic arithmetic (no samples)",
              "count": count, "zero_residuals": checks}
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
