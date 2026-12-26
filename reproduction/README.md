# The Hausdorff cyclicity of DH₅ is two

This package contains the independently compilable English paper and supplementary
symbolic checks. The main file is `manuscript/dh5.tex`, with its bibliography.
The four figures are drawn from TikZ sources in `manuscript/figures/`.
Compilation and algebraic verification can be performed offline.

## Reading the paper

Section 1 defines the counting convention and states Theorems A and B. Propositions
2.2 and 2.4 and Section 3 show how two local estimates exclude a third cycle.
Sections 4–8 prove these estimates, and the appendix proves the phase projection
lemma. Section 9 constructs examples attaining both the cycle-count bound and the
logarithmic angular-width bound. For the coexistence construction, start with
(9.1)–(9.3) and Section 9.2.

Only cycles that individually approach the entire graphic in the compactified
plane are counted. A marked periodic orbit encloses the continued source.
Proposition 2.2 establishes equivalence of this criterion with approximation of
the entire graphic in the stated small neighborhood. Section 9.2 specifies the
first-return maps on four sections. Only positive phase differences correspond
to actual returns; at zero, the displacement is extended continuously.

For literature and counting conventions, see [source comparison](verification/sources.md).
Section 9.3 compares the two-cycle examples with reference [5]. After reversing
time and changing coordinates, these examples satisfy [equation (8.1)](https://hexagonmath.org/pdf/2612.01431v1#page=189)
and [equation (9.1)](https://hexagonmath.org/pdf/2612.01431v1#page=207)
of that preprint and hence fall within the multiplicity bound in
[Proposition 9.9](https://hexagonmath.org/pdf/2612.01431v1#page=225).
This comparison is limited to the specified examples. Our paper independently
proves the count for the entire graphic in a full coefficient neighborhood, the
restriction along fixed analytic paths, and the logarithmic asymptotic rate for
the angular coexistence window. The end of Section 8 separately compares the
scope of [Proposition 6.9](https://hexagonmath.org/pdf/2612.01431v1#page=131)
and [Proposition 7.19](https://hexagonmath.org/pdf/2612.01431v1#page=188)
in a single real direction.

## Reproduction from the extracted dh5 directory

Requirements: Python 3.10 or newer, SymPy, pdfLaTeX, and common TeX packages
including amsart, amsfonts, mathtools, Latin Modern, microtype, PGF/TikZ and
hyperref. The reference environment used Python 3.14.4, SymPy 1.14.0, and
pdfTeX 1.40.28 (TeX Live 2025/Debian).

```bash
sha256sum --quiet -c SOURCE.sha256
python3 -B reproduce.py rebuilt
python3 -B check_charts.py
```

The output directory must be empty or nonexistent. The script recomputes the
identities in a temporary directory and compares the supplied list, then copies
16 TeX inputs into each of two empty directories. It compiles each three times
with shell escape disabled, checks inputs, stable cross-references, final-pass
warnings and overflows, and requires byte-identical PDFs. It writes
`rebuilt/dh5.pdf` and `rebuilt/identities.json` and prints SHA-256 hashes.
The build time is fixed. Different TeX or font versions may produce different PDF bytes.

To compile only the paper, run `pdflatex -no-shell-escape -halt-on-error dh5.tex`
three times from `manuscript/`. To check the identities independently, run
`python3 -B verification/check_identities.py` from the package root.

## Scope of verification

`verification/check_identities.py` constructs symbolic expressions directly,
differentiates, combines denominators and checks that the numerator of each
difference vanishes. Floating-point constants are rejected. The list contains
128 scalar identities, including directional cubics, line invariance, the
variation in (5.3), elimination in (6.6) and (6.8), substitutions in (7.5)–(7.6),
derivatives in (8.10), exponents in (9.3), and full rank of the seven-parameter
expansion. Only the names of verified identities are recorded; the script does
not use the list to generate them.

In `exterior_cubic`, scaling ratio `h` denotes `h_*` in Section 6. For the
comment on (8.10) in `comparison_derivatives`, `X,Y` denote the two phases
`s_+,s_-` in Sections 7–8. In Section 2, `X,Y` still denote planar coordinates.

`check_charts.py` independently recomputes 27 identities used for comparison
with reference [5], including the affine transformation and time-reversed
equation in Section 9.3, two polynomials on the zero-divergence line, and the
weighted divergence at the end of Section 8. For limiting coefficients, it
cancels common factors, checks the denominator at the specialization point, and
then substitutes. Results are printed individually and not added to the 128-item list.

These checks do not decide signs of general denominators, uniformity of
asymptotic estimates, orbit existence, or cycle counts. Those arguments appear
in the paper. No orbit sampling, external bounds, or other research directories
are needed.
