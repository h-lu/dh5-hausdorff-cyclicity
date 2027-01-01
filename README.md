# The Hausdorff cyclicity of DH₅ is two

[![Lean verification](https://github.com/h-lu/dh5-hausdorff-cyclicity/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/dh5-hausdorff-cyclicity/actions/runs/52027036744)

**Formalization scope:** Theorems A and B and ten supporting targets, including full compactified graphic cyclicity and attainment: 12/12 official pass. [official run](https://github.com/h-lu/dh5-hausdorff-cyclicity/actions/runs/52027036744).

**Haibo Lu** · Shanghai Institute of Technology · 20 December 2026

[Read the paper (PDF)](dh5.pdf) · [Download the LaTeX and reproduction package](dh5-source.zip)

## What problem does the paper solve?

For the planar quadratic system `dx/dt = xy`, `dy/dt = y(y − 1)`, the line of equilibria `y = 0` and the upper semicircle at infinity form the closed degenerate graphic DH₅ in the compactified plane. The paper determines how many limit cycles of nearby quadratic systems can approach **the entire graphic**, with all coefficients of the quadratic field free to vary.

## Main results

- **The exact Hausdorff cyclicity is two, counting multiplicity.** No more than two limit cycles can approach the whole graphic in a sufficiently small neighborhood, and pairs occur arbitrarily close to the original field. In a pair the inner cycle attracts and the outer one repels; at their fold they form a double cycle.
- **Every fixed real-analytic one-parameter perturbation eventually has at most one such cycle.** One cycle is attainable on a fixed analytic path. The full two-cycle bound is attained when the coefficients can vary together without restriction to such a path.
- **The two-cycle rotation window is exponentially narrow.** Under uniform rotation of the field, the pair is born at a fold. At the other end of the coexistence window, the outer cycle tends to a singular invariant closed curve. Let W be the angular width and ε the absolute ratio of imaginary to real parts of the enclosed focus eigenvalues. The sharp limiting upper rate is `limsup ε log W = −π` as the fields approach the limiting system.

Start with Section 1 for the main theorems and Section 9 for the sharpness constructions.

## Reproduce

The [reproduction directory](reproduction/) includes the LaTeX source, TikZ figures, and exact symbolic checks. With Python 3.10+, SymPy, and pdfLaTeX with the packages listed in the [build notes](reproduction/README.md), run:

```sh
cd reproduction
sha256sum --quiet -c SOURCE.sha256
python3 -B reproduce.py rebuilt
python3 -B check_charts.py
```

The build writes `rebuilt/dh5.pdf` and recomputes 128 symbolic identities. The separate chart check verifies 27 identities.


## Lean formalization



**12/12 main targets proved.** The sharp cyclicity two for the full compactified DH₅ graphic and the supporting estimates. The exact proof declarations have been checked locally using Lean checker, Con-Ron and NanoDa, with only the three standard Lean axioms.

- [Lean source and reproduction guide](formalization/README.md)
- [Exact proof-source manifest](formalization/PROOF-SOURCES.sha256)
- [Formalization metadata](formalization/formalization.yaml)
- [Continuous integration](https://github.com/h-lu/dh5-hausdorff-cyclicity/actions/workflows/lean.yml)

Original Lean source is released under Apache-2.0; the original paper and other assets retain their existing terms.
