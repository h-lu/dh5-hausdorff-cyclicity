# Lean formalization

**12/12 main targets proved.** The Lean formalization proves 12 frozen targets: the sharp Hausdorff cyclicity two, fixed analytic-germ bound, trajectory localization and return-map estimates, interior attraction, and the constructive coexistence and unfolding results.

The archived proof source was independently checked locally with Lean checker, Con-Ron and NanoDa. The target declarations depend on the three standard axioms `propext`, `Quot.sound` and `Classical.choice`. The statement and solution files use matching declaration names and types. The public CI runs the pinned, sandboxed Palomar mechanical verification workflow on the configurations listed below.

## Target declarations

- `DH5.theoremA` — `Solution`
- `DH5.theoremB` — `Solution`
- `DH5.periodic_disk` — `Solution`
- `DH5.localization` — `Solution`
- `DH5.focus_normalization` — `Solution`
- `DH5.projective_roots` — `Solution`
- `DH5.line_tests` — `Solution`
- `DH5.interval_bound` — `Solution`
- `DH5.spectral_bound` — `Solution`
- `DH5.interior_attraction` — `Solution`
- `DH5.attainment` — `Solution`
- `DH5.seven_parameters` — `Solution`

## Reproduce

Install Elan and use the pinned versions in `lean-toolchain` and `lake-manifest.json`.

```sh
cd formalization
sha256sum -c PROOF-SOURCES.sha256
lake exe cache get
lake --no-cache comparator --config comparator.json
```

The [source checksums](PROOF-SOURCES.sha256) identify the exact mathematical sources and Comparator configurations. The [metadata](formalization.yaml) records the paper and formalization scope. The original Lean project is licensed under [Apache-2.0](LICENSE); third-party code retains its original notices.
