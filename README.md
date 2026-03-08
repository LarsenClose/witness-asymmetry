# witness-asymmetry

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.18915083.svg)](https://doi.org/10.5281/zenodo.18915083)
[![Lean Build CI](https://github.com/LarsenClose/witness-asymmetry/actions/workflows/ci.yml/badge.svg)](https://github.com/LarsenClose/witness-asymmetry/actions/workflows/ci.yml)

Machine-verified formalization of the witness-extraction asymmetry
across logic, complexity, and algebra.

## Papers

1. **The Axiom Profile of Computation** — Three-layer partition
   (empty / Markov / EM) of computability theory.
2. **Reflexive Compression Boundaries in Graded Categories** —
   Three-gap decomposition, anti-compression theorem, PolyMarkov ↔ P=NP.
3. **Chain Obstructions and Deflation in the Invariant Subspace Problem** —
   New sufficient condition, chain classification, operator bridge.

## Building

```
lake build
```

Requires Lean 4 and Mathlib. See `lean-toolchain` for exact version.

## Statistics

- 93 Lean 4 files
- 0 sorry
- 0 Classical.choice in standalone axiom-profile files
- Full build verified: 3469 jobs, 0 errors, 0 warnings

## Documentation

- [`THEOREM_MAP.md`](THEOREM_MAP.md) — every theorem with axiom profile and scope
- [`AXIOM_VERIFICATION.md`](AXIOM_VERIFICATION.md) — 3179 declarations verified via `Lean.collectAxioms`

## Author

Larsen James Close (QuantumEdge LLC)

## License

Apache 2.0

## Citation

```bibtex
@software{close2026witness,
  author    = {Larsen-Close},
  title     = {Witness Extraction Asymmetry Across Logic, Complexity, and Fixed-Point Mathematics},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.18915083},
  url       = {https://doi.org/10.5281/zenodo.18915083}
}
```
