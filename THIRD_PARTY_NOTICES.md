# Dependency and code attribution

The Lean development imports the packages below at the revisions in [lake-manifest.json](lake-manifest.json). The Mathlib-only statement interface gives separate definitions of the compact Cayley–Dickson octonion operations and upper-entry coordinates from the Albert model of the Albert sequential measurements dependency.

- **Mathlib** at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` supplies the foundational formal mathematics. [Source and upstream licence](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
- **TauCeti** at `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` supplies Lie subgroup and exponential machinery, complete reducibility, highest weights, spin representations and other library results. [Source and upstream licence](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0)
- **Albert sequential measurements** at `10e5ca8ce341a1cb3a812569d3081005a40007c8` supplies the compact Albert algebra and octonions, the strong Albert homomorphism obstruction, the rank-one elements $`xx^*`$ that represent atoms, the three- and four-atom results, and the coordinates by the three off-diagonal Peirce spaces (the Peirce chart and its coefficient algebra) used in the classification of simple algebras. Its compact Albert code is adapted from Compact Albert Recognition, and its composition-algebra code is adapted from Bryan Ehrlich's Apache-2.0 [composition-algebras](https://github.com/ehrlich-b/composition-algebras) package. The pinned dependency retains the original attribution and applicable notices, including its Physlib adaptations. [Source and upstream licence](https://github.com/macgregor-sudo/albert-sequential-measurements/tree/10e5ca8ce341a1cb3a812569d3081005a40007c8) · [Dependency notices](https://github.com/macgregor-sudo/albert-sequential-measurements/blob/10e5ca8ce341a1cb3a812569d3081005a40007c8/THIRD_PARTY_NOTICES) · [Composition algebras, PALOMAR-2026-08-29-000018](https://palomar-registry.org/entry?id=PALOMAR-2026-08-29-000018&version=1)

## PaperLib (Formal Papers)

Google DeepMind’s [PaperLib](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886) supplies semialgebraic choice and generic real analyticity in step 2 of the proof of Theorem 6.9. The two declarations used are `RealAlgebraic.exists_section_isSemialgebraicOn` and `RealAlgebraic.exists_open_nonempty_forall_analyticOnNhd` in [SemialgebraicRegularity.lean](src/FiniteMemory/Twelve/Vendor/SemialgebraicRegularity.lean). The other six files supply their PaperLib imports.

[Upstream metadata](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/formalization.yaml) credits Google DeepMind and states copyright 2026 Google LLC. The [upstream README](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/README.md) describes the code as AI-generated. The files are distributed under the [upstream Apache-2.0 license](LICENSES/PaperLib-Apache-2.0.txt). At that revision there is no upstream NOTICE file or file-level license header for these modules. PaperLib’s [literature annotations](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886/annotations/PaperLib) give the mathematical sources, including Bochnak, Coste and Roy’s *Real Algebraic Geometry*.

| Upstream file at `91adefe6461210c45db016e24d90cbff62062886` | Local file in `src/FiniteMemory/Twelve/Vendor/` |
| --- | --- |
| `PaperLib/ModelTheory/Geometric/OMinimal/IntervalAlgebra.lean` | `OMinimalIntervalAlgebra.lean` |
| `PaperLib/ModelTheory/Geometric/OMinimal/Basic.lean` | `OMinimalGeometricBasic.lean` |
| `PaperLib/ModelTheory/Geometric/OMinimal/DenseLinearOrder.lean` | `OMinimalDenseLinearOrder.lean` |
| `PaperLib/ModelTheory/OMinimality/Basic.lean` | `OMinimalityBasic.lean` |
| `PaperLib/ModelTheory/OMinimality/RealClosedField.lean` | `OMinimalityRealClosedField.lean` |
| `PaperLib/Geometry/RealAlgebraic/OneDim.lean` | `SemialgebraicOneDim.lean` |
| `PaperLib/Geometry/RealAlgebraic/SemialgebraicRegularity.lean` | `SemialgebraicRegularity.lean` |

Each file includes an attribution header and uses the local module names for imports of these seven files. The declarations and namespaces are the upstream ones, including extensions of `RealAlgebraic`, `FirstOrder.Language`, `TauCeti` and `Set`.

Thanks to the PaperLib authors. “If I have seen further it is by standing on the sholders of Giants.” Isaac Newton, letter to Robert Hooke, 1676.
