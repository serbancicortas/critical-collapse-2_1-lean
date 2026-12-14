# Critical collapse in (2+1) dimensions

This repository contains a Lean 4 formalization of Serban Cicortas and Igor Rodnianski’s *On critical collapse in the (2+1)-dimensional Einstein-scalar field system*, arXiv:2612.15843. It verifies Theorem 1.1, the main propositions of Sections 2–6, and the two finite-cone results used from the companion paper arXiv:2605.19143. The 20 Lean theorems are proved unconditionally using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The formalization found no errors in the paper. The differences between the Lean statements and the printed text are of the kind any formalization introduces: Lean fixes a concrete formulation where a paper can leave choices implicit, and it supplies the steps the paper leaves to the reader. They are documented in [Errata and deviations](docs/ERRATA-AND-DEVIATIONS.md).

## Main results

The table gives the corresponding Lean theorems in the `CriticalCollapse` namespace and the entries that explain their formulations. The positive branch uses the companion paper’s trapping argument on a finite cone. The companion mass gap is Theorem 1.2 of arXiv:2605.19143v2 and is restated as Theorem 1.3 in the critical collapse paper. [Companion paper](https://arxiv.org/abs/2605.19143v2)

| Paper result | Lean theorem | Lean file | What it says | Record entry |
| --- | --- | --- | --- | --- |
| Theorem 1.1 | `mainTheorem_doubleNull_centre` | [MainTheoremDoubleNullCentre.lean](CriticalCollapse/Main/MainTheoremDoubleNullCentre.lean) | A family of characteristic data places a locally naked singularity at the threshold between non-collapse and trapped-circle formation with a spacelike-only singularity. | 1 |
| Theorem 1.1(3), $\lambda\gt0$ branch | `bpRoot` | [BpRoot.lean](CriticalCollapse/Section6/BpRoot.lean) | An exterior perturbation produces trapped circles accumulating at the first singular point and a singular boundary with empty central null part. | 2, WCC 2 |
| Proposition 2.1 | `localExistenceAtCenter` | [LocalExistenceAtCenter.lean](CriticalCollapse/Section2/LocalExistenceAtCenter.lean) | Smooth centre data give a unique smooth solution on a sufficiently small centre triangle. | 3 |
| Proposition 3.1 | `regionIExistence` | [RegionIExistence.lean](CriticalCollapse/Section3/RegionIExistence.lean) | Constructs the near-centre solution with scalar blow-up at the centre endpoint and bounds on its difference from the Garfinkle solution. | 4 |
| Proposition 3.2 (solution) | `garfinkleSolves` | [GarfinkleSolves.lean](CriticalCollapse/Section3/GarfinkleSolves.lean) | The Garfinkle formulas solve the double-null equations at $\Lambda=0$ for the given centre data. | 5 |
| Proposition 3.2 (uniqueness) | `garfinkleUnique` | [GarfinkleUnique.lean](CriticalCollapse/Section3/GarfinkleUnique.lean) | The centre data determine the Garfinkle solution uniquely in the centre-normalized classical $C^2$ class. | 5 |
| Proposition 3.2 (bounds) | `garfinkleBounds` | [GarfinkleBounds.lean](CriticalCollapse/Section3/GarfinkleBounds.lean) | Bounds derivatives of the Garfinkle scalar and log-lapse. | 5 |
| Lemma 4.1 | `phiAEstimates` | [PhiAEstimates.lean](CriticalCollapse/Section4/PhiAEstimates.lean) | Gives leading-order estimates for $\phi_a$ and its derivatives and bounds its wave-equation error. | 6 |
| §4.1.4, characterization of $\phi_a$ | `phiACharacterization` | [PhiACharacterization.lean](CriticalCollapse/Section4/PhiACharacterization.lean) | The integral defining $\phi_a$ uniquely solves the transport problem with the prescribed matching data. | 6 |
| Proposition 4.1 | `regionIIExistence` | [RegionIIExistence.lean](CriticalCollapse/Section4/RegionIIExistence.lean) | Continues the solution from Region I to the past cone of the singularity and gives estimates and traces there. | 7 |
| Proposition 4.2 | `regionIIEnergyEstimate` | [RegionIIEnergyEstimate.lean](CriticalCollapse/Section4/RegionIIEnergyEstimate.lean) | Gives two energy bounds for the difference between the scalar field and $\phi_a$. | 8 |
| Proposition 5.1 | `mainPropositionExteriorRegion` | [MainPropositionExteriorRegion.lean](CriticalCollapse/Section5/MainPropositionExteriorRegion.lean) | Extends the solution across the past cone into an exterior region with matching traces and no trapped circles. | 9 |
| Proposition 5.2 | `mainPropositionAuxiliaryExteriorRegion` | [MainPropositionAuxiliaryExteriorRegion.lean](CriticalCollapse/Section5/MainPropositionAuxiliaryExteriorRegion.lean) | Constructs auxiliary exterior solutions with estimates uniform in the truncation. | 10 |
| Proposition 6.2 | `mainNoncollapsingProposition` | [MainNoncollapsingProposition.lean](CriticalCollapse/Section6/MainNoncollapsingProposition.lean) | Gives non-collapsing developments whose data converge in $C^2$ to the critical data at a linear rate. | 11, 12 |
| Proposition 6.3 | `regionIEpsilonProposition` | [RegionIEpsilonProposition.lean](CriticalCollapse/Section6/RegionIEpsilonProposition.lean) | Constructs the perturbed near-centre solution and compares its data with the critical data at equal area radius. | 13, 25 |
| Proposition 6.4 | `regionIIEpsilonPart1Proposition` | [RegionIIEpsilonPart1Proposition.lean](CriticalCollapse/Section6/RegionIIEpsilonPart1Proposition.lean) | Continues and compares the perturbed solution on the first strip near the past cone. | 14, 26 |
| Proposition 6.5 | `regionIIEpsilonPart2Proposition` | [RegionIIEpsilonPart2Proposition.lean](CriticalCollapse/Section6/RegionIIEpsilonPart2Proposition.lean) | Matches the perturbed solution at the seam and controls it through the past cone on the second strip. | 15 |
| Proposition 6.6 | `exteriorRegionEpsilonProposition` | [ExteriorRegionEpsilonProposition.lean](CriticalCollapse/Section6/ExteriorRegionEpsilonProposition.lean) | Extends the perturbed solution to the exterior and compares it with the critical solution on a common strip. | 16 |
| Companion Theorem 1.2 (finite-cone mass gap) | `massGap_finiteCone` | [MassGapFiniteCone.lean](CriticalCollapse/WCC2/MassGapFiniteCone.lean) | Hawking mass below one at a cut guarantees a regular development throughout the triangle up to that cut. | WCC 1 |
| Classical continuation in the proof of Proposition 6.1 | `classicalContinuation` | [ClassicalContinuation.lean](CriticalCollapse/WCC2/ClassicalContinuation.lean) | A full-triangle classical $C^2$ development is classical $C^3$ when the third derivative of the data is Hölder continuous with exponent $\alpha\gt1/2$. | 17 |

The Lean statement of Theorem 1.1 follows.

```lean
theorem mainTheorem_doubleNull_centre (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n) :
    ∃ r₀ > 0, ∀ rIn ∈ Set.Ioo 0 r₀, ∃ ε > 0, ∃ φ : ℝ → ℝ → ℝ,
      DataFamilyRegularity ε rIn φ ∧
      (∀ lam ∈ Set.Ioo (-ε) ε, ∃ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ) ∧
      (∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ 0) D Ω2 r ψ → IsLocallyNaked rIn D r) ∧
      (∀ lam ∈ Set.Ioo (-ε) 0, ∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ → ¬ FormsSingularity rIn D) ∧
      (∀ lam ∈ Set.Ioo 0 ε, ∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ →
            HasTrappedCircle D r ∧ HasSpacelikeOnlySingularity rIn D r) ∧
      (∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ 0) D Ω2 r ψ →
            ∃ b ∈ centerEndpoint D, ∀ s : ℝ, (s, s) ∈ D →
              ψ (s, s) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
                Real.log (∫ σ in s..b.1, Real.sqrt (Ω2 (σ, σ)))) :=
```

## Frozen statements

The 20 theorems and 60 definitions in [frozen-anchors.json](frozen-anchors.json) are fixed. To check that the shipped files still match these statements, run the following from the repository root.

```sh
python3 scripts/check_frozen_statements.py --root . --manifest frozen-anchors.json
```

A successful check prints `FROZEN-ANCHOR GUARD OK`.

## Building

The repository pins Lean to `leanprover/lean4:v4.35.0-rc3` and Mathlib to `c55e6e786f49471c72fbddbec5415808896aec1e`. Lake records the dependency revisions in [lake-manifest.json](lake-manifest.json).

With Elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
```

The default `CriticalCollapse` target builds every frozen statement and its full proof dependencies. The library has about 8,700 Lean files. A full build takes a few hours on a many-core machine and much longer on a laptop.

A fresh clone of this repository was built from scratch on 13 December 2026, with Mathlib compiled from source: `lake build` completed successfully in 174 minutes on a 64-core machine, and `scripts/check_axioms.sh` and `scripts/check_frozen_statements.py` both passed.

A second fresh clone, at commit `181d5a2`, was verified on 14 December 2026 on NYU's Torch cluster, with Mathlib downloaded by `lake exe cache get`. `lake build`, `scripts/check_axioms.sh` and `scripts/check_frozen_statements.py` all passed. Lean's kernel then re-checked all 7,971 compiled `CriticalCollapse` modules with `leanchecker`, one module per process, and every module passed.

## Checking the axioms

After building, run the axiom audit from the repository root.

```sh
scripts/check_axioms.sh
```

The script prints the axioms of the 20 theorems in the table. Each theorem should report `[propext, Classical.choice, Quot.sound]`.

## Repository layout

- `CriticalCollapse/Data`, `CriticalCollapse/Model`, `CriticalCollapse/Section2` through `CriticalCollapse/Section6`, `CriticalCollapse/Main`, and `CriticalCollapse/WCC2` hold the frozen statements.
- `CriticalCollapse/Internal` holds the declarations that provide the frozen statements with their proofs.
- `CriticalCollapse/Proofs` holds the proof development. About 700 of its files prove intermediate statements that the main theorems do not use; the default target does not build them.

The directory names under `Internal` and `Proofs` are working labels. The frozen statements form the library interface. Comments marked `arXiv v1 L.n` refer to line numbers in the LaTeX source of arXiv:2612.15843v1.

## Errata and deviations

The record has 0 errata, with 26 deviations for the critical collapse paper and 2 for the companion paper. [Errata and deviations](docs/ERRATA-AND-DEVIATIONS.md)

The deviations are the ordinary differences between a formal proof and a research paper. The Lean statements fix a concrete formulation: a double-null gauge, explicit constants and hypotheses, and specific choices where the paper asserts existence. The formalization supplies the steps the paper leaves to the reader, and it states explicitly the estimates the paper gives by reference. Each entry explains how and why the Lean statement is formulated as it is. None has any effect on the results of the paper.

- Theorem 1.1 uses a fixed double-null gauge to state all three branches on a common domain and records the exact critical centre profile in proper time (entry 1).
- The positive branch uses an explicit exterior perturbation linear in $\lambda$, with a fixed profile at the regularity of Theorem 1.1 (entry 2).
- The formalization supplies, section by section, the steps the paper leaves to the reader, such as constraint propagation, the bootstrap closures and the one-sided limits at the past cone (entries 18–24).

## License and citation

The code is licensed under Apache-2.0. Copyright 2026 Serban Cicortas and Igor Rodnianski. The paper is distributed separately on arXiv. The script `scripts/check_frozen_statements.py` is adapted from [LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills) by Scott Armstrong, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Please cite both the paper and the Lean repository when using this formalization. [Citation metadata](CITATION.cff)

- Serban Cicortas and Igor Rodnianski. *On critical collapse in the (2+1)-dimensional Einstein-scalar field system*. 2026. [arXiv:2612.15843v1](https://arxiv.org/abs/2612.15843v1)
- Serban Cicortas and Igor Rodnianski. *Critical collapse in (2+1) dimensions*. Lean 4 formalization. [GitHub repository](https://github.com/serbancicortas/critical-collapse-2_1-lean)

Formalized by Serban Cicortas. Prepared with the help of Claude, ChatGPT and Gemini.
