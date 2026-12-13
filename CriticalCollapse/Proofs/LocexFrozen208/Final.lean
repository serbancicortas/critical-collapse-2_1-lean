module

public import CriticalCollapse.Proofs.LocexFrozen208.Prop
public import CriticalCollapse.Proofs.Smr207.Main

/-!
# Local existence at the centre: unconditional results

The GG-SMR premise `hSmr` of the conditional theorems is discharged by
`CriticalCollapse.Smr207.ggSmr`, with the same hypotheses in the same order.
The anchor file `CriticalCollapse.Section2.LocalExistenceAtCenter` is not imported.
-/

@[expose] public section

namespace CriticalCollapse.LocexFrozen208

open Set Filter Topology Loc4 CentreExt SmallSet2.Unique CriticalCollapse.GtCt14
open scoped ContDiff

/-- The GG-SMR finite-order conclusion, in the premise form used by the conditional theorems,
supplied by `Smr207.ggSmr`. -/
theorem ggSmr_premise : ∀ (m : ℕ) (Λ t₀ δ κ₂ Mbar : ℝ) (F : ℝ → ℝ)
      (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)),
      2 ≤ m → Λ < 0 → 0 < δ → max 1 (fC2Norm t₀ δ F) ≤ κ₂ →
      4 * (1 + |Λ| + κ₂ ^ 2) ≤ Mbar →
      δ ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ)))) →
      ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)) → X ∈ classUJ Λ F t₀ δ →
      ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ) :=
  fun _ _ _ _ _ _ _ _ hm hΛ hδ hκ hM hδ2 hF hX => Smr207.ggSmr hm hΛ hδ hκ hM hδ2 hF hX

/-- Graph node LOCEX-SM ( L.168-178, proof §2.5 L.357-366): for `Λ < 0`,
`κ₂ ≥ max(1, ‖F‖_{C²})`, `M̄ ≥ 4(1+|Λ|+κ₂²)`, `δ ≤ min(1, δ₁₄(M̄), (2M̄)^{-1/2})` and the
centre-data solution `Σ(F) ∈ 𝒰_J` (LOCEX-EX), at the one fixed threshold: for every `m ≥ 2`,
`F ∈ C^{m+1}` gives `Σ(F) ∈ C^{m+1} × C^m × C^m` on the whole `Δ_J`; for `F` smooth, `Σ(F)` is
`C^∞` in `(ρ,t)`, hence `(Ω², r, φ) = (e^ω, r, φ)` is `C^∞` in `(u,v)`. -/
theorem locexSm {Λ t₀ δ κ₂ Mbar : ℝ} {F : ℝ → ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hκ : max 1 (fC2Norm t₀ δ F) ≤ κ₂) (hM : 4 * (1 + |Λ| + κ₂ ^ 2) ≤ Mbar)
    (hδM : δ ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ)))))
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) :
    (∀ m : ℕ, 2 ≤ m → ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)) →
      ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ)) ∧
    (ContDiffOn ℝ ∞ F (Icc t₀ (t₀ + δ)) →
      ContDiffOn ℝ ∞ X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ ∞ X.2.1 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ ∞ X.2.2 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ ∞ (fun p => Real.exp (toNullField X.2.1 p)) (centerTriangle t₀ (t₀ + δ)) ∧
        ContDiffOn ℝ ∞ (toNullField X.1) (centerTriangle t₀ (t₀ + δ)) ∧
        ContDiffOn ℝ ∞ (toNullField X.2.2) (centerTriangle t₀ (t₀ + δ))) :=
  locexSm_of_ggSmr ggSmr_premise hΛ hδ hκ hM hδM hX

/-- Graph node P:local-existence-at-center-proposition#smoothness-by-induction (arXiv v1 L.908;
proof L.357-366): the solution from the iteration (`Σ(F) ∈ 𝒰_J`, LOCEX-EX,
at the reviewed threshold) with smooth datum is smooth in `D_{u_in,v_0}`:
`(Ω², r, φ) = (e^ω, r, φ)` is `C^∞` on the closed centre triangle. -/
theorem localExistenceAtCenter_smoothnessByInduction {Λ t₀ δ κ₂ Mbar : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ)
    (hκ : max 1 (fC2Norm t₀ δ F) ≤ κ₂) (hM : 4 * (1 + |Λ| + κ₂ ^ 2) ≤ Mbar)
    (hδM : δ ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ)))))
    (hF : ContDiffOn ℝ ∞ F (Icc t₀ (t₀ + δ)))
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) :
    ContDiffOn ℝ ∞ (fun p => Real.exp (toNullField X.2.1 p)) (centerTriangle t₀ (t₀ + δ)) ∧
      ContDiffOn ℝ ∞ (toNullField X.1) (centerTriangle t₀ (t₀ + δ)) ∧
      ContDiffOn ℝ ∞ (toNullField X.2.2) (centerTriangle t₀ (t₀ + δ)) :=
  localExistenceAtCenter_smoothnessByInduction_of_ggSmr ggSmr_premise hΛ hδ hκ hM hδM hF hX

/-- Graph node LOCEX-PROP ( L.217-227, proof §2.8 L.439-462). Fix `Λ < 0`
and `φΓ` smooth on an open set `U ∋ u_in`; choose `ε₀ ∈ (0,1]` with `[u_in, u_in+ε₀] ⊆ U`; set
`κ₂ = max(1, ‖φΓ‖_{C²([u_in,u_in+ε₀])})`, `M̄ = 4(1+|Λ|+κ₂²)`,
`δ_* = min(ε₀, δ₁₄(M̄), (2M̄)^{-1/2})`. Then `δ_* > 0` and for every `v₀ ∈ (u_in, u_in+δ_*]`
there is a smooth (every `C^k`, `k ≥ 2`) solution of (wave φ)-(Ray v) on `D_{u_in,v₀}`, centre
normalized with centre datum `φΓ` (Definition 2.4), unique among the paper-class `C²`
solutions with the same datum, with `r ≥ (v-u)/2` and `m = 0` on `Γ`. -/
theorem locexProp {Λ uIn ε₀ κ₂ Mbar δstar : ℝ} {φΓ : ℝ → ℝ} {U : Set ℝ}
    (hΛ : Λ < 0) (hU : IsOpen U) (huU : uIn ∈ U) (hφ : ContDiffOn ℝ ∞ φΓ U)
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) (hεU : Icc uIn (uIn + ε₀) ⊆ U)
    (hκ : κ₂ = max 1 (fC2Norm uIn ε₀ φΓ)) (hM : Mbar = 4 * (1 + |Λ| + κ₂ ^ 2))
    (hδ : δstar = min ε₀ (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ))))) :
    0 < δstar ∧
    ∀ v₀ : ℝ, uIn < v₀ → v₀ ≤ uIn + δstar →
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centerTriangle uIn v₀) Ω2 r φ) ∧
        HasCenterData (centerTriangle uIn v₀) φΓ Ω2 r φ ∧
        (∀ Y : LocexU203.PaperCentreSolution Λ uIn v₀ φΓ,
          EqOn Y.lapse Ω2 (centerTriangle uIn v₀) ∧
          EqOn Y.radius r (centerTriangle uIn v₀) ∧
          EqOn Y.scalar φ (centerTriangle uIn v₀)) ∧
        (∀ p ∈ centerTriangle uIn v₀, (p.2 - p.1) / 2 ≤ r p) ∧
        (∀ t ∈ Icc uIn v₀, hawkingMass Λ (centerTriangle uIn v₀) Ω2 r (t, t) = 0) :=
  locexProp_of_ggSmr ggSmr_premise hΛ hU huU hφ hε₀ hε₁ hεU hκ hM hδ

/-- Graph node P:local-existence-at-center-proposition (paper Proposition 2.1, L.826-829; proof
sketch L.830-857 assembled by LOCEX-PROP): the frozen statement of
`CriticalCollapse.localExistenceAtCenter`
(`formalization/CriticalCollapse/Section2/LocalExistenceAtCenter.lean`), copied verbatim. Let
`φΓ` be smooth in a neighbourhood of `u_in`. For `v₀ - u_in > 0` sufficiently small there is a
unique smooth solution of the double-null system with initial data at the centre given by `φΓ`,
defined in `D_{u_in, v₀} = {u_in ≤ u ≤ v ≤ v₀}`. -/
theorem localExistenceAtCenter_proof (Λ : ℝ) (hΛ : Λ < 0) (uIn : ℝ) (φΓ : ℝ → ℝ)
    (hφΓ : ∃ U ∈ 𝓝 uIn, ContDiffOn ℝ ∞ φΓ U) :
    ∃ δ > 0, ∀ v₀ ∈ Set.Ioo uIn (uIn + δ),
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centerTriangle uIn v₀) Ω2 r φ) ∧
        HasCenterData (centerTriangle uIn v₀) φΓ Ω2 r φ ∧
        ∀ Ω2' r' φ' : ℝ × ℝ → ℝ,
          (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centerTriangle uIn v₀) Ω2' r' φ') →
          HasCenterData (centerTriangle uIn v₀) φΓ Ω2' r' φ' →
            Set.EqOn Ω2' Ω2 (centerTriangle uIn v₀) ∧ Set.EqOn r' r (centerTriangle uIn v₀) ∧
              Set.EqOn φ' φ (centerTriangle uIn v₀) :=
  localExistenceAtCenter_of_ggSmr ggSmr_premise Λ hΛ uIn φΓ hφΓ

-- Frozen statement check (one direction; the anchor file is not imported): the type of
-- `localExistenceAtCenter_proof` is the frozen statement, re-typed verbatim with the frozen
-- carriers fully qualified (`_root_.CriticalCollapse.{IsDoubleNullSolution, centerTriangle,
-- HasCenterData}`).
example : type_of% @localExistenceAtCenter_proof = (∀ (Λ : ℝ) (_hΛ : Λ < 0) (uIn : ℝ)
    (φΓ : ℝ → ℝ) (_hφΓ : ∃ U ∈ 𝓝 uIn, ContDiffOn ℝ ∞ φΓ U),
    ∃ δ > 0, ∀ v₀ ∈ Set.Ioo uIn (uIn + δ),
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
        (∀ k : ℕ, 2 ≤ k → _root_.CriticalCollapse.IsDoubleNullSolution k Λ (_root_.CriticalCollapse.centerTriangle uIn v₀) Ω2 r φ) ∧
        _root_.CriticalCollapse.HasCenterData (_root_.CriticalCollapse.centerTriangle uIn v₀) φΓ Ω2 r φ ∧
        ∀ Ω2' r' φ' : ℝ × ℝ → ℝ,
          (∀ k : ℕ, 2 ≤ k → _root_.CriticalCollapse.IsDoubleNullSolution k Λ (_root_.CriticalCollapse.centerTriangle uIn v₀) Ω2' r' φ') →
          _root_.CriticalCollapse.HasCenterData (_root_.CriticalCollapse.centerTriangle uIn v₀) φΓ Ω2' r' φ' →
            Set.EqOn Ω2' Ω2 (_root_.CriticalCollapse.centerTriangle uIn v₀) ∧ Set.EqOn r' r (_root_.CriticalCollapse.centerTriangle uIn v₀) ∧
              Set.EqOn φ' φ (_root_.CriticalCollapse.centerTriangle uIn v₀)) := rfl

end CriticalCollapse.LocexFrozen208
