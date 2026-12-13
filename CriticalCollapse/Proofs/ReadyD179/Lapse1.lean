module

public import CriticalCollapse.Proofs.ReadyD179.ZTools
public import CriticalCollapse.Proofs.ReadyD179.Invariance
public import CriticalCollapse.Proofs.Loc4Ball156.Main

/-!
# C3X-H2, lapse source `H_ω`: first-derivative formula

Source: (`‖∂_tH_ω‖_𝒵 ≤ 6𝔩₂²(𝔩₂+3Z₂)`), L.308 (`|H_ω|₁`).
`H_ω = φ_t² − φ_ρ² + 2|Λ|e^ω` (`lapseSource`).
-/

@[expose] public section
namespace CriticalCollapse.ReadyD179
open Set ZClass DsS3 Abel Loc4 Loc4b GtCt14 SmallSet2.Unique

theorem deltaJ_eq_sideTriangle (t₀ δ : ℝ) : deltaJ t₀ δ = sideTriangle t₀ δ := rfl

/-- `∂_e H_ω = 2φ_t ∂_eφ_t − 2φ_ρ ∂_eφ_ρ + 2|Λ|e^ω ∂_eω` for both `e = ρ, t` (within `Δ_J`),
for `φ, ω ∈ C²(Δ_J)`. -/
theorem lapse_partials {Λ t₀ δ : ℝ} (hδ : 0 < δ) {X : Triple}
    (hω : ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ)) (hφ : ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ)) :
    ∀ p ∈ deltaJ t₀ δ,
      partialU (deltaJ t₀ δ) (lapseSource Λ t₀ δ X) p =
        2 * partialV (deltaJ t₀ δ) X.2.2 p * partialU (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) X.2.2) p
        - 2 * partialU (deltaJ t₀ δ) X.2.2 p *
            partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.2.2) p
        + 2 * |Λ| * Real.exp (X.2.1 p) * partialU (deltaJ t₀ δ) X.2.1 p ∧
      partialV (deltaJ t₀ δ) (lapseSource Λ t₀ δ X) p =
        2 * partialV (deltaJ t₀ δ) X.2.2 p * partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) X.2.2) p
        - 2 * partialU (deltaJ t₀ δ) X.2.2 p *
            partialV (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.2.2) p
        + 2 * |Λ| * Real.exp (X.2.1 p) * partialV (deltaJ t₀ δ) X.2.1 p := by
  intro p hp
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hpu := hu p hp
  have ha : DifferentiableWithinAt ℝ (partialV D X.2.2) D p :=
    DoubleNull.differentiableWithinAt_partialV hφ hu hp
  have hb : DifferentiableWithinAt ℝ (partialU D X.2.2) D p :=
    DoubleNull.differentiableWithinAt_partialU hφ hu hp
  have hw : DifferentiableWithinAt ℝ X.2.1 D p :=
    DoubleNull.differentiableWithinAt_of_contDiffOn hω (by norm_num) hp
  have he : HasFDerivWithinAt (fun q => Real.exp (X.2.1 q))
      (Real.exp (X.2.1 p) • fderivWithin ℝ X.2.1 D p) D p :=
    hw.hasFDerivWithinAt.exp
  have hsq1 := ha.hasFDerivWithinAt.pow 2
  have hsq2 := hb.hasFDerivWithinAt.pow 2
  have hH : HasFDerivWithinAt (lapseSource Λ t₀ δ X)
      (((2 : ℕ) • partialV D X.2.2 p ^ (2 - 1)) • fderivWithin ℝ (partialV D X.2.2) D p
        - ((2 : ℕ) • partialU D X.2.2 p ^ (2 - 1)) • fderivWithin ℝ (partialU D X.2.2) D p
        + (2 * |Λ|) • (Real.exp (X.2.1 p) • fderivWithin ℝ X.2.1 D p)) D p := by
    exact (hsq1.sub hsq2).add (he.const_mul (2 * |Λ|))
  constructor
  · rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt hH hpu]
    simp [partialU]; ring
  · rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt hH hpu]
    simp [partialV]; ring

end CriticalCollapse.ReadyD179
