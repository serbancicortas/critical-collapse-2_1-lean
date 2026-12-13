module

public import Mathlib
public import CriticalCollapse.Proofs.ReadyC178.NearNorm
public import CriticalCollapse.Proofs.DsS3.SecondOrder

@[expose] public section

namespace CriticalCollapse.ReadyC178

open Set Loc4 Loc4b GtCt14 SmallSet2.Unique Abel S0R SideS

/-- Graph node LOC4-UC#near-gamma: `N_X = Q_X(-R_{X,ρ}φ_{X,ρ} + R_{X,t}φ_{X,t})`
(the landed `scalarSource`) is `C¹`, vanishes on `Γ`, and `|N_X| ≤ B_X ρ` with
`B_X = sup |∂_ρ N_X|` (sup over `Δ_J`). -/
theorem nearGamma_N {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    ContDiffOn ℝ 1 (scalarSource t₀ δ X) (deltaJ t₀ δ) ∧
    (∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → scalarSource t₀ δ X (0, t) = 0) ∧
    (∀ p ∈ deltaJ t₀ δ, |scalarSource t₀ δ X p| ≤
      sideC0Norm t₀ δ (partialU (deltaJ t₀ δ) (scalarSource t₀ δ X)) * p.1) := by
  have hN := (ctxRepr_scalarEquation hδ hX).1
  obtain ⟨hR2, -, hRpos⟩ := ctxRepr_radiusFactor hδ hX
  have hc := hX
  rcases hc with ⟨hr, _, hφ, _, _, _, _, hcen⟩
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  -- R = 1 on Γ
  have hR1 : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → loc4R t₀ δ X.1 (0, t) = 1 := by
    intro t ht
    have hj := (hcen (0, t) ⟨ht, rfl⟩).2.1
    simp only [loc4R, mul_zero, hj, intervalIntegral.integral_const, sub_zero, one_smul]
  have hRt : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ →
      partialV (deltaJ t₀ δ) (loc4R t₀ δ X.1) (0, t) = 0 := fun t ht =>
    gtCt14Uniqueness_centreConstant hδ (hR2.of_le (by norm_num)) hR1 ht
  have hzero : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → scalarSource t₀ δ X (0, t) = 0 := by
    intro t ht
    have hφU := (hcen (0, t) ⟨ht, rfl⟩).2.2.2.2.2
    simp only [scalarSource, hRt t ht, hφU, mul_zero, zero_mul, add_zero]
  refine ⟨hN, hzero, ?_⟩
  intro p hp
  have hprim := radial_primitive (t₀ := t₀) hδ hN hzero hp
  have hcont : ContinuousOn (partialU (deltaJ t₀ δ) (scalarSource t₀ δ X)) (deltaJ t₀ δ) :=
    (hN.continuousOn_fderivWithin hu (by norm_num)).clm_apply continuousOn_const
  have hb : ∀ q ∈ deltaJ t₀ δ, |partialU (deltaJ t₀ δ) (scalarSource t₀ δ X) q| ≤
      sideC0Norm t₀ δ (partialU (deltaJ t₀ δ) (scalarSource t₀ δ X)) :=
    fun q hq => abs_le_sideC0Norm hcont hq
  rw [hprim, abs_mul, abs_of_nonneg hp.1, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_avgI_le (rhoStar_deltaJ t₀ δ) 0 hb hp) hp.1

end CriticalCollapse.ReadyC178
