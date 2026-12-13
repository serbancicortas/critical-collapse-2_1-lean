module

public import CriticalCollapse.Proofs.CtxHol.ScalarFromBase
public import CriticalCollapse.Proofs.CtxHol2.EdgeBounds

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set ZClass

/-- Graph node CTX-HOL: all null-coordinate
low-order bounds follow from the actual source bounds in (rho,t), including the
positive lapse. No change of the source norm is assumed. -/
theorem ctxHol_base_null_bounds {Λ r₀ k u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ)
    (hb : BaseBounds Λ r₀ k (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    let ω := fun p => Real.log (Ω2 p)
    |Ω2 p| ≤ k ∧ |r p| ≤ k ∧
    (|partialU Q φ p| ≤ k ∧ |partialV Q φ p| ≤ k) ∧
    (|partialU Q ω p| ≤ k ∧ |partialV Q ω p| ≤ k) ∧
    (|partialU Q r p| ≤ k ∧ |partialV Q r p| ≤ k) ∧
    (|partialU Q (partialU Q r) p| ≤ k ∧ |partialU Q (partialV Q r) p| ≤ k ∧
      |partialV Q (partialU Q r) p| ≤ k ∧ |partialV Q (partialV Q r) p| ≤ k) := by
  dsimp only
  obtain ⟨hk,_,_,hφ,hω,hr1,hr2,hr,hΩ⟩ := hb
  have hk0 : 0 ≤ k := by linarith
  have hrC : ContDiffOn ℝ 2 r (Icc u₀ u₁ ×ˢ Icc v₀ v₁) := hsol.2.2.2.1.of_le (by norm_num)
  have hωC := hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hrval : |r p| ≤ k := (ENNReal.ofReal_le_ofReal_iff hk0).mp
    ((le_iSup₂_of_le p hp le_rfl).trans hr)
  have hΩval : Real.exp |Real.log (Ω2 p)| ≤ k := by
    have hh : |Real.exp (|Real.log (Ω2 p)|)| ≤ k := (abs_le_supNorm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΩ) hp).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hΩ).trans (le_of_eq (ENNReal.toReal_ofReal hk0)))
    simpa only [abs_of_pos (Real.exp_pos _)] using hh
  have hΩpos := hsol.2.2.2.2.2.1 p hp
  refine ⟨?_, hrval,
    ctxHol_null_first_le hsol.2.1 (hsol.2.2.2.2.1.differentiableOn (by norm_num)) hk0 hφ hp,
    ctxHol_null_first_le hsol.2.1 (hωC.differentiableOn (by norm_num)) hk0 hω hp,
    ctxHol_null_first_le hsol.2.1 (hrC.differentiableOn (by norm_num)) hk0 hr1 hp,
    ctxHol_null_second_le hsol.2.1 (ctxHol_rectangle_closure_interior hu hv) hrC hk0 hr2 hp⟩
  calc |Ω2 p| = Real.exp (Real.log (Ω2 p)) := by rw [abs_of_pos hΩpos,Real.exp_log hΩpos]
    _ ≤ Real.exp |Real.log (Ω2 p)| := Real.exp_le_exp.mpr (le_abs_self _)
    _ ≤ k := hΩval

/-- Graph node CTX-HOL: each of the six edge pure
suprema is bounded by the real value of S_2, whose finiteness follows from the
source classical regularity. -/
theorem ctxHol_edgeTwoSup_real_bounds {Λ u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ) :
    let S := (edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal
    (∀ u ∈ Icc u₀ u₁,
      |iteratedDerivWithin 2 (fun u => φ (u,v₀)) (Icc u₀ u₁) u| ≤ S ∧
      |iteratedDerivWithin 2 (fun u => Real.log (Ω2 (u,v₀))) (Icc u₀ u₁) u| ≤ S ∧
      |iteratedDerivWithin 3 (fun u => r (u,v₀)) (Icc u₀ u₁) u| ≤ S) ∧
    (∀ v ∈ Icc v₀ v₁,
      |iteratedDerivWithin 2 (fun v => φ (u₀,v)) (Icc v₀ v₁) v| ≤ S ∧
      |iteratedDerivWithin 2 (fun v => Real.log (Ω2 (u₀,v))) (Icc v₀ v₁) v| ≤ S ∧
      |iteratedDerivWithin 3 (fun v => r (u₀,v)) (Icc v₀ v₁) v| ≤ S) := by
  dsimp only
  let S := edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ
  have hfin : S ≠ ⊤ := (ctxHol_edgeTwoSup_finite hu hv hsol).ne
  have hbound (I : Set ℝ) (f : ℝ → ℝ) (h : supNorm1 I f ≤ S) {x : ℝ} (hx : x ∈ I) :
      |f x| ≤ S.toReal :=
    (abs_le_supNorm1 (ne_top_of_le_ne_top hfin h) hx).trans (ENNReal.toReal_mono hfin h)
  constructor
  · intro u hu'
    refine ⟨hbound _ _ ?_ hu', hbound _ _ ?_ hu', hbound _ _ ?_ hu'⟩
    · exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    · exact le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
    · exact le_add_self.trans le_self_add
  · intro v hv'
    refine ⟨hbound _ _ ?_ hv', hbound _ _ ?_ hv', hbound _ _ ?_ hv'⟩
    · exact le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    · exact le_add_self.trans (le_self_add.trans le_self_add)
    · exact le_add_self

end CriticalCollapse.CtxHol
