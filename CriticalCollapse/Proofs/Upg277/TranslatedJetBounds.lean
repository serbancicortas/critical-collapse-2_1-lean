module

public import CriticalCollapse.Proofs.Upg277.LogGaugeAffine

@[expose] public section
namespace CriticalCollapse.Upg277
open Set YClass ZClass
open scoped ENNReal Pointwise

/-- Graph node C3-UPG(iv), source interval translation
(619–622): translation preserves the actual
within-interval j-th Holder bound, with coefficient one. -/
theorem c3Upg_translatedJet_holder_le {n : ℕ} {u l β C : ℝ} {f : ℝ → ℝ}
    (hC : 0 ≤ C) (hf : ContDiffOn ℝ n f (Icc 0 l))
    (hHol : holderSemi1 β (Icc 0 l) (iteratedDerivWithin n f (Icc 0 l)) ≤ ENNReal.ofReal C) :
    ContDiffOn ℝ n (fun v => f (v-u)) (Icc u (u+l)) ∧
    holderSemi1 β (Icc u (u+l))
      (iteratedDerivWithin n (fun v => f (v-u)) (Icc u (u+l))) ≤ ENNReal.ofReal C := by
  have hm : MapsTo (fun v : ℝ => v-u) (Icc u (u+l)) (Icc 0 l) := by
    intro v hv
    exact ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
  have he : -u +ᵥ Icc u (u+l)=Icc (0:ℝ) l := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      simp only [vadd_eq_add]
      exact ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
    · intro hx
      exact ⟨u+x,⟨by linarith only [hx.1],by linarith only [hx.2]⟩,by simp [vadd_eq_add]⟩
  refine ⟨hf.comp (by fun_prop) hm,?_⟩
  have hpair := holder1_pairs_of_le hC hHol

  apply CextO2.holderSemi1_le_of_pair_bound
  intro x hx y hy _
  simp only [iteratedDerivWithin_comp_sub_const,he]
  simpa only [sub_sub_sub_cancel_right] using hpair _ (hm hx) _ (hm hy)

end CriticalCollapse.Upg277
