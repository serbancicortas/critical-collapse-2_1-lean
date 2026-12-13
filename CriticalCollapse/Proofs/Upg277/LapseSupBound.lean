module

public import CriticalCollapse.Proofs.Upg277.GaugeLiftHolder

@[expose] public section
namespace CriticalCollapse.Upg277
open Set Loc4b ZClass

/-- Graph node C3-UPG(iv), both log-slope tensor suprema
(603–608,619–622): a common one-dimensional
j-th log-slope cap controls both lifted additive tensors explicitly.
This supplies low as well as top lapse inputs to the second gauge. -/
theorem c3Upg_lapseGauge_tensor_norm_le {n : ℕ} {S : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {J : ℝ → ℝ} {C H : ℝ}
    (hS : UniqueDiffOn ℝ S) (hI : UniqueDiffOn ℝ I) (hH : 0 ≤ H)
    (hf : ContDiffOn ℝ n f S) (hJ : ContDiffOn ℝ n J I)
    (hcoord : ∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I)
    (hF : ∀ z ∈ S, ‖iteratedFDerivWithin ℝ n f S z‖ ≤ C)
    (hTop : ∀ v ∈ I, |iteratedDerivWithin n J I v| ≤ H) :
    ∀ z ∈ S,
      ‖iteratedFDerivWithin ℝ n (fun q => f q+(J (q.2-q.1)+J (q.2+q.1))) S z‖ ≤ C+2^(n+1)*H := by
  let fm := fun q : ℝ × ℝ => J (q.2-q.1)
  let fp := fun q : ℝ × ℝ => J (q.2+q.1)
  have hm : ContDiffOn ℝ n fm S := hJ.comp (by fun_prop) (fun q hq => (hcoord q hq).1)
  have hp : ContDiffOn ℝ n fp S := hJ.comp (by fun_prop) (fun q hq => (hcoord q hq).2)
  intro z hz
  have hM := c3Upg_lift_tensor_norm_le hS hI (by norm_num : |(-1:ℝ)| ≤ 1) hH
    (fun q hq => by simpa only [neg_one_mul,← sub_eq_add_neg] using (hcoord q hq).1) hJ hTop hz
  have hP := c3Upg_lift_tensor_norm_le hS hI (by norm_num : |(1:ℝ)| ≤ 1) hH
    (fun q hq => by simpa only [one_mul] using (hcoord q hq).2) hJ hTop hz
  rw [fun_iteratedFDerivWithin_add_apply (hf z hz) ((hm.add hp) z hz) hS hz,
    fun_iteratedFDerivWithin_add_apply (hm z hz) (hp z hz) hS hz]
  calc _ ≤ ‖iteratedFDerivWithin ℝ n f S z‖+
      (‖iteratedFDerivWithin ℝ n fm S z‖+‖iteratedFDerivWithin ℝ n fp S z‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
       _ ≤ C+((2:ℝ)^n*H+(2:ℝ)^n*H) := by
         gcongr
         · exact hF z hz
         · simpa only [fm,neg_one_mul,← sub_eq_add_neg] using hM
         · simpa only [fp,one_mul] using hP
       _ = C+2^(n+1)*H := by rw [pow_succ]; ring

end CriticalCollapse.Upg277
