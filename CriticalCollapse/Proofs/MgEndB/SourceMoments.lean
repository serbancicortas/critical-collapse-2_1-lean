module

public import CriticalCollapse.Proofs.MgEndB.SourceLowerOrder
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory

/-- H4MG-CLOSE L193–201: any nonnegative slice density with finite
full-slice energy controls its higher radial moment on every subinterval. -/
theorem source_moment_bound {f : ℝ → ℝ} {ε b B R p E : ℝ}
    (hε : 0 ≤ ε) (hεb : ε ≤ b) (hbB : b ≤ B) (hBR : B ≤ R) (hp : 0 ≤ p)
    (hf0 : ∀ y ∈ Icc 0 B, 0 ≤ f y) (hfi : IntervalIntegrable f volume 0 B)
    (hpi : IntervalIntegrable (fun y => y^p*f y) volume ε b)
    (hE : (∫ y in (0:ℝ)..B, f y) ≤ E) :
    (∫ y in ε..b, y^p*f y) ≤ R^p*E := by
  have hsub : uIcc ε b ⊆ uIcc 0 B := by
    rw [uIcc_of_le hεb,uIcc_of_le ((hε.trans hεb).trans hbB)]
    exact Icc_subset_Icc hε hbB
  have hm := intervalIntegral.integral_mono_on hεb hpi
    ((hfi.mono_set hsub).const_mul (R^p)) (fun y hy =>
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hε.trans hy.1) ((hy.2.trans hbB).trans hBR) hp)
        (hf0 y ⟨hε.trans hy.1,hy.2.trans hbB⟩))
  rw [intervalIntegral.integral_const_mul] at hm
  have hs : (∫ y in ε..b, f y) ≤ ∫ y in (0:ℝ)..B, f y :=
    intervalIntegral.integral_mono_interval hε hεb hbB
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => hf0 y ⟨hy.1.le,hy.2⟩)) hfi
  exact hm.trans (mul_le_mul_of_nonneg_left (hs.trans hE)
    (Real.rpow_nonneg (((hε.trans hεb).trans hbB).trans hBR) _))

/-- H4MG-CLOSE L193–194: retain the exact power primitive before
bounding its denominator. This gives the leading source coefficient eight. -/
theorem source_power_integral {ε b R p : ℝ} (hε : 0 ≤ ε) (hεb : ε ≤ b)
    (hbR : b ≤ R) (hp : 0 ≤ p) :
    (∫ y in ε..b, y^p) ≤ R^(p+1)/(p+1) := by
  have hR : 0 ≤ R := (hε.trans hεb).trans hbR
  have hc : ContinuousOn (fun y:ℝ => y^p) (Icc 0 R) :=
    continuousOn_id.rpow_const (fun _ _ => Or.inr hp)
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hR
  have hh : (∫ y in ε..b, y^p) ≤ ∫ y in (0:ℝ)..R, y^p :=
    intervalIntegral.integral_mono_interval hε hεb hbR
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => Real.rpow_nonneg hy.1.le p)) hi
  have he : (∫ y in (0:ℝ)..R, y^p) = R^(p+1)/(p+1) := by
    rw [integral_rpow (Or.inl (by linarith only [hp]))]
    rw [Real.zero_rpow (by linarith only [hp] : p+1 ≠ 0),sub_zero]
  exact hh.trans_eq he

/-- H4MG-CLOSE L195–201: a positive radial power times a squared
field is bounded by the full slice energy with its one radial weight. -/
theorem source_square_moment {z : ℝ → ℝ} {ε b B R p E : ℝ}
    (hε : 0 < ε) (hεb : ε ≤ b) (hbB : b ≤ B) (hBR : B ≤ R) (hp : 0 ≤ p)
    (hzi : IntervalIntegrable (fun y => y*z y^2) volume 0 B)
    (hzc : ContinuousOn z (Icc ε b))
    (hE : (∫ y in (0:ℝ)..B, y*z y^2) ≤ E) :
    (∫ y in ε..b, y^(p+1)*z y^2) ≤ R^p*E := by
  have hpow : ContinuousOn (fun y:ℝ => y^p) (Icc ε b) :=
    continuousOn_id.rpow_const (fun y hy => Or.inl (hε.trans_le hy.1).ne')
  have hpi := (hpow.mul (continuousOn_id.mul (hzc.pow 2))).intervalIntegrable_of_Icc
    (μ := volume) hεb
  have hh := source_moment_bound hε.le hεb hbB hBR hp
    (fun y hy => mul_nonneg hy.1 (sq_nonneg (z y))) hzi hpi hE
  convert hh using 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hεb] at hy
  dsimp only
  rw [Real.rpow_add (hε.trans_le hy.1),Real.rpow_one]
  ring

/-- H4MG-CLOSE L199: the xi contribution uses its exact Hardy
energy, with five additional radial powers. -/
theorem source_xi_moment {xi : ℝ → ℝ} {ε b B R E : ℝ}
    (hε : 0 < ε) (hεb : ε ≤ b) (hbB : b ≤ B) (hBR : B ≤ R)
    (hxi : IntervalIntegrable (fun y => xi y^2/y) volume 0 B)
    (hxc : ContinuousOn xi (Icc ε b))
    (hE : (∫ y in (0:ℝ)..B, xi y^2/y) ≤ E) :
    (∫ y in ε..b, y^4*xi y^2) ≤ R^5*E := by
  have hc5 : ContinuousOn (fun y:ℝ => y^(5:ℝ)) (Icc ε b) :=
    continuousOn_id.rpow_const (fun _ _ => Or.inr (by norm_num))
  have hpi : IntervalIntegrable (fun y => y^(5:ℝ)*(xi y^2/y)) volume ε b :=
    (hc5.mul ((hxc.pow 2).div continuousOn_id
      (fun y hy => (hε.trans_le hy.1).ne'))).intervalIntegrable_of_Icc hεb
  have hh := source_moment_bound hε.le hεb hbB hBR (p := 5) (by norm_num)
    (fun y hy => div_nonneg (sq_nonneg _) hy.1) hxi hpi hE
  rw [Real.rpow_ofNat] at hh
  convert hh using 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hεb] at hy
  dsimp only
  rw [Real.rpow_ofNat]
  have hy0 := (hε.trans_le hy.1).ne'
  field_simp

end CriticalCollapse.MgEndB
