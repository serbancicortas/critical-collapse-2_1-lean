module

public import CriticalCollapse.Proofs.MgEndB.SourceMoments

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory
open scoped ENNReal

/-- The full-slice energy controls a moment on every radial set, including
sets accumulating at the centre. Extended integrals require no artificial
cutoff or integrability premise for the moment being estimated. -/
theorem source_set_moment {f : ℝ → ℝ} {I : Set ℝ} {B R p E : ℝ}
    (hIm : MeasurableSet I) (hI : I ⊆ Ioc 0 B) (hB : 0 ≤ B)
    (hR : 0 ≤ R) (hIR : ∀ y ∈ I, y ≤ R) (hp : 0 ≤ p)
    (hf : ∀ y ∈ Ioc 0 B, 0 ≤ f y)
    (hi : IntervalIntegrable f volume 0 B)
    (hE : (∫ y in (0:ℝ)..B, f y) ≤ E) :
    (∫⁻ y in I, ENNReal.ofReal (y^p*f y)) ≤ ENNReal.ofReal (R^p*E) := by
  have hn := Real.rpow_nonneg hR p
  have hm : (∫⁻ y in I, ENNReal.ofReal (y^p*f y)) ≤
      ∫⁻ y in I, ENNReal.ofReal (R^p)*ENNReal.ofReal (f y) := by
    apply setLIntegral_mono' hIm (fun y hy => ?_)
    have hyB := hI hy
    rw [← ENNReal.ofReal_mul hn]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hyB.1.le (hIR y hy) hp) (hf y hyB))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hm
  have hfull : (∫⁻ y in Ioc 0 B, ENNReal.ofReal (f y)) =
      ENNReal.ofReal (∫ y in (0:ℝ)..B, f y) := by
    rw [intervalIntegral.integral_of_le hB]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB).mp hi)
      (ae_restrict_of_forall_mem measurableSet_Ioc hf)).symm
  calc
    _ ≤ ENNReal.ofReal (R^p)*(∫⁻ y in Ioc 0 B, ENNReal.ofReal (f y)) :=
      hm.trans (by gcongr)
    _ ≤ ENNReal.ofReal (R^p)*ENNReal.ofReal E := by
      rw [hfull]
      gcongr
    _ = _ := (ENNReal.ofReal_mul hn).symm

/-- Pure powers retain the exact primitive on arbitrary radial sets. -/
theorem source_set_power {I : Set ℝ} {R p : ℝ} (hI : I ⊆ Ioc 0 R)
    (hR : 0 ≤ R) (hp : 0 ≤ p) :
    (∫⁻ y in I, ENNReal.ofReal (y^p)) ≤ ENNReal.ofReal (R^(p+1)/(p+1)) := by
  have hc : ContinuousOn (fun y:ℝ => y^p) (Icc 0 R) :=
    continuousOn_id.rpow_const (fun _ _ => Or.inr hp)
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hR
  have he : (∫⁻ y in Ioc 0 R, ENNReal.ofReal (y^p)) = ENNReal.ofReal
      (∫ y in (0:ℝ)..R, y^p) := by
    rw [intervalIntegral.integral_of_le hR]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp hi)
      (ae_restrict_of_forall_mem measurableSet_Ioc
        (fun y hy => Real.rpow_nonneg hy.1.le p))).symm
  exact (lintegral_mono_set hI).trans (he.le.trans (ENNReal.ofReal_le_ofReal
    (source_power_integral (by norm_num) hR le_rfl hp)))

/-- The squared-field moment on an arbitrary radial set. -/
theorem source_set_square {z : ℝ → ℝ} {I : Set ℝ} {B R p E : ℝ}
    (hIm : MeasurableSet I) (hI : I ⊆ Ioc 0 B) (hB : 0 ≤ B)
    (hR : 0 ≤ R) (hIR : ∀ y ∈ I, y ≤ R) (hp : 0 ≤ p)
    (hi : IntervalIntegrable (fun y => y*z y^2) volume 0 B)
    (hE : (∫ y in (0:ℝ)..B, y*z y^2) ≤ E) :
    (∫⁻ y in I, ENNReal.ofReal (y^(p+1)*z y^2)) ≤ ENNReal.ofReal (R^p*E) := by
  have he : (∫⁻ y in I, ENNReal.ofReal (y^(p+1)*z y^2)) =
      ∫⁻ y in I, ENNReal.ofReal (y^p*(y*z y^2)) := by
    apply setLIntegral_congr_fun hIm
    intro y hy
    dsimp only
    rw [Real.rpow_add (hI hy).1,Real.rpow_one]
    congr 1
    ring
  rw [he]
  exact source_set_moment hIm hI hB hR hIR hp
    (fun y hy => mul_nonneg hy.1.le (sq_nonneg _)) hi hE

/-- The xi contribution is its Hardy density times the fifth power. -/
theorem source_set_xi {xi : ℝ → ℝ} {I : Set ℝ} {B R E : ℝ}
    (hIm : MeasurableSet I) (hI : I ⊆ Ioc 0 B) (hB : 0 ≤ B)
    (hR : 0 ≤ R) (hIR : ∀ y ∈ I, y ≤ R)
    (hi : IntervalIntegrable (fun y => xi y^2/y) volume 0 B)
    (hE : (∫ y in (0:ℝ)..B, xi y^2/y) ≤ E) :
    (∫⁻ y in I, ENNReal.ofReal (y^4*xi y^2)) ≤ ENNReal.ofReal (R^5*E) := by
  have hh := source_set_moment hIm hI hB hR hIR (p := 5) (by norm_num)
    (fun y hy => div_nonneg (sq_nonneg _) hy.1.le) hi hE
  norm_num only [Real.rpow_ofNat] at hh
  convert hh using 1
  apply setLIntegral_congr_fun hIm
  intro y hy
  congr 1
  have hy0 := (hI hy).1.ne'
  field_simp

end CriticalCollapse.MgEndB
