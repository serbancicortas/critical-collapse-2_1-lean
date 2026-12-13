module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE1-CIN (review C-BG): the reference primitive for the
integrable logarithmic coordinate loss stays in the fixed interval [-2,0]. -/
theorem logarithmic_primitive_range {v : ℝ} (hv : -1 ≤ v) (hv0 : v < 0) :
    -2 ≤ v*(2-Real.log (-v)) ∧ v*(2-Real.log (-v)) ≤ 0 := by
  have ht : 0 < -v := by linarith
  have ht1 : -v ≤ 1 := by linarith
  have hl := Real.log_nonpos ht.le ht1
  have hlo := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ht) ht.le
  simp only [mul_sub,mul_one,mul_inv_cancel₀ ht.ne'] at hlo
  constructor
  · nlinarith
  · exact mul_nonpos_of_nonpos_of_nonneg hv0.le (by linarith)

/-- Graph node RIIE1-CIN (review C-BG): a logarithmic physical-V
slope loss integrates with a uniform constant even when the upper endpoint
approaches zero. Derivatives are taken within the original negative interval. -/
theorem logarithmic_interval_bound {a b C : ℝ} {F : ℝ → ℝ}
    (ha : -1 ≤ a) (hab : a ≤ b) (hb : b < 0) (hC : 0 ≤ C)
    (hF : ContDiffOn ℝ 1 F (Icc a b))
    (hderiv : ∀ v ∈ Icc a b,
      |derivWithin F (Icc a b) v| ≤ C*(1-Real.log (-v))) :
    |F b-F a| ≤ 2*C := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · simp only [sub_self,abs_zero]
    positivity
  let G := fun v : ℝ => v*(2-Real.log (-v))
  let W := fun v : ℝ => 1-Real.log (-v)
  have hneg : ∀ v ∈ Icc a b, v < 0 := fun v hv => hv.2.trans_lt hb
  have hW : ContinuousOn W (Icc a b) := by
    exact continuousOn_const.sub (continuousOn_id.neg.log
      (fun v hv => (neg_pos.mpr (hneg v hv)).ne'))
  have hGderiv : ∀ v ∈ Icc a b, HasDerivAt G (W v) v := by
    intro v hv
    have hvne : v ≠ 0 := (hneg v hv).ne
    have hd := (hasDerivAt_id v).mul (((hasDerivAt_id v).neg.log
      (neg_ne_zero.mpr hvne)).const_sub 2)
    convert hd using 1
    · ext t
      simp only [G,Pi.mul_apply,Pi.neg_apply,id_eq]
    · dsimp only [G,W]
      simp only [Pi.mul_apply,Pi.neg_apply,id_eq]
      field_simp [hvne]
      ring
  have hWi : IntervalIntegrable W MeasureTheory.volume a b := hW.intervalIntegrable_of_Icc hab.le
  have hprimitive : (∫ v in a..b, W v) = G b-G a := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hab.le] using hGderiv) hWi
  have hfc : ContinuousOn F (Icc a b) := hF.continuousOn
  have hfd : DifferentiableOn ℝ F (Ioo a b) := by
    intro v hv
    exact ((hF v ⟨hv.1.le,hv.2.le⟩).differentiableWithinAt (by norm_num)).mono Ioo_subset_Icc_self
  have hbound : ∀ᵐ v : ℝ, v ∈ Ioo a b → ‖deriv F v‖ ≤ C*W v := by
    filter_upwards [] with v hv
    have hh := hderiv v ⟨hv.1.le,hv.2.le⟩
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hv.1 hv.2)] at hh
    simpa only [Real.norm_eq_abs,W] using hh
  have hh := norm_sub_le_integral_of_norm_deriv_le_of_le hab.le hfc hfd hbound
    (hWi.const_mul C)
  rw [intervalIntegral.integral_const_mul,hprimitive] at hh
  have hga := (logarithmic_primitive_range ha (hab.trans hb)).1
  have hgb := (logarithmic_primitive_range (ha.trans hab.le) hb).2
  simp only [Real.norm_eq_abs] at hh
  dsimp only [G] at hh
  nlinarith [mul_le_mul_of_nonneg_left (show b*(2-Real.log (-b))-a*(2-Real.log (-a)) ≤ 2 by linarith) hC]

/-- Graph node RIIE1-CIN (review C-BG): the refined IIF scalar row and
the inverse power-chart factor give the physical-coordinate logarithmic slope.
The chart-factor error is multiplied by the background slope explicitly. -/
theorem logarithmic_chart_slope {n t ell eps A M B X Y mu P Q : ℝ}
    (hn : 4 ≤ n) (ht : 0 < t) (ht1 : t ≤ 1) (hell : 0 ≤ ell)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hB : 0 ≤ B) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hmu : |mu| ≤ M) (hmuDiff : |mu-1| ≤ M*eps*(1+ell))
    (hP : |P| ≤ A*eps*(X+ell*t^(n-1)*Y)) (hQ : |Q| ≤ B) :
    |mu*P+(1-eps)*(mu-1)*Q| ≤ (M*A*(X+Y)+M*B)*eps*(1+ell) := by
  have hpow : t^(n-1) ≤ 1 := by
    simpa using Real.rpow_le_rpow ht.le ht1 (by linarith : 0 ≤ n-1)
  have hweight : X+ell*t^(n-1)*Y ≤ (X+Y)*(1+ell) := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hell) hY
    nlinarith only [hh,mul_nonneg hX hell,hY]
  have hP' : |P| ≤ A*eps*((X+Y)*(1+ell)) :=
    hP.trans (mul_le_mul_of_nonneg_left hweight (by positivity))
  have hscale : |1-eps| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  calc
    _ ≤ |mu*P|+|(1-eps)*(mu-1)*Q| := abs_add_le _ _
    _ = |mu| * |P|+|1-eps| * |mu-1| * |Q| := by rw [abs_mul,abs_mul,abs_mul]
    _ ≤ M*(A*eps*((X+Y)*(1+ell)))+1*(M*eps*(1+ell))*B := by gcongr
    _ = _ := by ring

/-- Graph node RIIE1-CIN (source L.2627; review C-BG): the actual
physical scalar difference is O(epsilon) after integrating the retained
logarithmic IIF row from the RR-63-D matching datum. -/
theorem first_strip_scalar_value {n a b eps C0 A M B X Y : ℝ}
    {F mu P Q : ℝ → ℝ}
    (hn : 4 ≤ n) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b < 0)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hC0 : 0 ≤ C0) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hF : ContDiffOn ℝ 1 F (Icc a b))
    (hRR63D : |F a| ≤ C0*eps)
    (hmu : ∀ v ∈ Icc a b, |mu v| ≤ M ∧ |mu v-1| ≤ M*eps*(1-Real.log (-v)))
    (hIIFPHI : ∀ v ∈ Icc a b,
      |P v| ≤ A*eps*(X+(-Real.log (-v))*(-v)^(n-1)*Y))
    (hIIFBG : ∀ v ∈ Icc a b, |Q v| ≤ B)
    (hphysical : ∀ v ∈ Icc a b, derivWithin F (Icc a b) v =
      mu v*P v+(1-eps)*(mu v-1)*Q v) :
    |F b| ≤ (C0+2*(M*A*(X+Y)+M*B))*eps := by
  have hderiv : ∀ v ∈ Icc a b,
      |derivWithin F (Icc a b) v| ≤ ((M*A*(X+Y)+M*B)*eps)*(1-Real.log (-v)) := by
    intro v hv
    have hvt : 0 < -v := by linarith [hv.2]
    have hvt1 : -v ≤ 1 := by linarith [hv.1]
    have hell : 0 ≤ -Real.log (-v) := neg_nonneg.mpr (Real.log_nonpos hvt.le hvt1)
    rw [hphysical v hv]
    convert logarithmic_chart_slope hn hvt hvt1 hell heps heps1 hA hM hB hX hY
      (hmu v hv).1 (by simpa only [sub_eq_add_neg] using (hmu v hv).2)
      (hIIFPHI v hv) (hIIFBG v hv) using 1 <;> ring
  have hh := logarithmic_interval_bound ha hab hb (by positivity) hF hderiv
  calc
    |F b| = |(F b-F a)+F a| := by congr 1; ring
    _ ≤ |F b-F a|+|F a| := abs_add_le _ _
    _ ≤ _ := by nlinarith only [hh,hRR63D]

/-- Graph node RIIE1-CIN (review C-BG): the scalar value estimate is
uniform at every point of the first-strip incoming slice, including its
matching endpoint. The derivative keeps the original large interval. -/
theorem first_strip_scalar_values {n a b eps C0 A M B X Y : ℝ}
    {F mu P Q : ℝ → ℝ}
    (hn : 4 ≤ n) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b < 0)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hC0 : 0 ≤ C0) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hF : ContDiffOn ℝ 1 F (Icc a b))
    (hRR63D : |F a| ≤ C0*eps)
    (hmu : ∀ v ∈ Icc a b, |mu v| ≤ M ∧ |mu v-1| ≤ M*eps*(1-Real.log (-v)))
    (hIIFPHI : ∀ v ∈ Icc a b,
      |P v| ≤ A*eps*(X+(-Real.log (-v))*(-v)^(n-1)*Y))
    (hIIFBG : ∀ v ∈ Icc a b, |Q v| ≤ B)
    (hphysical : ∀ v ∈ Icc a b, derivWithin F (Icc a b) v =
      mu v*P v+(1-eps)*(mu v-1)*Q v) :
    ∀ v ∈ Icc a b, |F v| ≤ (C0+2*(M*A*(X+Y)+M*B))*eps := by
  intro v hv
  rcases eq_or_lt_of_le hv.1 with rfl | hav
  · exact hRR63D.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) heps)
  · have hsub : Icc a v ⊆ Icc a b := fun t ht => ⟨ht.1,ht.2.trans hv.2⟩
    apply first_strip_scalar_value hn ha hav.le (hv.2.trans_lt hb) heps heps1
      hC0 hA hM hB hX hY (hF.mono hsub) hRR63D
      (fun t ht => hmu t (hsub ht)) (fun t ht => hIIFPHI t (hsub ht))
      (fun t ht => hIIFBG t (hsub ht))
    intro t ht
    have hh := ((hF t (hsub ht)).differentiableWithinAt (by norm_num)).hasDerivWithinAt.mono hsub
    rw [hh.derivWithin (uniqueDiffOn_Icc hav t ht)]
    exact hphysical t (hsub ht)

end CriticalCollapse.RiiEps
