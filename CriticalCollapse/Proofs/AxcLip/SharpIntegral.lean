module

public import CriticalCollapse.Proofs.AxcLip.SharpKernel

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory Real AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 T2b, L.315):
the exact sqrt(x) majorant integral used in the perturbation estimate. -/
theorem integral_sqrt_zero {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..x, Real.sqrt t) = (2 / 3) * x * Real.sqrt x := by
  have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun s : ℝ => (2 / 3) * (s * Real.sqrt s))
      (Real.sqrt t) t := by
    intro t ht
    have h := ((hasDerivAt_id t).mul ((hasDerivAt_id t).sqrt ht.1.ne')).const_mul (2 / 3 : ℝ)
    have h' : HasDerivAt (fun s : ℝ => (2 / 3) * (s * Real.sqrt s))
        ((2 / 3) * (Real.sqrt t + t / (2 * Real.sqrt t))) t := by
      simpa only [id_eq, Pi.mul_apply, one_mul, mul_one, div_eq_mul_inv] using h
    have heq : (2 / 3 : ℝ) * (Real.sqrt t + t / (2 * Real.sqrt t)) = Real.sqrt t := by
      have hs := Real.sqrt_pos.mpr ht.1
      field_simp
      nlinarith [Real.sq_sqrt ht.1.le]
    rw [heq] at h'
    exact h'
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    ((continuous_id.mul Real.continuous_sqrt).const_mul (2 / 3 : ℝ)).continuousOn hd
    (Real.continuous_sqrt.intervalIntegrable 0 x)
  simpa only [id_eq, Pi.mul_apply, Real.sqrt_zero, mul_zero, sub_zero, mul_assoc] using he

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 T2b, L.315):
the full positive T2b integral converges absolutely and is bounded by
one half of M d x/b, stronger than the source's 0.69 bound. -/
theorem transport_T2b_half_bound {η a b M d : ℝ}
    (R S : Radius η a b (1 / 50)) (hM : 0 ≤ M) (hd : 0 ≤ d)
    {p : ℝ × ℝ → ℝ} (hp : IsSourceTransportField η p)
    (hpb : ∀ z ∈ quadrant η, |p z| ≤ M)
    (hΔ : ∀ z ∈ quadrant η, |R.r z - S.r z| ≤ z.1 * z.2 * d)
    (z : Punctured η) :
    IntervalIntegrable (fun t => radiusA η S.r (t, z.1.2) * |p (t, z.1.2)| / 2 *
      |(Real.sqrt (R.r (t, z.1.2)))⁻¹ - (Real.sqrt (S.r (t, z.1.2)))⁻¹|) volume 0 z.1.1 ∧
    (∫ t in (0 : ℝ)..z.1.1, radiusA η S.r (t, z.1.2) * |p (t, z.1.2)| / 2 *
      |(Real.sqrt (R.r (t, z.1.2)))⁻¹ - (Real.sqrt (S.r (t, z.1.2)))⁻¹|) /
        Real.sqrt (S.r z.1) ≤ (1 / 2) * M * d * z.1.1 / b := by
  let x := z.1.1
  let y := z.1.2
  let F := fun t : ℝ => radiusA η S.r (t, y) * |p (t, y)| / 2 *
    |(Real.sqrt (R.r (t, y)))⁻¹ - (Real.sqrt (S.r (t, y)))⁻¹|
  let C := (9 / 16) * M * d / Real.sqrt b
  have hb := R.b_pos
  have hs := Real.sqrt_pos.mpr (S.pos z.2.1 z.2.2)
  have hx : x ∈ Icc 0 η := z.2.1.1
  have hy : y ∈ Icc 0 η := z.2.1.2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmap : MapsTo (fun t : ℝ => (t, y)) (Ioo 0 x) (quadrant η \ {(0, 0)}) := by
    intro t ht
    exact ⟨⟨⟨ht.1.le, ht.2.le.trans hx.2⟩, hy⟩,
      fun he => ht.1.ne' (congrArg Prod.fst he)⟩
  have hrawR := R.regular.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun t ht => (hmap ht).1)
  have hrawS := S.regular.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun t ht => (hmap ht).1)
  have hc : ContinuousOn F (Ioo 0 x) :=
    (((S.continuous_A.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => (hmap ht).1)).mul
        (hp.1.comp (continuous_id.prodMk continuous_const).continuousOn hmap).abs).div_const 2).mul
      (((hrawR.sqrt.inv₀ (fun t ht => (Real.sqrt_pos.mpr (R.pos (hmap ht).1 (hmap ht).2)).ne')).sub
        (hrawS.sqrt.inv₀ (fun t ht => (Real.sqrt_pos.mpr (S.pos (hmap ht).1 (hmap ht).2)).ne'))).abs)
  have hbound : ∀ t ∈ Ioo 0 x, |F t| ≤ C * Real.sqrt t := by
    intro t ht
    have hw := (hmap ht).1
    have hF : 0 ≤ F t := by
      dsimp [F]
      exact mul_nonneg (div_nonneg (mul_nonneg (S.coefficients_pos hw).1.le (abs_nonneg _)) (by norm_num))
        (abs_nonneg _)
    rw [abs_of_nonneg hF]
    exact transport_T2b_kernel_bound R S hM hd hw.1 ht.1 hy (hpb _ hw) (hΔ _ hw)
  have hiC : IntervalIntegrable (fun t : ℝ => C * Real.sqrt t) volume 0 x :=
    (continuous_const.mul Real.continuous_sqrt).intervalIntegrable 0 x
  have hiF : IntervalIntegrable F volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1]
    have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).1 hiC
    apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Real.norm_eq_abs] using hbound t ht
  have hI : |∫ t in (0 : ℝ)..x, F t| ≤ C * ((2 / 3) * x * Real.sqrt x) := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..x, |F t| := intervalIntegral.abs_integral_le_integral_abs hx.1
      _ ≤ ∫ t in (0 : ℝ)..x, C * Real.sqrt t :=
        intervalIntegral.integral_mono_on_of_le_Ioo hx.1 hiF.abs hiC hbound
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_sqrt_zero hx.1]
  refine ⟨hiF, ?_⟩
  by_cases hx0 : x = 0
  · change (∫ t in (0 : ℝ)..x, F t) / _ ≤ (1 / 2) * M * d * x / b
    simp [hx0]
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hxroot := Real.sqrt_pos.mpr hxpos
  have hbroot := Real.sqrt_pos.mpr hb
  have hlinear : b * x ≤ b * x + a * y := by nlinarith [mul_nonneg R.a_pos.le hy.1]
  have hroot : (3 / 4) * Real.sqrt b * Real.sqrt x ≤ Real.sqrt (S.r z.1) := by
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlinear) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [Real.sqrt_mul hb.le] at h
    have h' : (3 / 4) * Real.sqrt b * Real.sqrt x ≤ (3 / 4) * Real.sqrt (b * x + a * y) := by
      simpa only [mul_assoc] using h
    exact h'.trans (radius_sqrt_three_quarters S z.2.1)
  have hden : 0 < (3 / 4) * Real.sqrt b * Real.sqrt x := by positivity
  have hnum : 0 ≤ C * ((2 / 3) * x * Real.sqrt x) := by positivity
  change (∫ t in (0 : ℝ)..x, F t) / Real.sqrt (S.r z.1) ≤ (1 / 2) * M * d * x / b
  calc
    _ ≤ |∫ t in (0 : ℝ)..x, F t| / Real.sqrt (S.r z.1) :=
      div_le_div_of_nonneg_right (le_abs_self _) hs.le
    _ ≤ (C * ((2 / 3) * x * Real.sqrt x)) / Real.sqrt (S.r z.1) :=
      div_le_div_of_nonneg_right hI hs.le
    _ ≤ (C * ((2 / 3) * x * Real.sqrt x)) / ((3 / 4) * Real.sqrt b * Real.sqrt x) :=
      div_le_div_of_nonneg_left hnum hden hroot
    _ = (1 / 2) * M * d * x / b := by
      dsimp [C]
      field_simp
      ring_nf
      rw [Real.sq_sqrt hb.le]

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 T2b, L.315):
the positive kernel term obeys the source's stated 0.69 M eta d/m bound. -/
theorem transport_T2b_bound {η a b m M d : ℝ}
    (R S : Radius η a b (1 / 50)) (hm : 0 < m) (hmb : m ≤ b)
    (hM : 0 ≤ M) (hd : 0 ≤ d)
    {p : ℝ × ℝ → ℝ} (hp : IsSourceTransportField η p)
    (hpb : ∀ z ∈ quadrant η, |p z| ≤ M)
    (hΔ : ∀ z ∈ quadrant η, |R.r z - S.r z| ≤ z.1 * z.2 * d)
    (z : Punctured η) :
    (∫ t in (0 : ℝ)..z.1.1, radiusA η S.r (t, z.1.2) * |p (t, z.1.2)| / 2 *
      |(Real.sqrt (R.r (t, z.1.2)))⁻¹ - (Real.sqrt (S.r (t, z.1.2)))⁻¹|) /
        Real.sqrt (S.r z.1) ≤ (69 / 100) * M * η * d / m := by
  have hxdiv : z.1.1 / b ≤ η / m := by
    apply (div_le_div_iff₀ R.b_pos hm).2
    have h1 := mul_le_mul_of_nonneg_right hmb z.2.1.1.1
    have h2 := mul_le_mul_of_nonneg_left z.2.1.1.2 R.b_pos.le
    nlinarith
  have hη : 0 ≤ η := R.eta_pos.le
  have hD : 0 ≤ M * η * d / m := by positivity
  calc
    _ ≤ (1 / 2) * M * d * z.1.1 / b := (transport_T2b_half_bound R S hM hd hp hpb hΔ z).2
    _ = ((1 / 2) * M * d) * (z.1.1 / b) := by ring
    _ ≤ ((1 / 2) * M * d) * (η / m) := mul_le_mul_of_nonneg_left hxdiv (by positivity)
    _ = (1 / 2) * (M * η * d / m) := by ring
    _ ≤ (69 / 100) * (M * η * d / m) := mul_le_mul_of_nonneg_right (by norm_num) hD
    _ = _ := by ring

end CriticalCollapse.AxcLip
