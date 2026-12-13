module

public import CriticalCollapse.Proofs.AxcLip.SharpIntegral
public import CriticalCollapse.Proofs.AxcLip.TransportStability

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 T1, L.313;
review C-2): the outer inverse-radius factor contributes at most
2 sqrt(2) gamma M eta d/m. The sharper internal constant is 12/5. -/
theorem transport_T1_bound {η a b m γ M d : ℝ}
    (R S : Radius η a b (1 / 50)) (hm : 0 < m) (hmb : m ≤ b)
    (hγ : 1 ≤ γ) (hab : a / b ≤ γ) (hM : 0 ≤ M) (hd : 0 ≤ d)
    {p : ℝ × ℝ → ℝ} (hp : IsSourceTransportField η p)
    (hpb : ∀ z ∈ quadrant η, |p z| ≤ M)
    (z : Punctured η) (hΔ : |R.r z.1 - S.r z.1| ≤ z.1.1 * z.1.2 * d) :
    |((Real.sqrt (R.r z.1))⁻¹ - (Real.sqrt (S.r z.1))⁻¹) *
      ∫ t in (0 : ℝ)..z.1.1, radiusA η R.r (t, z.1.2) * p (t, z.1.2) /
        (2 * Real.sqrt (R.r (t, z.1.2)))| ≤ 2 * Real.sqrt 2 * γ * M * η * d / m := by
  have hγ0 : 0 ≤ γ := by linarith
  have hη : 0 ≤ η := R.eta_pos.le
  have hδ : 0 ≤ η * d / m := by positivity
  have hI := transportQ_integral_abs_le R (sourceField_isTransportField hη hp)
    (by positivity : 0 ≤ 2 * γ) hM hpb (fun _ hw => radius_Qratio_le R hγ0 hab hw) z
  have hrel := radius_difference_relative R S hm hmb hd z.2.1 hΔ
  have hinv := radius_inverse_sqrt_relative R S z.2.1 z.2.2 hδ hrel
  rw [abs_mul]
  calc
    _ ≤ |(Real.sqrt (R.r z.1))⁻¹ - (Real.sqrt (S.r z.1))⁻¹| *
        (2 * γ * M * Real.sqrt (R.r z.1)) := mul_le_mul_of_nonneg_left hI (abs_nonneg _)
    _ = (2 * γ * M) * (Real.sqrt (R.r z.1) *
        |(Real.sqrt (R.r z.1))⁻¹ - (Real.sqrt (S.r z.1))⁻¹|) := by ring
    _ ≤ (2 * γ * M) * ((6 / 5) * (η * d / m)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (12 / 5) * (γ * M * (η * d / m)) := by ring
    _ ≤ (2 * Real.sqrt 2) * (γ * M * (η * d / m)) := by
      have hsqrt : (6 / 5 : ℝ) ≤ Real.sqrt 2 :=
        (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
      apply mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 T1, L.313):
the source's simplified T1 coefficient is 3 gamma. -/
theorem transport_T1_three_bound {η a b m γ M d : ℝ}
    (R S : Radius η a b (1 / 50)) (hm : 0 < m) (hmb : m ≤ b)
    (hγ : 1 ≤ γ) (hab : a / b ≤ γ) (hM : 0 ≤ M) (hd : 0 ≤ d)
    {p : ℝ × ℝ → ℝ} (hp : IsSourceTransportField η p)
    (hpb : ∀ z ∈ quadrant η, |p z| ≤ M)
    (z : Punctured η) (hΔ : |R.r z.1 - S.r z.1| ≤ z.1.1 * z.1.2 * d) :
    |((Real.sqrt (R.r z.1))⁻¹ - (Real.sqrt (S.r z.1))⁻¹) *
      ∫ t in (0 : ℝ)..z.1.1, radiusA η R.r (t, z.1.2) * p (t, z.1.2) /
        (2 * Real.sqrt (R.r (t, z.1.2)))| ≤ 3 * γ * M * η * d / m := by
  have h := transport_T1_bound R S hm hmb hγ hab hM hd hp hpb z hΔ
  have hγ0 : 0 ≤ γ := by linarith
  have hη : 0 ≤ η := R.eta_pos.le
  have hroot : Real.sqrt 2 ≤ (3 : ℝ) / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  calc
    _ ≤ 2 * Real.sqrt 2 * γ * M * η * d / m := h
    _ = Real.sqrt 2 * (2 * γ * M * η * d / m) := by ring
    _ ≤ (3 / 2) * (2 * γ * M * η * d / m) := mul_le_mul_of_nonneg_right hroot (by positivity)
    _ = _ := by ring

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 T2a, L.314):
the coefficient-difference term converges absolutely and obeys the source
2 M eta d/m bound. This uses the actual source coefficient increment t d. -/
theorem transport_T2a_bound {η a b m M d : ℝ}
    (R S : Radius η a b (1 / 50)) (hm : 0 < m) (hmb : m ≤ b)
    (hM : 0 ≤ M) (hd : 0 ≤ d)
    {p : ℝ × ℝ → ℝ} (hp : IsSourceTransportField η p)
    (hpb : ∀ z ∈ quadrant η, |p z| ≤ M)
    (hΔA : ∀ z ∈ quadrant η, |radiusA η R.r z - radiusA η S.r z| ≤ z.1 * d)
    (z : Punctured η) :
    IntervalIntegrable (fun t => (radiusA η R.r (t, z.1.2) - radiusA η S.r (t, z.1.2)) *
      p (t, z.1.2) / (2 * Real.sqrt (R.r (t, z.1.2)))) volume 0 z.1.1 ∧
    (∫ t in (0 : ℝ)..z.1.1, |(radiusA η R.r (t, z.1.2) - radiusA η S.r (t, z.1.2)) *
      p (t, z.1.2) / (2 * Real.sqrt (R.r (t, z.1.2)))|) /
        Real.sqrt (S.r z.1) ≤ 2 * M * η * d / m := by
  let x := z.1.1
  let y := z.1.2
  let F := fun t : ℝ => (radiusA η R.r (t, y) - radiusA η S.r (t, y)) *
    p (t, y) / (2 * Real.sqrt (R.r (t, y)))
  let C := M * d / b * Real.sqrt (R.r z.1)
  have hb := R.b_pos
  have hη : 0 ≤ η := R.eta_pos.le
  have hs := Real.sqrt_pos.mpr (S.pos z.2.1 z.2.2)
  have hx : x ∈ Icc 0 η := z.2.1.1
  have hy : y ∈ Icc 0 η := z.2.1.2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmap : MapsTo (fun t : ℝ => (t, y)) (Ioo 0 x) (quadrant η \ {(0, 0)}) := by
    intro t ht
    exact ⟨⟨⟨ht.1.le, ht.2.le.trans hx.2⟩, hy⟩,
      fun he => ht.1.ne' (congrArg Prod.fst he)⟩
  have hc : ContinuousOn F (Ioo 0 x) :=
    (((R.continuous_A.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => (hmap ht).1)).sub
      (S.continuous_A.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => (hmap ht).1))).mul
      (hp.1.comp (continuous_id.prodMk continuous_const).continuousOn hmap)).div
      (continuousOn_const.mul (R.regular.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun t ht => (hmap ht).1)).sqrt)
      (fun t ht => mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
        (Real.sqrt_pos.mpr (R.pos (hmap ht).1 (hmap ht).2)).ne')
  have hbound : ∀ t ∈ Ioc 0 x, |F t| ≤ C := by
    intro t ht
    have hw : (t, y) ∈ quadrant η := ⟨⟨ht.1.le, ht.2.trans hx.2⟩, hy⟩
    have hn : (t, y) ≠ (0, 0) := fun he => ht.1.ne' (congrArg Prod.fst he)
    have hbt : b * t / 2 ≤ R.r (t, y) := by
      have h := radius_half_linear R hw
      nlinarith [mul_nonneg R.a_pos.le hy.1]
    have hmono : R.r (t, y) ≤ R.r z.1 := by
      have h := (R.increment_x hw.1 hx ht.2 hy).1
      have h0 : 0 ≤ (1 - (1 / 50 : ℝ)) * b * (x - t) :=
        mul_nonneg (mul_nonneg (by norm_num) hb.le) (sub_nonneg.mpr ht.2)
      linarith
    exact coefficient_kernel_difference_le hb ht.1.le hd hM (R.pos hw hn) hbt hmono
      (hΔA _ hw) (hpb _ hw)
  have hiF : IntervalIntegrable F volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1]
    have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).1
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => C) volume 0 x)
    apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Real.norm_eq_abs] using hbound t ⟨ht.1, ht.2.le⟩
  have hI : (∫ t in (0 : ℝ)..x, |F t|) ≤ C * x := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := fun t => |F t|) (C := C)
      (fun t ht => by
        rw [uIoc_of_le hx.1] at ht
        simpa only [Real.norm_eq_abs, abs_abs] using hbound t ht)
    have h' := (le_abs_self (∫ t in (0 : ℝ)..x, |F t|)).trans h
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] using h'
  have hrootratio : Real.sqrt (R.r z.1) / Real.sqrt (S.r z.1) ≤ 6 / 5 := by
    apply (div_le_iff₀ hs).2
    have hcomp := radius_comparable R S z.2.1
    have hsq := Real.sq_sqrt (S.nonneg z.2.1)
    have hroot : Real.sqrt (R.r z.1) ≤ (6 / 5) * Real.sqrt (S.r z.1) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    nlinarith
  have hxdiv : x / b ≤ η / m := by
    apply (div_le_div_iff₀ hb hm).2
    nlinarith [mul_le_mul_of_nonneg_right hmb hx.1, mul_le_mul_of_nonneg_left hx.2 hb.le]
  have hD : 0 ≤ M * d * (η / m) := by positivity
  refine ⟨hiF, ?_⟩
  change (∫ t in (0 : ℝ)..x, |F t|) / Real.sqrt (S.r z.1) ≤ _
  calc
    _ ≤ C * x / Real.sqrt (S.r z.1) := div_le_div_of_nonneg_right hI hs.le
    _ = (M * d) * (x / b) * (Real.sqrt (R.r z.1) / Real.sqrt (S.r z.1)) := by dsimp [C]; ring
    _ ≤ (M * d) * (η / m) * (6 / 5) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hxdiv (mul_nonneg hM hd)) hrootratio
        (div_nonneg (Real.sqrt_nonneg _) hs.le) hD
    _ = (6 / 5) * (M * d * (η / m)) := by ring
    _ ≤ 2 * (M * d * (η / m)) := mul_le_mul_of_nonneg_right (by norm_num) hD
    _ = _ := by ring

end CriticalCollapse.AxcLip
