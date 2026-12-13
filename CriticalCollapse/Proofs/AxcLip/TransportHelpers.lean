module

public import CriticalCollapse.Proofs.AxcLip.Kernel
public import CriticalCollapse.Proofs.AxcK3.LemmaK

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory Real AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 steps 3-4, L.307-L.318):
K1 implies a uniform horizontal transport bound for a prescribed field bound. -/
theorem transportQ_abs_le {η a b κ Θ M : ℝ} (R : Radius η a b κ)
    {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p)
    (hΘ : 0 ≤ Θ) (hM : 0 ≤ M)
    (hpb : ∀ z ∈ quadrant η, |p z| ≤ M)
    (hΘb : ∀ z ∈ quadrant η, radiusA η R.r z / radiusB η R.r z ≤ Θ)
    (z : Punctured η) : |transportQ η R.r p z| ≤ Θ * M := by
  have hk := (gtAxc_K1Q_of_bounds R z.2.1.1 z.2.1.2 z.2.2 hp
    (fun t ht => hpb (t, z.1.2) ⟨⟨ht.1, ht.2.trans z.2.1.1.2⟩, z.2.1.2⟩)
    (fun t ht => hΘb (t, z.1.2) ⟨⟨ht.1, ht.2.trans z.2.1.1.2⟩, z.2.1.2⟩)).2
  have he : 1 - Real.sqrt (R.r (0, z.1.2) / R.r z.1) ≤ 1 := by
    linarith [Real.sqrt_nonneg (R.r (0, z.1.2) / R.r z.1)]
  calc
    |transportQ η R.r p z| ≤
        Θ * (1 - Real.sqrt (R.r (0, z.1.2) / R.r z.1)) * M := hk
    _ ≤ Θ * 1 * M := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hΘ) hM
    _ = Θ * M := by ring

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 T1, L.313):
the unnormalized transport integral is bounded by Theta M sqrt(r). -/
theorem transportQ_integral_abs_le {η a b κ Θ M : ℝ} (R : Radius η a b κ)
    {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p)
    (hΘ : 0 ≤ Θ) (hM : 0 ≤ M)
    (hpb : ∀ z ∈ quadrant η, |p z| ≤ M)
    (hΘb : ∀ z ∈ quadrant η, radiusA η R.r z / radiusB η R.r z ≤ Θ)
    (z : Punctured η) :
    |∫ t in (0 : ℝ)..z.1.1, radiusA η R.r (t, z.1.2) * p (t, z.1.2) /
      (2 * Real.sqrt (R.r (t, z.1.2)))| ≤ Θ * M * Real.sqrt (R.r z.1) := by
  have h := transportQ_abs_le R hp hΘ hM hpb hΘb z
  have hr := Real.sqrt_pos.mpr (R.pos z.2.1 z.2.2)
  unfold transportQ at h
  rw [abs_div, abs_of_pos hr] at h
  exact (div_le_iff₀ hr).1 h

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.314):
the coefficient-difference integrand has a constant majorant. The bound
uses its sharper t d numerator and monotonicity of the radius along a slice. -/
theorem coefficient_kernel_difference_le {b t d M r R A p : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hr : 0 < r) (hbt : b * t / 2 ≤ r) (hrR : r ≤ R)
    (hA : |A| ≤ t * d) (hp : |p| ≤ M) :
    |A * p / (2 * Real.sqrt r)| ≤ M * d / b * Real.sqrt R := by
  have hs := Real.sqrt_pos.mpr hr
  have hroot := Real.sqrt_le_sqrt hrR
  have hbase : t / (2 * Real.sqrt r) ≤ Real.sqrt R / b := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt r) hb).2
    nlinarith [Real.sq_sqrt hr.le,
      mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg r)]
  have hnum := mul_le_mul hA hp (abs_nonneg p) (mul_nonneg ht hd)
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sqrt r)]
  calc
    |A| * |p| / (2 * Real.sqrt r) ≤ t * d * M / (2 * Real.sqrt r) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = (M * d) * (t / (2 * Real.sqrt r)) := by ring
    _ ≤ (M * d) * (Real.sqrt R / b) :=
      mul_le_mul_of_nonneg_left hbase (mul_nonneg hM hd)
    _ = M * d / b * Real.sqrt R := by ring

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.315):
the inverse-radius part of the kernel difference is controlled by its
relative inverse-square-root bound and a nonnegative source kernel. -/
theorem inverse_kernel_difference_le {A p M r s K : ℝ}
    (hA : 0 ≤ A) (hM : 0 ≤ M) (_hK : 0 ≤ K) (hs : 0 < s)
    (hp : |p| ≤ M)
    (hi : Real.sqrt s * |(Real.sqrt r)⁻¹ - (Real.sqrt s)⁻¹| ≤ K) :
    |A * p / 2 * ((Real.sqrt r)⁻¹ - (Real.sqrt s)⁻¹)| ≤
      K * (A * M / (2 * Real.sqrt s)) := by
  have hroot := Real.sqrt_pos.mpr hs
  have hdiv : |(Real.sqrt r)⁻¹ - (Real.sqrt s)⁻¹| ≤ K / Real.sqrt s :=
    (le_div_iff₀ hroot).2 (by simpa [mul_comm] using hi)
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hA]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    A * |p| / 2 * |(Real.sqrt r)⁻¹ - (Real.sqrt s)⁻¹| ≤
        A * M / 2 * (K / Real.sqrt s) :=
      mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hA)
        (by norm_num)) hdiv (abs_nonneg _) (by positivity)
    _ = K * (A * M / (2 * Real.sqrt s)) := by ring

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.313-L.315):
the exact two-term decomposition of the inner transport-kernel difference. -/
theorem transport_kernel_sub (A B p r s : ℝ) :
    A * p / (2 * Real.sqrt r) - B * p / (2 * Real.sqrt s) =
      (A - B) * p / (2 * Real.sqrt r) +
        B * p / 2 * ((Real.sqrt r)⁻¹ - (Real.sqrt s)⁻¹) := by ring

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.313-L.315):
a constant plus an integrable nonnegative-kernel majorant controls the
difference of two absolutely convergent interval integrals. -/
theorem intervalIntegral_difference_bound {F G H : ℝ → ℝ} {x C K : ℝ}
    (hx : 0 ≤ x) (hF : IntervalIntegrable F volume 0 x)
    (hG : IntervalIntegrable G volume 0 x) (hH : IntervalIntegrable H volume 0 x)
    (hb : ∀ t ∈ Ioo 0 x, |F t - G t| ≤ C + K * H t) :
    |(∫ t in (0 : ℝ)..x, F t) - ∫ t in (0 : ℝ)..x, G t| ≤
      C * x + K * ∫ t in (0 : ℝ)..x, H t := by
  rw [← intervalIntegral.integral_sub hF hG]
  calc
    |∫ t in (0 : ℝ)..x, F t - G t| ≤ ∫ t in (0 : ℝ)..x, |F t - G t| :=
      intervalIntegral.abs_integral_le_integral_abs hx
    _ ≤ ∫ t in (0 : ℝ)..x, (C + K * H t) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hx (hF.sub hG).abs
        (intervalIntegrable_const.add (hH.const_mul K)) hb
    _ = C * x + K * ∫ t in (0 : ℝ)..x, H t := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hH.const_mul K),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      ring

end CriticalCollapse.AxcLip
