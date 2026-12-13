module

public import CriticalCollapse.Proofs.Rii295.ScalarApprox

@[expose] public section
namespace CriticalCollapse.Phia285

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic` (arXiv v1 L.1518–1520), helper.
Power comparison on the source matching curve (arXiv v1 L.1360 and L.1460–1461).
Here `S = |u_𝒞(v)|`, `Y = |v|`, `K = 4^z |Λ|^(1/c²)`, and `q = c²`. -/
lemma curve_sqrt_ratio {S Y K q : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) (hK : 0 < K)
    (hq : 3 / 4 ≤ q) (hq1 : q < 1) (hY : Y = K * S ^ (q + 2)) :
    Real.sqrt (Y / S) ≤ Real.sqrt K * S ^ (2 - q * (q + 1)) ∧
    Real.sqrt (Y / S) ≤ Real.sqrt K ∧
    Real.sqrt (S * Y) = S * Real.sqrt (Y / S) := by
  have hYpos : 0 < Y := by rw [hY]; positivity
  have he : 2 - q * (q + 1) ≤ (q + 1) / 2 := by nlinarith
  have he0 : 0 ≤ (q + 1) / 2 := by linarith
  have hrew : Y / S = K * S ^ (q + 1) := by
    rw [hY, show q + 2 = (q + 1) + 1 by ring, Real.rpow_add hS, Real.rpow_one]
    field_simp
  have hsqrt : Real.sqrt (Y / S) = Real.sqrt K * S ^ ((q + 1) / 2) := by
    rw [hrew, Real.sqrt_mul hK.le]
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hS.le]
    congr 2
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hsqrt]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hS hS1 he)
      (Real.sqrt_nonneg _)
  · rw [hsqrt]
    simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_one hS.le hS1 he0)
      (Real.sqrt_nonneg K)
  · apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ S * Real.sqrt (Y / S))).1
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    field_simp

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic` (arXiv v1 L.1518–1520), helper.
Normalized curve scalar derivative estimate from `dv phi on C`
(arXiv v1 L.1366 and L.1461); its conclusion is a relative error at the source scale. -/
lemma curve_phi_relative {S Y K q c A f : ℝ} (hS : 0 < S) (hS1 : S ≤ 1)
    (hK : 0 < K) (hq : 3 / 4 ≤ q) (hq1 : q < 1) (hc : c ≠ 0) (hA : 0 ≤ A)
    (hY : Y = K * S ^ (q + 2))
    (hf : |f - c / (Y + Real.sqrt (S * Y))| ≤ A * S ^ (1 - q * (q + 1))) :
    |f * Real.sqrt (S * Y) / c - 1| ≤
      (Real.sqrt K + A * Real.sqrt K / |c|) * S ^ (2 - q * (q + 1)) := by
  have hcabs : 0 < |c| := abs_pos.mpr hc
  obtain ⟨hsmall, hbound, hsqrt⟩ := curve_sqrt_ratio hS hS1 hK hq hq1 hY
  have hYpos : 0 < Y := by rw [hY]; positivity
  have hZpos : 0 < Real.sqrt (S * Y) := Real.sqrt_pos.2 (mul_pos hS hYpos)
  have hratio : Y / Real.sqrt (S * Y) = Real.sqrt (Y / S) := by
    have hsq := Real.sq_sqrt (div_nonneg hYpos.le hS.le)
    rw [hsqrt]
    apply (div_eq_iff (mul_pos hS (Real.sqrt_pos.2 (div_pos hYpos hS))).ne').2
    calc
      Y = S * (Y / S) := by field_simp
      _ = S * (Real.sqrt (Y / S)) ^ 2 := by rw [hsq]
      _ = Real.sqrt (Y / S) * (S * Real.sqrt (Y / S)) := by ring
  have hg : |c / (Y + Real.sqrt (S * Y)) * Real.sqrt (S * Y) / c - 1| ≤
      Real.sqrt (Y / S) := by
    have hident : c / (Y + Real.sqrt (S * Y)) * Real.sqrt (S * Y) / c - 1 =
        -(Y / (Y + Real.sqrt (S * Y))) := by field_simp; ring
    rw [hident, abs_neg, abs_of_pos (div_pos hYpos (by positivity))]
    rw [← hratio]
    exact div_le_div_of_nonneg_left hYpos.le hZpos (by linarith)
  have herr : |(f - c / (Y + Real.sqrt (S * Y))) * Real.sqrt (S * Y) / c| ≤
      (A * Real.sqrt K / |c|) * S ^ (2 - q * (q + 1)) := by
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      |f - c / (Y + Real.sqrt (S * Y))| * Real.sqrt (S * Y) / |c| ≤
          (A * S ^ (1 - q * (q + 1))) * Real.sqrt (S * Y) / |c| := by gcongr
      _ = A / |c| * S ^ (2 - q * (q + 1)) * Real.sqrt (Y / S) := by
        rw [hsqrt, show 2 - q * (q + 1) = (1 - q * (q + 1)) + 1 by ring,
          Real.rpow_add hS, Real.rpow_one]
        ring
      _ ≤ A / |c| * S ^ (2 - q * (q + 1)) * Real.sqrt K := by gcongr
      _ = (A * Real.sqrt K / |c|) * S ^ (2 - q * (q + 1)) := by ring
  have hident : f * Real.sqrt (S * Y) / c - 1 =
      (f - c / (Y + Real.sqrt (S * Y))) * Real.sqrt (S * Y) / c +
        (c / (Y + Real.sqrt (S * Y)) * Real.sqrt (S * Y) / c - 1) := by ring
  rw [hident]
  calc
    _ ≤ |(f - c / (Y + Real.sqrt (S * Y))) * Real.sqrt (S * Y) / c| +
        |c / (Y + Real.sqrt (S * Y)) * Real.sqrt (S * Y) / c - 1| := abs_add_le _ _
    _ ≤ (A * Real.sqrt K / |c|) * S ^ (2 - q * (q + 1)) +
        Real.sqrt K * S ^ (2 - q * (q + 1)) := add_le_add herr (hg.trans hsmall)
    _ = _ := by ring

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic` (arXiv v1 L.1518–1520), helper.
Normalized curve radius estimate from `r on C` (arXiv v1 L.1368 and L.1460). -/
lemma curve_radius_relative {S Y K q A r : ℝ} (hS : 0 < S) (hS1 : S ≤ 1)
    (hK : 0 < K) (hq : 3 / 4 ≤ q) (hq1 : q < 1) (hA : 0 ≤ A)
    (hY : Y = K * S ^ (q + 2)) (hr : |r - (S - Y) / 2| ≤ A * S ^ 3) :
    |2 * r / S - 1| ≤ (K + 2 * A) * S ^ (2 - q * (q + 1)) := by
  have he : 2 - q * (q + 1) ≤ q + 1 := by nlinarith
  have he2 : 2 - q * (q + 1) ≤ 2 := by nlinarith
  have hYS : Y / S ≤ K * S ^ (2 - q * (q + 1)) := by
    calc
      Y / S = K * S ^ (q + 1) := by
        rw [hY, show q + 2 = (q + 1) + 1 by ring, Real.rpow_add hS, Real.rpow_one]
        field_simp
      _ ≤ K * S ^ (2 - q * (q + 1)) := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hS hS1 he) hK.le
  have hYpos : 0 < Y := by rw [hY]; positivity
  have hid : 2 * r / S - 1 = 2 * (r - (S - Y) / 2) / S - Y / S := by field_simp; ring
  rw [hid]
  calc
    _ ≤ |2 * (r - (S - Y) / 2) / S| + |Y / S| := by simpa using abs_sub_le (2 * (r - (S - Y) / 2) / S) 0 (Y / S)
    _ = 2 * |r - (S - Y) / 2| / S + Y / S := by
      rw [abs_div, abs_mul, abs_of_pos hS, abs_of_pos (div_pos hYpos hS)]; norm_num
    _ ≤ 2 * (A * S ^ 3) / S + K * S ^ (2 - q * (q + 1)) := by gcongr
    _ = 2 * A * S ^ (2 : ℝ) + K * S ^ (2 - q * (q + 1)) := by rw [Real.rpow_two]; field_simp
    _ ≤ 2 * A * S ^ (2 - q * (q + 1)) + K * S ^ (2 - q * (q + 1)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hS hS1 he2) (by positivity)) le_rfl
    _ = _ := by ring

end CriticalCollapse.Phia285
