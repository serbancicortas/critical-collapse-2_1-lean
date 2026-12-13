module

public import CriticalCollapse.Proofs.Phia285.Errors
public import CriticalCollapse.Proofs.Phia285.CurveEstimates

@[expose] public section
namespace CriticalCollapse.Phia285

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic` (arXiv v1 L.1518–1520), helper.
Exact normalization of the curve trace in arXiv v1 L.1519–1520. -/
lemma trace_normalization_identity {S U Y c r vr f e : ℝ} (hS : 0 < S) (hU : 0 < U)
    (hY : 0 < Y) (hc : c ≠ 0) (hr : 0 ≤ r) (hvr : vr ≠ 0) :
    (Real.sqrt r * f / vr) / (2 * Real.sqrt (U / 2)) * (1 + e) =
      c / Real.sqrt (U * Y) *
        (Real.sqrt (2 * r / S) * (f * Real.sqrt (S * Y) / c) * (2 * vr)⁻¹ * (1 + e)) := by
  rw [Real.sqrt_div hU.le, Real.sqrt_mul hU.le, Real.sqrt_mul hS.le,
    Real.sqrt_div (by positivity : 0 ≤ 2 * r), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic` (arXiv v1 L.1518–1520), helper.
Exact normalization for the second displayed equality in arXiv v1 L.1519. -/
lemma trace_radius_identity {S U r vr f e : ℝ} (hS : 0 < S) (hU : 0 < U)
    (hr : 0 ≤ r) (hvr : vr ≠ 0) :
    (Real.sqrt r * f / vr) / (2 * Real.sqrt (U / 2)) * (1 + e) =
      f * Real.sqrt (S / U) * (Real.sqrt (2 * r / S) * (2 * vr)⁻¹ * (1 + e)) := by
  rw [Real.sqrt_div hU.le, Real.sqrt_div hS.le,
    Real.sqrt_div (by positivity : 0 ≤ 2 * r), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic` (arXiv v1 L.1518–1520), helper.
The three curve-data errors combine multiplicatively as in arXiv v1 L.1519–1520.
The hypotheses are exactly the numerical forms of `r on C`, `dv r on C`,
`dv phi on C`, and the matching-curve equation. -/
lemma curve_normalization_errors {S Y K q c A r vr f : ℝ}
    (hS : 0 < S) (hS1 : S ≤ 1) (hK : 0 < K) (hq : 3 / 4 ≤ q) (hq1 : q < 1)
    (hc : c ≠ 0) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hY : Y = K * S ^ (q + 2))
    (hsmall : 2 * A * S ^ (2 - q * (q + 1)) ≤ 1 / 2)
    (hf : |f - c / (Y + Real.sqrt (S * Y))| ≤ A * S ^ (1 - q * (q + 1)))
    (hradius : |r - (S - Y) / 2| ≤ A * S ^ 3)
    (hvr : |vr - 1 / 2| ≤ A * S ^ (2 - q * (q + 1))) :
    let R := K + 2 * A
    let F := Real.sqrt K + A * Real.sqrt K / |c|
    let B := R + F + R * F
    let T := R + 4 * A + R * (4 * A)
    let L := B + 4 * A + B * (4 * A)
    0 < vr ∧
    |Real.sqrt (2 * r / S) * (2 * vr)⁻¹ - 1| ≤ T * S ^ (2 - q * (q + 1)) ∧
    |Real.sqrt (2 * r / S) * (f * Real.sqrt (S * Y) / c) * (2 * vr)⁻¹ - 1| ≤
      L * S ^ (2 - q * (q + 1)) := by
  intro R F B T L
  have hcabs : 0 < |c| := abs_pos.mpr hc
  have hβ : 0 ≤ 2 - q * (q + 1) := by nlinarith
  have hh0 : 0 ≤ S ^ (2 - q * (q + 1)) := Real.rpow_nonneg hS.le _
  have hh1 : S ^ (2 - q * (q + 1)) ≤ 1 := Real.rpow_le_one hS.le hS1 hβ
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hra := curve_radius_relative hS hS1 hK hq hq1 hA hY hradius
  have hroot := sqrt_relative_error (by positivity : 0 ≤ 2 * r / S) hR hh0 hra
  have hphi := curve_phi_relative hS hS1 hK hq hq1 hc hA hY hf
  have hdr : |2 * vr - 1| ≤ (2 * A) * S ^ (2 - q * (q + 1)) := by
    calc
      |2 * vr - 1| = |2 * (vr - 1 / 2)| := by congr 1; ring
      _ = 2 * |vr - 1 / 2| := by rw [abs_mul]; norm_num
      _ ≤ 2 * (A * S ^ (2 - q * (q + 1))) := mul_le_mul_of_nonneg_left hvr (by norm_num)
      _ = _ := by ring
  obtain ⟨hvrpos, hinv⟩ := inv_relative_error (by positivity : 0 ≤ 2 * A) hh0 hdr hsmall
  have hinv' : |(2 * vr)⁻¹ - 1| ≤ (4 * A) * S ^ (2 - q * (q + 1)) := by
    convert hinv using 1; ring
  refine ⟨by linarith, ?_, ?_⟩
  · exact mul_relative_error hR (by positivity) hh0 hh1 hroot hinv'
  · have hprod := mul_relative_error hR hF hh0 hh1 hroot hphi
    exact mul_relative_error hB (by positivity) hh0 hh1 hprod hinv'

end CriticalCollapse.Phia285
