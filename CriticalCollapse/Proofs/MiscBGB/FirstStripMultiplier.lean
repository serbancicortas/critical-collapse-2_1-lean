module

public import CriticalCollapse.Proofs.NCData.DifferenceOperators

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set NCData

/-- Graph node IIF-R, source parameter algebra (II-F-CLOSE section
3.1; arXiv v1 L.2644): the exact perturbed/background exponent ratio is
the reciprocal of a positive polynomial in epsilon. -/
theorem iifR_nEps_ratio {n : ℕ} (hn : 1 ≤ n) {eps : ℝ}
    (he : 0 ≤ eps) (he1 : eps ≤ 1) :
    nEps n eps / (n : ℝ) = (1 + (2 * (n : ℝ) - 1) * eps * (2 - eps))⁻¹ := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hncoef : 0 ≤ 2 * (n : ℝ) - 1 := by linarith only [hnR]
  have he2 : 0 ≤ 2 - eps := by linarith only [he1]
  have hn0 : (n : ℝ) ≠ 0 := by linarith only [hnR]
  have hD : 0 < 1 + (2 * (n : ℝ) - 1) * eps * (2 - eps) := by
    have hh : 0 ≤ (2 * (n : ℝ) - 1) * eps * (2 - eps) := by positivity
    linarith only [hh]
  have hden : 2 * (1 - (1 - eps) ^ 2 * (1 - 1 / (2 * (n : ℝ)))) =
      (1 + (2 * (n : ℝ) - 1) * eps * (2 - eps)) / (n : ℝ) := by
    field_simp
    ring
  unfold nEps
  rw [hden]
  field_simp

/-- Graph node IIF-R, source exponent ratio (II-F-CLOSE section 3.1):
the positive exact ratio and its logarithmic error have coefficients
depending only on n, uniformly in epsilon. -/
theorem iifR_nEps_ratio_log {n : ℕ} (hn : 1 ≤ n) {eps : ℝ}
    (he : 0 ≤ eps) (he1 : eps ≤ 1) :
    0 < nEps n eps / (n : ℝ) ∧ nEps n eps / (n : ℝ) ≤ 1 ∧
      |Real.log (nEps n eps / (n : ℝ))| ≤ (4 * (n : ℝ)) * eps := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hncoef : 0 ≤ 2 * (n : ℝ) - 1 := by linarith only [hnR]
  have he2 : 0 ≤ 2 - eps := by linarith only [he1]
  let t := (2 * (n : ℝ) - 1) * eps * (2 - eps)
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hD : 0 < 1 + t := by linarith only [ht]
  have hRatio := iifR_nEps_ratio hn he he1
  change nEps n eps / (n : ℝ) = (1 + t)⁻¹ at hRatio
  rw [hRatio]
  refine ⟨inv_pos.mpr hD, inv_le_one_of_one_le₀ (by linarith only [ht]), ?_⟩
  rw [Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith only [ht]))]
  have hh := Real.log_le_sub_one_of_pos hD
  have hupper : t ≤ (4 * (n : ℝ)) * eps := by
    dsimp only [t]
    have h1 : (2 * (n : ℝ) - 1) * eps * (2 - eps) ≤ (2 * (n : ℝ)) * eps * 2 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (by linarith only [hnR]) he
      · linarith only [he]
      · linarith only [he1]
      · positivity
    nlinarith only [h1]
  linarith only [hh, hupper]

/-- Graph node IIF-R, actual coordinate multiplier (II-F-CLOSE section
3.1): the defined difference operator has a positive multiplier, and
its logarithmic conversion costs only epsilon*(1+log(1/|V|)). No
independent estimate for the chart multiplier is assumed. -/
theorem iifR_vEpsFactor_log {n : ℕ} (hn : 1 ≤ n) {eps V : ℝ}
    (he : 0 ≤ eps) (he1 : eps ≤ 1) (hV : V < 0) (hV1 : |V| ≤ 1) :
    0 < vEpsFactor n eps V ∧
    |Real.log (vEpsFactor n eps V)| ≤
      (4 * (n : ℝ)) * eps * (1 - Real.log |V|) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hncoef : 0 ≤ 2 * (n : ℝ) - 1 := by linarith only [hnR]
  have he2 : 0 ≤ 2 - eps := by linarith only [he1]
  have hW : 0 < |V| := abs_pos.mpr hV.ne
  have hWlog : Real.log |V| ≤ 0 := Real.log_nonpos hW.le hV1
  obtain ⟨hRatio, _, hRatioLog⟩ := iifR_nEps_ratio_log hn he he1
  have hpow : |B0.b0vOfV n V| = |V| ^ (2 * (n : ℝ)) := by
    unfold B0.b0vOfV
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hW _)]
  have hbase : 0 < |B0.b0vOfV n V| := by rw [hpow]; positivity
  have hmu : 0 < vEpsFactor n eps V := by
    unfold vEpsFactor
    exact mul_pos hRatio (Real.rpow_pos_of_pos hbase _)
  refine ⟨hmu, ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by linarith only [hnR]
  have hexp : (1 - 1 / (2 * (n : ℝ))) * eps * (eps - 2) *
      (2 * (n : ℝ)) = (2 * (n : ℝ) - 1) * eps * (eps - 2) := by
    field_simp
  have hid : Real.log (vEpsFactor n eps V) =
      Real.log (nEps n eps / (n : ℝ)) +
        (2 * (n : ℝ) - 1) * eps * (2 - eps) * (-Real.log |V|) := by
    change Real.log ((nEps n eps / (n : ℝ)) *
      |B0.b0vOfV n V| ^ ((1 - 1 / (2 * (n : ℝ))) * eps * (eps - 2))) = _
    rw [Real.log_mul hRatio.ne' (Real.rpow_pos_of_pos hbase _).ne',
      Real.log_rpow hbase, hpow, Real.log_rpow hW]
    nlinarith only [congrArg (fun x : ℝ => x * Real.log |V|) hexp]
  have hneglog : 0 ≤ -Real.log |V| := neg_nonneg.mpr hWlog
  have hT : 0 ≤ (2 * (n : ℝ) - 1) * eps * (2 - eps) * (-Real.log |V|) := by positivity
  have hCoef : (2 * (n : ℝ) - 1) * eps * (2 - eps) ≤ (4 * (n : ℝ)) * eps := by
    have h1 := mul_le_mul_of_nonneg_right (show 2 - eps ≤ 2 by linarith only [he])
      (by positivity : 0 ≤ (2 * (n : ℝ) - 1) * eps)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (n : ℝ) - 1 ≤ 2 * (n : ℝ) by linarith)
      he
    nlinarith only [h1, h2]
  rw [hid]
  have htri := abs_add_le (Real.log (nEps n eps / (n : ℝ)))
    ((2 * (n : ℝ) - 1) * eps * (2 - eps) * (-Real.log |V|))
  rw [abs_of_nonneg hT] at htri
  have hmult := mul_le_mul_of_nonneg_right hCoef (neg_nonneg.mpr hWlog)
  nlinarith only [htri, hRatioLog, hmult]

end CriticalCollapse.MiscBGB
