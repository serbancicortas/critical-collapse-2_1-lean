module

public import CriticalCollapse.Proofs.RrChainA.AnomalyAbsorption

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Topology NCData Elem Rrx294

/-- Graph node RR-F1-L1, sharpness ( C1):
for every positive b, epsilon times the inverse b-power of the source
cutoff tends to infinity. This uses the actual u_epsilon choice, rather
than an independent exponentially small parameter. -/
theorem rrF1L1_inverseCutoffGrowth {b : ℝ} (hb : 0 < b) :
    Tendsto (fun eps : ℝ => eps*|uEps eps|^(-b)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ tendsto_inv_nhdsGT_zero
  filter_upwards [rrP_cutoffPower_sq hb,self_mem_nhdsWithin] with eps hpow heps
  have he : 0 < eps := heps
  have hT : 0 < |uEps eps| := abs_pos.mpr (uEps_neg he).ne
  rw [Real.rpow_neg hT.le]
  apply (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hT b)).2
  have hh := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr he.le)
  have hid : eps⁻¹*eps^2 = eps := by field_simp
  exact hh.trans_eq hid

/-- Graph node RR-F1-L1, sharpness ( C1):
at the actual separating-curve endpoint the geometric anomaly/target
factor has a uniform lower bound with exponent 7/8, independent of the
background cone. This is the source square-root ratio, not a lapse bound. -/
theorem rrF1L1_endpointRatioLower {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ k > 0, ∀ c eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ 1/16 →
      k*|uEps eps|^(-(7/8 : ℝ)) ≤
        (|uEps eps|/|epsilonSeam c Λ eps|)^(1/2 : ℝ) := by
  obtain ⟨Klo,_hKlo,Khi,hKhi,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  refine ⟨Khi^(-(1/2 : ℝ)),Real.rpow_pos_of_pos hKhi _,?_⟩
  intro c eps hc he0 he1
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hsh := rrP_parameterShifts hc0 hc1 he0.le he1
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hsh.2.2.2.1])
  have hK := rrP_curveCoefficient_pos (c := c) (eps := eps) hΛ
  have hT : 0 < |uEps eps| := abs_pos.mpr (uEps_neg he0).ne
  have hT1 : |uEps eps| ≤ 1 := by
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (one_div_pos.mpr he0).le)
  have hew : (|uEps eps|/|epsilonSeam c Λ eps|)^(1/2 : ℝ) =
      (curveCoeffEps c Λ eps)^(-(1/2 : ℝ))*
        |uEps eps|^(-((cEps c eps)^2+1)/2) := by
    have hcurve : |epsilonSeam c Λ eps| =
        curveCoeffEps c Λ eps*|uEps eps|^((cEps c eps)^2+2) := by
      rw [epsilonSeam,rrP_curveFormula hce,abs_neg,abs_of_pos (by positivity)]
    rw [hcurve,Real.div_rpow hT.le (by positivity),
      Real.mul_rpow hK.le (Real.rpow_nonneg hT.le _),← Real.rpow_mul hT.le]
    rw [div_eq_mul_inv,mul_inv_rev,← Real.rpow_neg hT.le,
      ← Real.rpow_neg hK.le]
    calc
      _ = (curveCoeffEps c Λ eps)^(-(1/2 : ℝ))*
          (|uEps eps|^(1/2 : ℝ)*|uEps eps|^(-(((cEps c eps)^2+2)*(1/2 : ℝ)))) := by ring
      _ = _ := by rw [← Real.rpow_add hT]; congr 2; ring
  rw [hew]
  apply mul_le_mul _ _ (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hK.le _)
  · exact Real.rpow_le_rpow_of_nonpos hK (HK c eps hc he0.le he1).2 (by norm_num)
  · apply Real.rpow_le_rpow_of_exponent_ge hT hT1
    linarith only [hsh.2.2.2.1]

/-- Graph node RR-F1-L1, sharpness ( C1):
the anomaly/target geometric ratio becomes larger than any prescribed
constant uniformly over the source c parameters, at their actual curve
endpoints. No background field, derivative estimate or family is assumed. -/
theorem rrF1L1_endpointRatioUnbounded {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (M : ℝ) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ c : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      M < eps*(|uEps eps|/|epsilonSeam c Λ eps|)^(1/2 : ℝ) := by
  obtain ⟨k,hk,HK⟩ := rrF1L1_endpointRatioLower hn hΛ
  have hg := (rrF1L1_inverseCutoffGrowth (by norm_num : (0 : ℝ) < 7/8)).const_mul_atTop hk
  have hev := (tendsto_atTop.1 hg (M+1))
  filter_upwards [hev,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/16))] with eps hM heps he1
  intro c hc
  have he : 0 < eps := heps
  have hlo := mul_le_mul_of_nonneg_left (HK c eps hc he he1.le) he.le
  have hm : M < k*(eps*|uEps eps|^(-(7/8 : ℝ))) := by linarith only [hM]
  exact hm.trans_le (by nlinarith only [hlo])

end CriticalCollapse.RrChainA
