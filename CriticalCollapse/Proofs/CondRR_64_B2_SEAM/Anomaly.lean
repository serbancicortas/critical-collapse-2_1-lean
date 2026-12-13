module

public import CriticalCollapse.Proofs.Skel.RR_64_B2_SEAM
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.RrChainC.MatchingConePowerAnomaly

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem GammaCe NCData RrChainA RrChainB RrChainC Rrx294

set_option autoImplicit false

/-- The clipped anomaly in the seam skeleton has zero first jet on both
sides whenever it is C¹ on the full chart interval. -/
theorem rr64b2Seam_clippedAnomalyFirstJets {H₀ : ℝ → ℝ} {z σ Vend : ℝ}
    (hz : z < σ) (hVend : σ < Vend) :
    let H := fun W => if σ < W then H₀ W else H₀ σ
    ContDiffOn ℝ 1 H (Icc z Vend) →
    derivWithin H (Icc z σ) σ = 0 ∧ derivWithin H (Icc σ Vend) σ = 0 ∧
    iteratedDerivWithin 2 H (Icc z σ) σ = 0 := by
  intro H hH
  have hLeft : EqOn H (fun _ => H₀ σ) (Icc z σ) :=
    fun _ hW => ite_eq_right (not_lt_of_ge hW.2)
  have hσL : σ ∈ Icc z σ := ⟨hz.le, le_rfl⟩
  have h₁L : derivWithin H (Icc z σ) σ = 0 := by
    rw [derivWithin_congr hLeft (hLeft hσL), derivWithin_fun_const, Pi.zero_apply]
  have h₁ : DifferentiableWithinAt ℝ H (Icc z Vend) σ :=
    hH.differentiableOn (by norm_num) σ ⟨hz.le, hVend.le⟩
  have hEqL := derivWithin_subset (Icc_subset_Icc_right hVend.le)
    (uniqueDiffOn_Icc hz _ hσL) h₁
  have hEqR := derivWithin_subset (Icc_subset_Icc_left hz.le)
    (uniqueDiffOn_Icc hVend _ ⟨le_rfl, hVend.le⟩) h₁
  refine ⟨h₁L, hEqR.trans (hEqL.symm.trans h₁L), ?_⟩
  rw [iteratedDerivWithin_congr hLeft hσL, iteratedDerivWithin_const]
  norm_num

/-- The numerical anomaly coefficient in the seam skeleton carries the
factor `eps * |t|^(2 * (cEps c eps)^2)` uniformly in the perturbation. -/
theorem rr64b2Seam_anomalyCoefficientBound {n : ℕ} {Λ c eps : ℝ}
    (hn : 4 ≤ n) (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)))
    (he : eps ∈ Icc (0:ℝ) (1/16)) (t : ℝ) :
    let d := cEps c eps
    let m := 1/(2*(1-d^2))
    let σ := firstStripPowerV c eps t
    0 ≤ (2*m*|σ|^(2*m-1))^2*(eps*(2-eps)*|Λ|/2) ∧
    (2*m*|σ|^(2*m-1))^2*(eps*(2-eps)*|Λ|/2) ≤
      ((2*(n:ℝ))^2*|Λ|)*eps*|t|^(2*d^2) := by
  intro d m σ
  obtain ⟨hcLow, hcHigh⟩ := rrP_sourceParameterBounds hn hc
  have hdle : d^2 ≤ c^2 := (rrP_parameterShifts hcLow hcHigh he.1 he.2).2.2.2.2.1
  have hdlt : d^2 < 1 := hdle.trans_lt hcHigh
  have hb : 0 < 2*(1-d^2) := by linarith
  have hm : 0 < m := one_div_pos.mpr hb
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcIdentity : 2*(n:ℝ)*(1-c^2) = 1 := by
    rw [hc]
    field_simp
    ring
  have hmle : m ≤ (n:ℝ) := by
    apply (div_le_iff₀ hb).2
    have hle := mul_le_mul_of_nonneg_left (sub_le_sub_left hdle 1) hnpos.le
    linarith only [hle, hcIdentity]
  have hPower : |σ|^(2*m-1) = |t|^(d^2) := rr64bW_powerChartWeight hdlt
  have hε : eps*(2-eps)*|Λ|/2 ≤ eps*|Λ| := by
    have h₂ : (2-eps)/2 ≤ 1 := by linarith only [he.1]
    calc
      _ = ((2-eps)/2)*(eps*|Λ|) := by ring
      _ ≤ 1*(eps*|Λ|) := mul_le_mul_of_nonneg_right h₂ (by positivity [he.1])
      _ = _ := one_mul _
  have hε0 : 0 ≤ eps*(2-eps)*|Λ|/2 := by
    have : 0 ≤ 2-eps := by linarith only [he.2]
    positivity [he.1]
  refine ⟨mul_nonneg (sq_nonneg _) hε0, (mul_le_mul_of_nonneg_left hε (sq_nonneg _)).trans ?_⟩
  rw [hPower, mul_pow, ← Real.rpow_mul_natCast (abs_nonneg t)]
  have hN : (2*m)^2 ≤ (2*(n:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hmle]) _
  calc
    _ ≤ ((2*(n:ℝ))^2*|t|^(d^2*(2:ℕ)))*(eps*|Λ|) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (by positivity))
        (by positivity [he.1])
    _ = _ := by push_cast; ring_nf

/-- On the chart of the seam skeleton, the first jets vanish and the
second anomaly jump is the physical third radius jet times the exact
power-chart factor. The normalization uses the supplied cone datum. -/
theorem rr64b2Seam_anomalyJetsOnSource {n : ℕ} {Λ c eps z : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)))
    (he : eps ∈ Ioc (0:ℝ) (1/16))
    (source : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (hz : z < firstStripPowerV c eps (uEps eps)) :
    let t := uEps eps
    let m := 1/(2*(1-(cEps c eps)^2))
    let σ := firstStripPowerV c eps t
    let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
    let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
    let H := fun W => if σ < W then H₀ (outgoingPowerInverse m W)
      else H₀ (outgoingPowerInverse m σ)
    let d₃ := (partialV source.domain)^[3] source.radius (t,t)
    ContDiffOn ℝ 1 H (Icc z Vend) →
    H σ = 0 ∧ ContDiffOn ℝ 3 H (Icc σ Vend) ∧
    derivWithin H (Icc z σ) σ = 0 ∧ derivWithin H (Icc σ Vend) σ = 0 ∧
    iteratedDerivWithin 2 H (Icc σ Vend) σ - iteratedDerivWithin 2 H (Icc z σ) σ =
      (2*m*|σ|^(2*m-1))^2*(eps*(2-eps)*(2*d₃)) := by
  intro t m σ Vend H₀ H d₃ hH
  obtain ⟨hcLow, hcHigh⟩ := rrP_sourceParameterBounds hn hc
  have hparam := rrP_parameterShifts hcLow hcHigh he.1.le he.2
  have hdlt : (cEps c eps)^2 < 1 := hparam.2.2.2.2.1.trans_lt hcHigh
  have hdne : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hparam.2.2.2.1])
  have hm : 0 < m := one_div_pos.mpr (by linarith)
  have ht : t < 0 := uEps_neg he.1
  have hEnd : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps t hΛ hdne ht
  have hσVend : σ < Vend := by
    change -|t|^(1/(2*m)) < -|epsilonSeam c Λ eps|^(1/(2*m))
    apply neg_lt_neg
    rw [abs_of_neg ht, abs_of_neg hEnd]
    exact Real.rpow_lt_rpow (neg_nonneg.mpr hEnd.le) (neg_lt_neg source.hab) (by positivity)
  have hσneg : σ < 0 := by
    change -|t|^(1/(2*m)) < 0
    exact neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _)
  have hinv : outgoingPowerInverse m σ = t := rrF1ChDef_powerInverse_left hm ht
  have hHσ : H σ = 0 := by
    change (if σ < σ then H₀ (outgoingPowerInverse m σ) else H₀ (outgoingPowerInverse m σ)) = 0
    rw [ite_self, hinv]
    exact r63b1_anomalyVertex eps source.dRadius_vertex
  obtain ⟨hL, hR, h₂L⟩ := rr64b2Seam_clippedAnomalyFirstJets hz hσVend hH
  obtain ⟨hSmooth, hJets⟩ := rrF1T2_matchingConePowerAnomaly source hEnd hm
  have hAt := hJets σ ⟨le_rfl, hσVend.le⟩
  change ContDiffOn ℝ 3 H (Icc σ Vend) at hSmooth
  let d₂ := partialV source.domain (partialV source.domain source.radius) (t,t)
  let K := 2*m*(-σ)^(2*m-1)
  have hK : 0 < K := mul_pos (mul_pos (by norm_num) hm)
    (Real.rpow_pos_of_pos (neg_pos.mpr hσneg) _)
  have hRadiusVertex : partialV source.domain source.radius (t,t) = 1/2 := source.dRadius_vertex
  let v := outgoingPowerInverse m σ
  let R₁ := fun x => partialV source.domain source.radius (t,x)
  let R₂ := fun x => partialV source.domain (partialV source.domain source.radius) (t,x)
  let R₃ := fun x => (partialV source.domain)^[3] source.radius (t,x)
  have hR₁ : R₁ t = 1/2 := hRadiusVertex
  have hFirst : derivWithin H (Icc σ Vend) σ = K * (eps*(2-eps)*(d₂/(1/2))) := by
    have h := hAt.1
    change derivWithin H (Icc σ Vend) σ = K * (eps*(2-eps)*(R₂ v/R₁ v)) at h
    rw [show v = t from hinv, hR₁] at h
    exact h
  have hd₂ : d₂ = 0 := by
    rw [hR] at hFirst
    have he₂ : 0 < 2-eps := by linarith only [he.2]
    have hNonzero : K * (eps*(2-eps)) ≠ 0 := (mul_pos hK (mul_pos he.1 he₂)).ne'
    have hMul : (K * (eps*(2-eps))) * (d₂/(1/2)) = 0 := by
      rw [mul_assoc, ← hFirst]
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hMul).resolve_left hNonzero)).resolve_right (by norm_num)
  refine ⟨hHσ, hSmooth, hL, hR, ?_⟩
  rw [h₂L, sub_zero, abs_of_neg hσneg]
  change iteratedDerivWithin 2 H (Icc σ Vend) σ = K^2*(eps*(2-eps)*(2*d₃))
  have hSecond : iteratedDerivWithin 2 H (Icc σ Vend) σ =
      -(2*m)*(2*m-1)*(-σ)^(2*m-2)*(eps*(2-eps)*(d₂/(1/2))) +
      K^2*(eps*(2-eps)*(d₃/(1/2)-(d₂/(1/2))^2)) := by
    have h := hAt.2.1
    change iteratedDerivWithin 2 H (Icc σ Vend) σ =
      -(2*m)*(2*m-1)*(-σ)^(2*m-2)*(eps*(2-eps)*(R₂ v/R₁ v)) +
      K^2*(eps*(2-eps)*(R₃ v/R₁ v-(R₂ v/R₁ v)^2)) at h
    rw [show v = t from hinv, hR₁] at h
    exact h
  rw [hSecond, hd₂]
  ring

end CriticalCollapse.Cond
