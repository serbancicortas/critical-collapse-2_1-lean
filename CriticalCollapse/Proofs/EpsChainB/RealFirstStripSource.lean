module

public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripGeometry
public import CriticalCollapse.Proofs.NCData.Regions

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE section 3.1 (T1): in the literal source power coordinate the
perturbed matching curve is exactly -K_epsilon|u|^(2-alpha_epsilon),
with K_epsilon the positive physical curve coefficient raised to
1-c_epsilon squared. This is valid for real n_epsilon. -/
theorem firstStripPower_matchingCurve {c Λ eps : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (u : ℝ) :
    negativePowerChart (1-(cEps c eps)^2) (vCurveEps c Λ eps u) =
      -((curveCoeffEps c Λ eps)^(1-(cEps c eps)^2)*|u|^(2-alphaEps c eps)) := by
  have hK : 0 < curveCoeffEps c Λ eps := by
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hratio : 1+alphaEps c eps/(cEps c eps)^2 = (cEps c eps)^2+2 := by
    unfold alphaEps
    field_simp [pow_ne_zero 2 hc]
    ring
  have hv : vCurveEps c Λ eps u = -(curveCoeffEps c Λ eps*|u|^((cEps c eps)^2+2)) := by
    unfold vCurveEps curveCoeffEps
    rw [hratio]
    ring
  simp only [negativePowerChart,hv,neg_neg]
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _)]
  congr 3
  unfold alphaEps
  ring

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
source L.2561 and RR64B-CLOSE section 3.1 (T1): the image of the actual
physical first strip under V^epsilon is precisely the closed real-power
strip used by the real-parameter estimates. All endpoint and inverse
conditions are proved, rather than imposed as a chart-image premise. -/
theorem firstStripPower_eq_realFirstStrip {c Λ eps uIn uE : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0)
    (ha : (cEps c eps)^2 < 1) (huE : uE < 0) :
    (fun q : ℝ × ℝ => (q.1,negativePowerChart (1-(cEps c eps)^2) q.2)) ''
      {q : ℝ × ℝ | q ∈ regionIIEps uIn uE c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps uE} =
      {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
        -((curveCoeffEps c Λ eps)^(1-(cEps c eps)^2)*|q.1|^(2-alphaEps c eps)) ≤ q.2 ∧
        q.2 ≤ -((curveCoeffEps c Λ eps)^(1-(cEps c eps)^2)*|uE|^(2-alphaEps c eps))} := by
  let p := 1-(cEps c eps)^2
  have hp : 0 < p := sub_pos.mpr ha
  have hm := (negativePowerChart_diffeomorphism hp 1).strictMonoOn
  have hce : vCurveEps c Λ eps uE < 0 := vCurveEps_neg c Λ eps uE hΛ hc huE
  have hcurve (u : ℝ) := firstStripPower_matchingCurve hΛ hc u
  ext q
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hu : z.1 < 0 := hz.1.2.1.trans_lt huE
    have hv : z.2 < 0 := hz.2.trans_lt hce
    have hcu : vCurveEps c Λ eps z.1 < 0 := vCurveEps_neg c Λ eps z.1 hΛ hc hu
    refine ⟨hz.1.1,hz.1.2.1,?_,?_⟩
    · rw [← hcurve z.1]
      exact hm.monotoneOn hcu hv hz.1.2.2.1
    · rw [← hcurve uE]
      exact hm.monotoneOn hv hce hz.2
  · intro hq
    have hu : q.1 < 0 := hq.2.1.trans_lt huE
    have hcu : vCurveEps c Λ eps q.1 < 0 := vCurveEps_neg c Λ eps q.1 hΛ hc hu
    have hqV : q.2 < 0 := by
      have hh : negativePowerChart p (vCurveEps c Λ eps uE) < 0 :=
        neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hce) _)
      rw [hcurve uE] at hh
      exact hq.2.2.2.trans_lt hh
    let v := negativePowerChart p⁻¹ q.2
    have hv : v < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hqV) _)
    have hinv : negativePowerChart p v = q.2 := by
      simpa only [inv_inv] using negativePowerChart_inverse (inv_ne_zero hp.ne') hqV
    have hlow : vCurveEps c Λ eps q.1 ≤ v := by
      apply (hm.le_iff_le hcu hv).mp
      rw [hinv,hcurve q.1]
      exact hq.2.2.1
    have hhigh : v ≤ vCurveEps c Λ eps uE := by
      apply (hm.le_iff_le hv hce).mp
      rw [hinv,hcurve uE]
      exact hq.2.2.2
    refine ⟨(q.1,v),⟨⟨hq.1,hq.2.1,hlow,hv.le⟩,hhigh⟩,?_⟩
    exact Prod.ext rfl hinv

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE sections 3.1 and 4.5: the actual power-chart curve coefficient
has a positive upper bound depending only on Lambda throughout the
admissible real-parameter range. It is independent of epsilon and of
both cone endpoints. -/
theorem firstStripPower_coefficient_uniform {c Λ eps : ℝ}
    (hΛ : Λ < 0) (ha : 3/4 ≤ (cEps c eps)^2) (ha1 : (cEps c eps)^2 < 1) :
    0 < (curveCoeffEps c Λ eps)^(1-(cEps c eps)^2) ∧
      (curveCoeffEps c Λ eps)^(1-(cEps c eps)^2) ≤ max 1 (|Λ|^2) := by
  let a := (cEps c eps)^2
  have ha0 : 0 < a := by dsimp [a]; linarith
  have hK : 0 < curveCoeffEps c Λ eps := by
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hp0 : 0 ≤ 1/a := by positivity
  have hp2 : 1/a ≤ 2 := (div_le_iff₀ ha0).mpr (by dsimp [a]; linarith)
  have hLam : |Λ|^(1/a) ≤ max 1 (|Λ|^2) := by
    by_cases hsmall : |Λ| ≤ 1
    · exact (Real.rpow_le_one (abs_nonneg _) hsmall hp0).trans (le_max_left _ _)
    · have hlarge : 1 ≤ |Λ| := le_of_not_ge hsmall
      have hh := Real.rpow_le_rpow_of_exponent_le hlarge hp2
      rw [Real.rpow_two] at hh
      exact hh.trans (le_max_right _ _)
  have hz : zEps c eps ≤ 0 := by
    unfold zEps
    have hh : 0 ≤ 1/(2*(cEps c eps)^2) := by positivity
    linarith
  have hfour : (4:ℝ)^(zEps c eps) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hz
  have hKbound : curveCoeffEps c Λ eps ≤ max 1 (|Λ|^2) := by
    have hh := mul_le_mul_of_nonneg_right hfour
      (Real.rpow_nonneg (abs_nonneg Λ) (1/a))
    rw [one_mul] at hh
    exact hh.trans hLam
  refine ⟨Real.rpow_pos_of_pos hK _,?_⟩
  by_cases hsmall : curveCoeffEps c Λ eps ≤ 1
  · exact (Real.rpow_le_one hK.le hsmall (sub_nonneg.mpr ha1.le)).trans (le_max_left _ _)
  · exact (Real.rpow_le_self_of_one_le (le_of_not_ge hsmall)
      (by nlinarith [sq_nonneg (cEps c eps)] : 1-(cEps c eps)^2 ≤ 1)).trans hKbound

end CriticalCollapse.EpsChainB
