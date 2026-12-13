module

public import CriticalCollapse.Proofs.RrChainA.RegionGeometry
public import CriticalCollapse.Proofs.Rrx294.KernelBounds

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set NCData Rrx294 RrChainA

/-- Source RR-64-B §4.1: the inverse of the actual epsilon matching
curve, in the original negative outgoing coordinate. -/
noncomputable def inverseEpsilonCurve (c Λ eps v : ℝ) : ℝ :=
  -((-v)/curveCoeffEps c Λ eps)^(1/((cEps c eps)^2+2))

/-- Graph node RR-64-B-W (RR-64-B §4.1): the epsilon matching curve
is strictly increasing on the negative u-axis. -/
theorem rr64bW_curveStrictMono {c Λ eps : ℝ} (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) :
    StrictMonoOn (vCurveEps c Λ eps) (Iic 0) := by
  have hK : 0 < curveCoeffEps c Λ eps := by
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  intro x hx y hy hxy
  rw [rrP_curveFormula hc,rrP_curveFormula hc,abs_of_nonpos hx,abs_of_nonpos hy]
  have hpow := Real.rpow_lt_rpow (neg_nonneg.mpr hy)
    (by linarith : -y < -x) (by positivity : (0 : ℝ) < (cEps c eps)^2+2)
  nlinarith [mul_lt_mul_of_pos_left hpow hK]

/-- Graph node RR-64-B-W (RR-64-B §4.1): the source inverse curve is
negative and composes with the actual NCData curve to give v. -/
theorem rr64bW_inverseCurve {c Λ eps v : ℝ} (hΛ : Λ < 0)
    (hc : cEps c eps ≠ 0) (hv : v < 0) :
    inverseEpsilonCurve c Λ eps v < 0 ∧
      vCurveEps c Λ eps (inverseEpsilonCurve c Λ eps v) = v := by
  have hK : 0 < curveCoeffEps c Λ eps := by
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hq : 0 < (cEps c eps)^2+2 := by positivity
  have hz : 0 < (-v)/curveCoeffEps c Λ eps := div_pos (neg_pos.mpr hv) hK
  have hu : inverseEpsilonCurve c Λ eps v < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos hz _)
  refine ⟨hu,?_⟩
  rw [rrP_curveFormula hc,abs_of_neg hu]
  unfold inverseEpsilonCurve
  rw [neg_neg,one_div,Real.rpow_inv_rpow hz.le hq.ne']
  field_simp

/-- Graph node RR-64-B-W, clause (i) (RR-64-B §4.1): the whole
fixed-v segment from a strip point to the epsilon matching curve stays in
the actual first strip, including both endpoints. No analytic predecessor
or derivative bound is needed for this geometric clause. -/
theorem rr64bW_segmentInStrip {c Λ eps uIn uEnd vEnd : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (huEnd : uEnd < 0)
    (hvEnd : vEnd = vCurveEps c Λ eps uEnd)
    {p : ℝ × ℝ} (hp : p ∈ regionIIEps uIn uEnd c Λ eps)
    (hpEnd : p.2 ≤ vEnd) {s : ℝ} (hs : s ∈ Icc p.1 (inverseEpsilonCurve c Λ eps p.2)) :
    (s,p.2) ∈ regionIIEps uIn uEnd c Λ eps ∧ p.2 ≤ vEnd := by
  have hv : p.2 < 0 := hpEnd.trans_lt (hvEnd ▸ vCurveEps_neg c Λ eps uEnd hΛ hc huEnd)
  obtain ⟨huc,hcomp⟩ := rr64bW_inverseCurve hΛ hc hv
  have hmono := rr64bW_curveStrictMono hΛ hc
  have hucEnd : inverseEpsilonCurve c Λ eps p.2 ≤ uEnd := by
    by_contra h
    have ht := hmono huEnd.le huc.le (lt_of_not_ge h)
    rw [hcomp,← hvEnd] at ht
    exact (not_lt_of_ge hpEnd) ht
  have hs0 : s < 0 := hs.2.trans_lt huc
  have hcurve : vCurveEps c Λ eps s ≤ p.2 := by
    rw [← hcomp]
    rcases hs.2.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (hmono hs0.le huc.le hlt).le
  exact ⟨⟨hp.1.trans hs.1,hs.2.trans hucEnd,hcurve,hp.2.2.2⟩,hpEnd⟩

end CriticalCollapse.RrChainC
