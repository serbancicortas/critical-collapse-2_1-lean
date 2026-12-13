module

public import CriticalCollapse.Proofs.RrChainB.WeightGeometry

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 section 2.4): the curve
barrier controls the cubic coefficient with any exponent x between c^2
and one. This includes the theta loss in the full RR-63-C radius jets.
The constant precedes x, theta, the cone, epsilon and the radius. -/
theorem rr63Dc2I2_shiftedSmallWeight {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ CS > 0, ∀ c eps uIn x : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → c^2 ≤ x → x ≤ 1 → 0 < eps → eps ≤ 1/16 → -1 ≤ uIn →
      ∀ p ∈ regionIEps uIn (uEps eps) c Λ eps, ∀ R : ℝ,
        0 ≤ R → R ≤ |p.1| →
          R^2*|p.1/p.2|^(x) ≤ CS*|uIn|^(2-x*(x+1)) := by
  obtain ⟨Klo,hKlo,Khi,_hKhi,HK⟩ := Rrx294.rrP_uniformCurveCoefficient hn hΛ
  let CS := max 1 Klo⁻¹
  refine ⟨CS,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro c eps uIn x hc hcx hx1 he0 he1 huIn p hp R hR hRU
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hshift := Rrx294.rrP_parameterShifts hc0 hc1 he0.le he1
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hshift.2.2.2.1])
  have hK := RrChainA.rrP_curveCoefficient_pos (c := c) (eps := eps) hΛ
  have hu : p.1 < 0 := hp.2.1.trans_lt (uEps_neg he0)
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hce hu)
  have hu0 : uIn < 0 := hp.1.trans_lt hu
  have hU1 : |p.1| ≤ 1 := by rw [abs_of_neg hu]; linarith only [huIn,hp.1]
  have hUU : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hu,abs_of_neg hu0]
    linarith only [hp.1]
  have hcurve : curveCoeffEps c Λ eps*|p.1|^((cEps c eps)^2+2) ≤ |p.2| := by
    have H := hp.2.2.2
    rw [RrChainA.rrP_curveFormula hce] at H
    rw [abs_of_neg hv]
    linarith only [H]
  have hKpow : (curveCoeffEps c Λ eps)^(-x) ≤ CS := by
    by_cases hK1 : 1 ≤ curveCoeffEps c Λ eps
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hK1 (by linarith only [sq_nonneg c,hcx])).trans (le_max_left _ _)
    · have H := Real.rpow_le_rpow_of_exponent_ge hK (lt_of_not_ge hK1).le
        (show -1 ≤ -x by linarith only [hx1])
      rw [Real.rpow_neg_one] at H
      exact H.trans (((inv_le_inv₀ hK hKlo).2 (HK c eps hc he0.le he1).1).trans
        (le_max_right _ _))
  have hpos : 0 ≤ 2-x*(x+1) := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-x by linarith only [hx1])
      (show 0 ≤ x+2 by linarith only [sq_nonneg c,hcx])]
  have H := rr63Dc2I2_smallWeight (abs_pos.mpr hu.ne) hU1 hK hR hRU
    (by linarith only [sq_nonneg c,hcx]) (hshift.2.2.2.2.1.trans hcx) hcurve
  rw [← abs_div] at H
  exact H.trans (mul_le_mul hKpow (Real.rpow_le_rpow (abs_nonneg _) hUU hpos)
    (by positivity) (by dsimp only [CS]; positivity))


end CriticalCollapse.RrChainB
