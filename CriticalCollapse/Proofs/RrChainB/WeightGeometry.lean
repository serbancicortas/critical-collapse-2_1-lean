module

public import CriticalCollapse.Proofs.RrChainB.DeltaTriangle
public import CriticalCollapse.Proofs.RrChainA.AnomalyAbsorption

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §0.1, §2.4): the actual
monomial weight Z and the similarity ratio are monotone on each truncated
characteristic triangle, with negative coordinates derived from its top. -/
theorem rr63Dc2I2_weightMonotone {uE a b : ℝ} {p q : ℝ × ℝ}
    (hv : p.2 < 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : q ∈ deltaTriangle uE p) :
    |q.1|^a*|q.2|^(-a-1) ≤ |p.1|^a*|p.2|^(-a-1) ∧
      |q.1/q.2|^b ≤ |p.1/p.2|^b := by
  have hqv : q.2 < 0 := hq.2.2.2.trans_lt hv
  have hqu : q.1 < 0 := hq.2.2.1.trans_lt hqv
  have hpu : p.1 < 0 := hq.1.trans_lt hqu
  have hU : |q.1| ≤ |p.1| := by
    rw [abs_of_neg hqu,abs_of_neg hpu]
    linarith only [hq.1]
  have hV : |p.2| ≤ |q.2| := by
    rw [abs_of_neg hqv,abs_of_neg hv]
    linarith only [hq.2.2.2]
  constructor
  · exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hU ha)
      (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hv.ne) hV (by linarith only [ha]))
      (by positivity) (by positivity)
  · rw [abs_div,abs_div]
    apply Real.rpow_le_rpow (by positivity) _ hb
    exact div_le_div₀ (abs_nonneg _) hU (abs_pos.mpr hv.ne) hV

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §0.1, (S)): the lower
curve barrier and R <= |u| imply the exact small coefficient weight.
The exponent of the epsilon curve is retained in this computation. -/
theorem rr63Dc2I2_smallWeight {U V K R x y : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hK : 0 < K) (hR : 0 ≤ R) (hRU : R ≤ U)
    (hx : 0 ≤ x) (hy : y ≤ x) (hcurve : K*U^(y+2) ≤ V) :
    R^2*(U/V)^x ≤ K^(-x)*U^(2-x*(x+1)) := by
  have hV : 0 < V := (mul_pos hK (Real.rpow_pos_of_pos hU _)).trans_le hcurve
  have H := RrChainA.rrF1L1_curveAbsorption hU hU1 hK hx hy hcurve
  calc
    R^2*(U/V)^x ≤ U^2*(U/V)^x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hRU 2) (by positivity)
    _ = U^(x+2)*V^(-x) := by
      rw [Real.div_rpow hU.le hV.le,Real.rpow_neg hV.le,div_eq_mul_inv,
        ← Real.rpow_two,← mul_assoc,← Real.rpow_add hU]
      rw [add_comm x (2 : ℝ)]
    _ ≤ _ := H

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §0.1, §2.4): (S) holds
uniformly on the actual epsilon region with a constant chosen before the
cone, epsilon and radius field. Only the displayed radius upper bound
remains to be supplied by a source solution estimate. -/
theorem rr63Dc2I2_actualSmallWeight {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ CS > 0, ∀ c eps uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ 1/16 → -1 ≤ uIn →
      ∀ p ∈ regionIEps uIn (uEps eps) c Λ eps, ∀ R : ℝ,
        0 ≤ R → R ≤ |p.1| →
          R^2*|p.1/p.2|^(c^2) ≤ CS*|uIn|^(2-c^2*(c^2+1)) := by
  obtain ⟨Klo,hKlo,Khi,_hKhi,HK⟩ := Rrx294.rrP_uniformCurveCoefficient hn hΛ
  let CS := max 1 Klo⁻¹
  refine ⟨CS,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro c eps uIn hc he0 he1 huIn p hp R hR hRU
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
  have hKpow : (curveCoeffEps c Λ eps)^(-c^2) ≤ CS := by
    by_cases hK1 : 1 ≤ curveCoeffEps c Λ eps
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hK1 (by nlinarith)).trans (le_max_left _ _)
    · have H := Real.rpow_le_rpow_of_exponent_ge hK (lt_of_not_ge hK1).le
        (show -1 ≤ -c^2 by linarith only [hc1])
      rw [Real.rpow_neg_one] at H
      exact H.trans (((inv_le_inv₀ hK hKlo).2 (HK c eps hc he0.le he1).1).trans
        (le_max_right _ _))
  have hpos : 0 ≤ 2-c^2*(c^2+1) := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-c^2 by linarith only [hc1])
      (show 0 ≤ c^2+2 by positivity)]
  have H := rr63Dc2I2_smallWeight (abs_pos.mpr hu.ne) hU1 hK hR hRU
    (sq_nonneg c) hshift.2.2.2.2.1 hcurve
  rw [← abs_div] at H
  exact H.trans (mul_le_mul hKpow (Real.rpow_le_rpow (abs_nonneg _) hUU hpos)
    (by positivity) (by dsimp only [CS]; positivity))

end CriticalCollapse.RrChainB
