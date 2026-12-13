module

public import CriticalCollapse.Proofs.RrChainC.FirstStripComparison

@[expose] public section
namespace CriticalCollapse.RrChainE
open NCData Rrx294 RrChainA RrChainC

/-- RR-64-B (P63-65-RERUNS §4.2, II-1 and II-2): the two strict
integrability margins hold at the actual real similarity index throughout
the stated epsilon range. This estimate uses the explicit cutoff and
does not require differentiating in the similarity parameter. -/
theorem rr64b_realExponentMargins {n : ℕ} {c eps : ℝ}
    (hn : 4 ≤ n) (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (he : 0 ≤ eps) (heSmall : eps ≤ 1/(200*(n : ℝ)^2)) :
    let a := (cEps c eps)^2
    let m := firstStripIndex c eps
    1/2 < m-2-m/(a+2) ∧
      0 < 2-alphaEps c eps ∧
      2-alphaEps c eps < 2+(4*m-1)/(8*m^2) := by
  intro a m
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he3200 : eps ≤ 1/3200 := heSmall.trans
    (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have he16 : eps ≤ 1/16 := he3200.trans (by norm_num)
  have hpar := rrP_sourceParameterBounds hn hc
  obtain ⟨_,_,hshift,_,hau,_,_,_,_⟩ := rrP_parameterShifts hpar.1 hpar.2 he he16
  have haL : 87/100 ≤ a := by dsimp only [a]; linarith [hpar.1]
  have haU : a < 1 := hau.trans_lt hpar.2
  have hden : 0 < 2*(1-a) := by linarith
  have hsum : 0 < a+2 := by linarith
  have hm : 0 < m := one_div_pos.mpr hden
  have hmid : (1/2 : ℝ) ≤ m := by
    have hh := (rr64bW_indexBounds hn hc he he16).1
    change 1 ≤ 2*m at hh
    linarith
  have hpoly : 5*(1-a)*(a+2) < a+1 := by
    nlinarith only [haL,
      mul_nonneg (sub_nonneg.mpr haL) (show 0 ≤ a+87/100 by linarith)]
  have hmul : 5/2*(a+2) < m*(a+1) := by
    change 5/2*(a+2) < (1/(2*(1-a)))*(a+1)
    rw [one_div_mul_eq_div]
    exact (lt_div_iff₀ hden).mpr (by linarith only [hpoly])
  have hdiff : m/(a+2) < m-5/2 := by
    exact (div_lt_iff₀ hsum).mpr (by linarith only [hmul])
  have hα : alphaEps c eps = a*(a+1) := rfl
  have hα0 : 0 ≤ alphaEps c eps := by rw [hα]; exact mul_nonneg (by linarith) (by linarith)
  have hα2 : alphaEps c eps < 2 := by
    rw [hα]
    exact (mul_lt_mul_of_pos_right haU (by linarith : 0 < a+1)).trans (by linarith)
  have hfrac : 0 < (4*m-1)/(8*m^2) := div_pos (by linarith) (by positivity)
  exact ⟨by linarith,by linarith,by linarith⟩

end CriticalCollapse.RrChainE
