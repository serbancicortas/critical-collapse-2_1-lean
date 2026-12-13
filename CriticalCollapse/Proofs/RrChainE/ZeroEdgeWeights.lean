module

public import CriticalCollapse.Proofs.RrChainE.BondiTransport

@[expose] public section
namespace CriticalCollapse.RrChainE

/-- Graph node RM61 (EXTE-CLOSE §5.2 and §6.2): the gamma value
difference follows from lapse and outgoing-radius differences, using their
actual positive denominators. This is the numerical conversion underlying
the route that does not assume a BD-K estimate. -/
theorem rm61_gammaValueFromLapse {A B U X W O OE d dE : ℝ}
    (hA : 0 < A) (hU : 0 < U) (hX : 0 < X)
    (hO : |O| ≤ A*X) (hd : X*U^2/A ≤ d) (hdE : X*U^2/A ≤ dE)
    (hOd : |OE-O| ≤ B*W*X) (hdd : |dE-d| ≤ B*W*X*U^2) :
    |OE/dE-O/d| ≤ (A*B+A^3*B)*W/U^2 := by
  have hd0 : 0 < d := (div_pos (by positivity) hA).trans_le hd
  have hdE0 : 0 < dE := (div_pos (by positivity) hA).trans_le hdE
  have hinv : d⁻¹ ≤ A/(X*U^2) := by
    have hh := inv_anti₀ (div_pos (by positivity : 0 < X*U^2) hA) hd
    simpa only [inv_div] using hh
  have hinvE : dE⁻¹ ≤ A/(X*U^2) := by
    have hh := inv_anti₀ (div_pos (by positivity : 0 < X*U^2) hA) hdE
    simpa only [inv_div] using hh
  have hid : OE/dE-O/d = (OE-O)/dE+O*(d-dE)/(dE*d) := by
    field_simp
    ring
  have hBW : 0 ≤ B*W := by
    have hh := (abs_nonneg _).trans hOd
    exact nonneg_of_mul_nonneg_left hh hX
  rw [hid]
  calc
    _ ≤ |(OE-O)/dE|+|O*(d-dE)/(dE*d)| := abs_add_le _ _
    _ = |OE-O| *dE⁻¹+|O| *|dE-d| *(dE⁻¹*d⁻¹) := by
      simp only [div_eq_mul_inv,abs_mul,abs_inv,abs_of_pos hd0,abs_of_pos hdE0,
        abs_sub_comm d dE,mul_inv_rev]
      ring
    _ ≤ (B*W*X)*(A/(X*U^2)) + (A*X)*(B*W*X*U^2)*
        ((A/(X*U^2))*(A/(X*U^2))) := by gcongr
    _ = _ := by field_simp

/-- Graph node RM61 (EXTE-CLOSE §6.2, fourth printed row): a complete
weighted telescope, retaining the scalar scaling error and the denominator
error. U is |u|, X is |u|^(c²), and W is epsilon |u|^(-eta).
This lemma is the quantitative algebra, not a substitute for its suppliers. -/
theorem rm61_gammaWeightedTelescope {A B U X W eps g gE r rE p pE d dE : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hU : 0 < U) (hX : 0 < X)
    (he0 : 0 ≤ eps) (heW : eps ≤ W)
    (hg : |g| ≤ A/U^2) (hr : |r| ≤ A*U) (hrE : |rE| ≤ A*U)
    (hp : |p| ≤ A*X*U) (hpE : |pE| ≤ A*X*U)
    (hd : X*U^2/A ≤ d) (hdE : X*U^2/A ≤ dE)
    (hgdiff : |gE-g| ≤ B*W/U^2) (hrdiff : |rE-r| ≤ B*W*U)
    (hpdiff : |pE-(1-eps)*p| ≤ B*W*X*U)
    (hddiff : |dE-d| ≤ B*W*X*U^2) :
    |gE*rE*pE^2/dE-g*r*p^2/d| ≤
      (4*B*A^4+2*A^5+B*A^6)*W*X/U := by
  have hW : 0 ≤ W := he0.trans heW
  have hd0 : 0 < d := (div_pos (by positivity) hA).trans_le hd
  have hdE0 : 0 < dE := (div_pos (by positivity) hA).trans_le hdE
  have hinv : d⁻¹ ≤ A/(X*U^2) := by
    simpa only [inv_div] using inv_anti₀ (div_pos (by positivity : 0 < X*U^2) hA) hd
  have hinvE : dE⁻¹ ≤ A/(X*U^2) := by
    simpa only [inv_div] using inv_anti₀ (div_pos (by positivity : 0 < X*U^2) hA) hdE
  have hpd : |pE-p| ≤ (B+A)*W*X*U := by
    have heabs : |eps*p| ≤ A*W*X*U := by
      rw [abs_mul,abs_of_nonneg he0]
      calc
        _ ≤ eps*(A*X*U) := mul_le_mul_of_nonneg_left hp he0
        _ ≤ W*(A*X*U) := mul_le_mul_of_nonneg_right heW (by positivity)
        _ = _ := by ring
    have h := abs_add_le (pE-(1-eps)*p) (-(eps*p))
    have hid : pE-(1-eps)*p + -(eps*p) = pE-p := by ring
    rw [hid,abs_neg] at h
    nlinarith only [h,hpdiff,heabs]
  have hsum : |pE|+|p| ≤ 2*A*X*U := by linarith
  have hp2 : p^2 ≤ (A*X*U)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p) hp 2
  have hpE2 : pE^2 ≤ (A*X*U)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg pE) hpE 2
  have ht := rm61_gammaTelescope_bound hd0.ne' hdE0.ne'
      (g := g) (gE := gE) (r := r) (rE := rE) (p := p) (pE := pE)
  rw [abs_of_pos hd0,abs_of_pos hdE0] at ht
  calc
    _ ≤ |gE-g| *|rE| *pE^2*dE⁻¹+|g| *|rE-r| *pE^2*dE⁻¹+
        |g| *|r| *|pE-p| *(|pE|+|p|)*dE⁻¹+
        |g| *|r| *p^2*|dE-d| *(dE⁻¹*d⁻¹) := by
      simpa only [div_eq_mul_inv,mul_inv_rev,mul_comm d⁻¹ dE⁻¹] using ht
    _ ≤ (B*W/U^2)*(A*U)*(A*X*U)^2*(A/(X*U^2))+
        (A/U^2)*(B*W*U)*(A*X*U)^2*(A/(X*U^2))+
        (A/U^2)*(A*U)*((B+A)*W*X*U)*(2*A*X*U)*(A/(X*U^2))+
        (A/U^2)*(A*U)*(A*X*U)^2*(B*W*X*U^2)*((A/(X*U^2))*(A/(X*U^2))) := by
      gcongr
    _ = _ := by field_simp; ring

end CriticalCollapse.RrChainE
