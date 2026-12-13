module

public import CriticalCollapse.Proofs.RrChainE.ZeroEdgeWeights

@[expose] public section
namespace CriticalCollapse.RrChainE

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Integrand): a scaled
Ray-u quotient has a linear perturbation estimate with every numerator
and denominator error retained. This is numerical algebra for the source
rows; it does not assume the claimed integrand remainder. -/
theorem rm61omega_quotientPerturbation {A B w eps r rE p pE d dE : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hw : 0 ≤ w)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hr : |r| ≤ A) (hp : |p| ≤ A) (hpE : |pE| ≤ A)
    (hd : A⁻¹ ≤ d) (hdE : A⁻¹ ≤ dE)
    (hrdiff : |rE-r| ≤ B*w) (hpdiff : |pE-(1-eps)*p| ≤ B*w)
    (hddiff : |dE-d| ≤ B*w) :
    |rE*pE^2/dE-(1-eps)^2*(r*p^2/d)| ≤ (3*A^3+A^5)*B*w := by
  have hA0 : 0 < A := by linarith only [hA]
  have hd0 : 0 < d := (inv_pos.mpr hA0).trans_le hd
  have hdE0 : 0 < dE := (inv_pos.mpr hA0).trans_le hdE
  have hi : d⁻¹ ≤ A := by simpa using inv_anti₀ (inv_pos.mpr hA0) hd
  have hiE : dE⁻¹ ≤ A := by simpa using inv_anti₀ (inv_pos.mpr hA0) hdE
  have hs : |1-eps| ≤ 1 := by rw [abs_of_nonneg (by linarith only [he1])]; linarith only [he0]
  have hsp : |(1-eps)*p| ≤ A := by
    rw [abs_mul]
    exact (mul_le_mul hs hp (abs_nonneg _) (by positivity)).trans_eq (one_mul A)
  have hid : rE*pE^2/dE-(1-eps)^2*(r*p^2/d) =
      (rE-r)*pE^2/dE + r*(pE^2-((1-eps)*p)^2)/dE +
        r*((1-eps)*p)^2*(d-dE)/(dE*d) := by
    field_simp
    ring
  have hp2 : |pE^2| ≤ A^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hpE 2
  have hsp2 : |((1-eps)*p)^2| ≤ A^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hsp 2
  have hsq : |pE^2-((1-eps)*p)^2| ≤ B*w*(2*A) := by
    rw [show pE^2-((1-eps)*p)^2 = (pE-(1-eps)*p)*(pE+(1-eps)*p) by ring,abs_mul]
    apply mul_le_mul hpdiff _ (abs_nonneg _) (mul_nonneg hB hw)
    exact (abs_add_le _ _).trans (by linarith only [hpE,hsp])
  rw [hid]
  calc
    _ ≤ |(rE-r)*pE^2/dE|+|r*(pE^2-((1-eps)*p)^2)/dE|+
        |r*((1-eps)*p)^2*(d-dE)/(dE*d)| := by
      have h1 := abs_add_le ((rE-r)*pE^2/dE+r*(pE^2-((1-eps)*p)^2)/dE)
        (r*((1-eps)*p)^2*(d-dE)/(dE*d))
      have h2 := abs_add_le ((rE-r)*pE^2/dE) (r*(pE^2-((1-eps)*p)^2)/dE)
      linarith only [h1,h2]
    _ = |rE-r| *|pE^2| *dE⁻¹ + |r| *|pE^2-((1-eps)*p)^2| *dE⁻¹ +
        |r| *|((1-eps)*p)^2| *|dE-d| *(dE⁻¹*d⁻¹) := by
      simp only [abs_div,abs_mul,abs_of_pos hd0,abs_of_pos hdE0,
        abs_sub_comm d dE]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ (B*w)*A^2*A+A*(B*w*(2*A))*A+A*A^2*(B*w)*(A*A) := by
      gcongr
    _ = _ := by ring

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Corner value): the
incoming-radius ratio has a linear logarithmic bound whenever its two
positive denominators share the source lower bound. No smallness of the
logarithm or absolute lapse difference is assumed. -/
theorem rm61omega_logRadiusRatio {A B w d dE : ℝ}
    (hA : 0 < A) (hd : A⁻¹ ≤ d) (hdE : A⁻¹ ≤ dE)
    (hdiff : |dE-d| ≤ B*w) :
    |Real.log (dE/d)| ≤ A*B*w := by
  have hd0 : 0 < d := (inv_pos.mpr hA).trans_le hd
  have hdE0 : 0 < dE := (inv_pos.mpr hA).trans_le hdE
  have hi : d⁻¹ ≤ A := by simpa using inv_anti₀ (inv_pos.mpr hA) hd
  have hiE : dE⁻¹ ≤ A := by simpa using inv_anti₀ (inv_pos.mpr hA) hdE
  have hbw : 0 ≤ B*w := (abs_nonneg _).trans hdiff
  have hlog := Real.log_le_sub_one_of_pos (div_pos hdE0 hd0)
  have hlogE := Real.log_le_sub_one_of_pos (div_pos hd0 hdE0)
  have hupper : Real.log (dE/d) ≤ A*B*w := by
    calc
      _ ≤ (dE-d)/d := hlog.trans_eq (by field_simp)
      _ ≤ |dE-d| *d⁻¹ := by rw [div_eq_mul_inv]; gcongr; exact le_abs_self _
      _ ≤ (B*w)*A := mul_le_mul hdiff hi (inv_nonneg.mpr hd0.le) hbw
      _ = _ := by ring
  have hlower : -Real.log (dE/d) ≤ A*B*w := by
    have heq : Real.log (d/dE) = -Real.log (dE/d) := by
      rw [Real.log_div hd0.ne' hdE0.ne',Real.log_div hdE0.ne' hd0.ne']
      ring
    rw [← heq]
    calc
      _ ≤ (d-dE)/dE := hlogE.trans_eq (by field_simp)
      _ ≤ |dE-d| *dE⁻¹ := by rw [div_eq_mul_inv,abs_sub_comm]; gcongr; exact le_abs_self _
      _ ≤ (B*w)*A := mul_le_mul hdiff hiE (inv_nonneg.mpr hdE0.le) hbw
      _ = _ := by ring
  exact abs_le.mpr ⟨by linarith only [hlower],hupper⟩

end CriticalCollapse.RrChainE
