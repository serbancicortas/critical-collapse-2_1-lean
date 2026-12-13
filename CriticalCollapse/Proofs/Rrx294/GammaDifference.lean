module

public import CriticalCollapse.Proofs.Rrx294.LogPower

@[expose] public section
namespace CriticalCollapse.Rrx294

/-- Graph node RR-63-E: the actual
positive gamma difference is controlled by the difference of its logarithms.
The lapse is not defined by the identity being proved. -/
theorem rr63e_logConversion {g gE M : ℝ} (hg : 0 < g) (hgE : 0 < gE)
    (hlog : |Real.log gE - Real.log g| ≤ M) :
    |gE - g| ≤ g * Real.exp M * |Real.log gE - Real.log g| := by
  have hratio : Real.exp (Real.log gE - Real.log g) = gE / g := by
    rw [Real.exp_sub, Real.exp_log hgE, Real.exp_log hg]
  have heq : gE - g = g * (Real.exp (Real.log gE - Real.log g) - 1) := by
    rw [hratio]
    field_simp
  rw [heq, abs_mul, abs_of_pos hg]
  have hh := mul_le_mul_of_nonneg_left (rrP_exp_sub_one hlog) hg.le
  simpa only [mul_assoc] using hh

/-- Graph node RR-63-E: after the
source logarithmic and background majorants have been proved, their
coefficient is chosen independently of the point and epsilon. -/
theorem rr63e_weightedConversion {g gE M eps A B x y : ℝ}
    (hg : 0 < g) (hgE : 0 < gE) (hlog : |Real.log gE-Real.log g| ≤ M)
    (hbg : g ≤ A*x) (herr : |Real.log gE-Real.log g| ≤ B*eps*y)
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (_heps : 0 ≤ eps) (hx : 0 ≤ x) (_hy : 0 ≤ y) :
    |gE-g| ≤ (A*B*Real.exp M) * eps * (x*y) := by
  have hh := rr63e_logConversion hg hgE hlog
  have hbound : g * Real.exp M * |Real.log gE-Real.log g| ≤
      (A*x) * Real.exp M * (B*eps*y) := by
    gcongr
  exact hh.trans (by nlinarith only [hbound])

end CriticalCollapse.Rrx294
