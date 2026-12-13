module

public import CriticalCollapse.Proofs.RrChainB.SourceGamma

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe RiEps

/-- RR-63-C, the lapse reconstruction in P63-65-RERUNS §3.3:
a logarithmic gamma-difference bound and an outgoing radius-jet bound
give a lapse majorant. Every exponential and the scaled background
logarithm is retained, so no smallness or numerical absorption is assumed. -/
theorem rr63C_lapseFromGammaDifference {Oe rve g eps Q R : ℝ}
    (hOe : 0 < Oe) (hrve : 0 < rve) (hR : rve ≤ R)
    (hlog : |Real.log (Oe/rve)-
      (eps*(2-eps)*Real.log 2+(1-eps)^2*Real.log g)| ≤ Q) :
    Oe ≤ Real.exp (Q+|eps*(2-eps)*Real.log 2|+(1-eps)^2*|Real.log g|)*R := by
  have hge : 0 < Oe/rve := div_pos hOe hrve
  have hL : Real.log (Oe/rve) ≤
      Q+|eps*(2-eps)*Real.log 2|+(1-eps)^2*|Real.log g| := by
    have h := (le_abs_self _).trans hlog
    have h1 := le_abs_self (eps*(2-eps)*Real.log 2)
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log g)) (sq_nonneg (1-eps))
    linarith only [h,h1,h2]
  have hE := Real.exp_le_exp.mpr hL
  rw [Real.exp_log hge] at hE
  calc
    Oe = (Oe/rve)*rve := (div_mul_cancel₀ _ hrve.ne').symm
    _ ≤ Real.exp (Q+|eps*(2-eps)*Real.log 2|+(1-eps)^2*|Real.log g|)*R :=
      mul_le_mul hE hR hrve.le (Real.exp_pos _).le

end CriticalCollapse.RrChainB
