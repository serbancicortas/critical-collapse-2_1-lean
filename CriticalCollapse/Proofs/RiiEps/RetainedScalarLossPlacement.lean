module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- RIIE1-D2SHARP (RR-63D-64C1 §3.4(b)): converting the paired
double-null scalar derivative to the radial quotient preserves the
placement of the outgoing loss. The radius-Jacobian perturbation
costs only the incoming weight. The outgoing profile can vanish. -/
theorem retained_scalar_loss_placement
    {X Y incoming outgoing l m C eps rv rvE pv pvE : ℝ}
    (hY : 0 ≤ Y) (hd : 0 < X+Y)
    (hi : 0 ≤ incoming)
    (hl : 0 ≤ l) (hC : 1 ≤ C)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hr : (X+Y)/C ≤ rv)
    (hRatio : |rv/rvE| ≤ C) (hRatioDiff : |rv/rvE-1| ≤ C*eps*l)
    (hp : |pv| ≤ C*(X*incoming+outgoing))
    (hdp : |pvE-(1-eps)*pv| ≤ C*eps*(l*X*incoming+m*outgoing)) :
    |pvE/rvE-(1-eps)*(pv/rv)| ≤
      C^3*eps*(2*l*incoming+(l+m)*(outgoing/(X+Y))) := by
  have hC0 : 0 < C := by linarith
  have hr0 : 0 < rv := (div_pos hd hC0).trans_le hr
  have hEinv : rv⁻¹ ≤ C/(X+Y) := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hr0 hd).mpr
    have hh := (div_le_iff₀ hC0).mp hr
    simpa only [mul_one,mul_comm] using hh
  have hk : |1-eps| ≤ 1 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-eps)]
    linarith
  have hdivide (x : ℝ) {B : ℝ} (hx : |x| ≤ B) : |x/rv| ≤ B*C/(X+Y) := by
    rw [abs_div,abs_of_pos hr0,div_eq_mul_inv]
    exact (mul_le_mul hx hEinv (inv_nonneg.mpr hr0.le) ((abs_nonneg _).trans hx)).trans_eq
      (by rw [mul_div_assoc])
  have hx : X/(X+Y) ≤ 1 := (div_le_one hd).mpr (le_add_of_nonneg_right hY)
  have hPure : X*incoming/(X+Y) ≤ incoming := by
    simpa only [div_mul_eq_mul_div,one_mul] using mul_le_mul_of_nonneg_right hx hi
  have hp' := hdivide pv hp
  have hdp' := hdivide (pvE-(1-eps)*pv) hdp
  have hPv : |pv/rv| ≤ C^2*(incoming+outgoing/(X+Y)) := by
    apply hp'.trans
    rw [show C*(X*incoming+outgoing)*C/(X+Y) =
      C^2*(X*incoming/(X+Y)+outgoing/(X+Y)) by ring]
    gcongr
  have hDp : |(pvE-(1-eps)*pv)/rv| ≤ C^2*eps*(l*incoming+m*(outgoing/(X+Y))) := by
    apply hdp'.trans
    rw [show C*eps*(l*X*incoming+m*outgoing)*C/(X+Y) =
      C^2*eps*(l*(X*incoming/(X+Y))+m*(outgoing/(X+Y))) by ring]
    gcongr
  calc
    _ = |rv/rvE*((pvE-(1-eps)*pv)/rv)+(1-eps)*(rv/rvE-1)*(pv/rv)| := by
      congr 1
      by_cases hzero : rvE = 0
      · simp [hzero]
        ring
      · field_simp [hr0.ne',hzero]
        ring
    _ ≤ |rv/rvE| * |(pvE-(1-eps)*pv)/rv| + |1-eps| * |rv/rvE-1| * |pv/rv| := by
      simpa only [abs_mul] using abs_add_le
        (rv/rvE*((pvE-(1-eps)*pv)/rv)) ((1-eps)*(rv/rvE-1)*(pv/rv))
    _ ≤ C*(C^2*eps*(l*incoming+m*(outgoing/(X+Y))))+
        1*(C*eps*l)*(C^2*(incoming+outgoing/(X+Y))) := by gcongr
    _ = _ := by ring

end CriticalCollapse.RiiEps
