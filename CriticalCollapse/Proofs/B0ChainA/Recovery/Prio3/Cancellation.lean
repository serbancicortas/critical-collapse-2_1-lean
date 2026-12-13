module

public import CriticalCollapse.Proofs.GarfEight.Chart
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set GarfEight GarfExact

/-- Exact cancellation clause in graph node
P:main-proposition-region-ii#dV3-lapse-cancellation (arXiv v1 L.1866--1810).
The two displayed source terms cancel at every fixed negative u, before
any substitution u=uCurve(V). No canonical sign or error estimate is assumed.
This is the cancellation clause, not the complete lapse estimate/extension. -/
theorem lapseThird_exact_log_cancellation (c : ℝ) (n : ℕ)
    {u V : ℝ} (hu : u < 0) (hV : V < 0) :
    4*c^2*iteratedDerivWithin 3
        (fun W : ℝ => Real.log (1+|W|^n/Real.sqrt |u|)) (Iio 0) V +
      2*c*iteratedDerivWithin 3 (chartPhi c n u) (Iio 0) V = 0 := by
  have hs : 0 < Real.sqrt |u| := Real.sqrt_pos.mpr (abs_pos.mpr hu.ne)
  have heq : EqOn (chartPhi c n u)
      (fun W => -2*c*Real.log (Real.sqrt |u|/2)+
        (-2*c)*Real.log (1+|W|^n/Real.sqrt |u|)) (Iio 0) := by
    intro W hW
    have hpow : Real.sqrt (-chartV n W) = |W|^n := by
      unfold chartV
      rw [neg_neg,show 2*(n:ℝ)=((2*n:ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast,
        show 2*n=n*2 by omega,pow_mul,Real.sqrt_sq_eq_abs,abs_of_neg hW]
      exact abs_of_nonneg (pow_nonneg (neg_nonneg.mpr (le_of_lt hW)) _)
    change -2*c*Real.log ((Real.sqrt (-u)+Real.sqrt (-chartV n W))/2) = _
    rw [hpow,← abs_of_neg hu]
    have hfac : (Real.sqrt |u|+|W|^n)/2 =
        (Real.sqrt |u|/2)*(1+|W|^n/Real.sqrt |u|) := by field_simp
    rw [hfac,Real.log_mul (by positivity : Real.sqrt |u|/2 ≠ 0)
      (by positivity : 1+|W|^n/Real.sqrt |u| ≠ 0)]
    ring
  rw [iteratedDerivWithin_congr heq hV,iteratedDerivWithin_const_add (by norm_num : 0 < (3:ℕ)),
    iteratedDerivWithin_const_mul_field]
  ring

/-- Exact matching-curve cancellation clause of graph node
P:main-proposition-region-ii#dV3-lapse-cancellation (arXiv v1 L.1866--1810).
The derivatives are taken at fixed u before evaluation on the actual curve. -/
theorem lapseThird_exact_cancellation_on_curve (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n))
    {V : ℝ} (hV : V < 0) :
    let uC := uCurve c Λ (-|V|^(2*n))
    4*c^2*iteratedDerivWithin 3
        (fun W : ℝ => Real.log (1+|W|^n/Real.sqrt |uC|)) (Iio 0) V +
      2*c*iteratedDerivWithin 3 (chartPhi c n uC) (Iio 0) V = 0 := by
  intro uC
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 < c^2 := by rw [hc]; exact div_pos (by linarith) (by positivity)
  have hv : 0 < |V|^(2*n) := pow_pos (abs_pos.mpr hV.ne) _
  have hu : uC < 0 := by
    dsimp [uC]
    rw [Riid288.uCurve_eq hc0 hΛ]
    exact neg_neg_of_pos (mul_pos
      (Real.rpow_pos_of_pos (Riid288.curveK_pos c hΛ) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr (neg_ne_zero.mpr hv.ne')) _))
  exact lapseThird_exact_log_cancellation c n hu hV

end CriticalCollapse.B0ChainARecovery.Prio3
