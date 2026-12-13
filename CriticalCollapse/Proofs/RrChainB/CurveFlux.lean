module

public import CriticalCollapse.Proofs.RrChainB.CurveData
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory
open scoped Interval

/-- Graph node RR-64-A (B3), RR-64A-CLOSE §2.2.
The outgoing curve flux over a negative chart interval has the reviewed
real-index exponent. The coefficient of the power parametrization can
be bounded uniformly before choosing a curve point. -/
theorem rr64A_curveFlux {m x U J A V : ℝ} {f : ℝ → ℝ}
    (hm : 15/4 ≤ m) (hx : x < 1) (hmx : m = 1/(2*(1-x)))
    (hU : 0 < U) (hJ : 0 < J) (hA : 0 ≤ A) :
    let δ := 2-x*(x+1)
    let e := m*(4*m-1)/(6*m-1)
    let a := -J*U^δ
    a ≤ V → V ≤ 0 →
    IntervalIntegrable (fun W => (f W)^2) volume a V →
    (∀ W ∈ Icc a V, |f W| ≤ A*|W|^e) →
    (∫ W in a..V, (f W)^2) ≤ A^2*J^(2*e+1)*U^(2+(4*m-1)/(4*m^2)) := by
  intro δ e a hAV hV hf hTrace
  have hδ : δ = (6*m-1)/(4*m^2) := by
    have H := (rr64A_realExponentIdentities hx hmx).1
    have hm0 : m ≠ 0 := by linarith only [hm]
    have hEq : x = 1-1/(2*m) := by
      apply (eq_sub_iff_add_eq).2
      field_simp
      nlinarith only [H]
    dsimp only [δ]
    rw [hEq]
    field_simp
    <;> ring
  have he : 0 ≤ e := by
    dsimp only [e]
    exact div_nonneg (mul_nonneg (by linarith only [hm]) (by linarith only [hm]))
      (by linarith only [hm])
  have hPower : (2*e+1)*δ = 2+(4*m-1)/(4*m^2) := by
    have hDen : 6*m-1 ≠ 0 := by linarith only [hm]
    have hm0 : m ≠ 0 := by linarith only [hm]
    have hCancel : e*(6*m-1) = m*(4*m-1) := by
      dsimp only [e]
      exact div_mul_cancel₀ _ hDen
    have hDouble : (2*e)*(6*m-1) = 2*(m*(4*m-1)) := by rw [mul_assoc,hCancel]
    rw [hδ,← mul_div_assoc,add_mul,hDouble,one_mul]
    field_simp [hm0]
    <;> ring
  let T := J*U^δ
  have hT : 0 < T := by dsimp only [T]; positivity
  have ha : a = -T := by dsimp only [a,T]; ring
  have hLength : V-a ≤ T := by rw [ha]; linarith only [hV]
  have hBound (W : ℝ) (hW : W ∈ Icc a V) : (f W)^2 ≤ (A*T^e)^2 := by
    have hW0 : W ≤ 0 := hW.2.trans hV
    have hWT : |W| ≤ T := by
      rw [abs_of_nonpos hW0]
      have h := hW.1
      rw [ha] at h
      linarith only [h]
    have h := (hTrace W hW).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hWT he) hA)
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hInt : (∫ W in a..V, (f W)^2) ≤ ∫ _ in a..V, (A*T^e)^2 :=
    intervalIntegral.integral_mono_on hAV hf intervalIntegrable_const hBound
  calc
    _ ≤ (V-a)*(A*T^e)^2 := by
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using hInt
    _ ≤ T*(A*T^e)^2 := mul_le_mul_of_nonneg_right hLength (sq_nonneg _)
    _ = A^2*(T^(2*e+1)) := by
      have hE : T^e*T^e*T = T^(2*e+1) := by
        conv_lhs => rhs; rw [← Real.rpow_one T]
        rw [← Real.rpow_add hT,← Real.rpow_add hT,show e+e+1 = 2*e+1 by ring]
      rw [← hE]
      ring
    _ = _ := by
      dsimp only [T]
      rw [Real.mul_rpow hJ.le (Real.rpow_nonneg hU.le _),← Real.rpow_mul hU.le,
        mul_comm δ (2*e+1),hPower]
      ring

end CriticalCollapse.RrChainB
