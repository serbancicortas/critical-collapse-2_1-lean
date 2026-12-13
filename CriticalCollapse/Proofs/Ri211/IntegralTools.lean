module

public import Mathlib
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory

/-- Graph node RIA-ES, also arXiv v1 L.1138:
Cauchy–Schwarz for two continuous null-segment integrands. -/
theorem interval_schwarz {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, f t*g t)^2 ≤
      (∫ t in a..b, (f t)^2)*(∫ t in a..b, (g t)^2) := by
  have hf2 : IntervalIntegrable (fun t => (f t)^2) volume a b := (hf.pow 2).intervalIntegrable_of_Icc hab
  have hg2 : IntervalIntegrable (fun t => (g t)^2) volume a b := (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfg : IntervalIntegrable (fun t => f t*g t) volume a b := (hf.mul hg).intervalIntegrable_of_Icc hab
  have hquad : ∀ x : ℝ, 0 ≤ (∫ t in a..b, (g t)^2)*(x*x)+
      (-2*(∫ t in a..b, f t*g t))*x+(∫ t in a..b, (f t)^2) := by
    intro x
    have hh : 0 ≤ ∫ t in a..b, (f t-x*g t)^2 :=
      intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
    have he : (fun t => (f t-x*g t)^2) =
        (fun t => (f t)^2-2*x*(f t*g t)+x^2*(g t)^2) := by funext t; ring
    rw [he,intervalIntegral.integral_add (hf2.sub (hfg.const_mul _)) (hg2.const_mul _),
      intervalIntegral.integral_sub hf2 (hfg.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hh
    nlinarith only [hh]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith only [hd]

/-- Graph node RIA-ES, also arXiv v1 L.1138:
the null-segment Schwarz estimate in square-root form. -/
theorem interval_abs_schwarz {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    |∫ t in a..b, f t*g t| ≤
      Real.sqrt ((∫ t in a..b, (f t)^2)*(∫ t in a..b, (g t)^2)) := by
  have hh := interval_schwarz hab hf hg
  have hn := (sq_nonneg _).trans hh
  have hs := Real.sq_sqrt hn
  have hp := Real.sqrt_nonneg ((∫ t in a..b, (f t)^2)*(∫ t in a..b, (g t)^2))
  nlinarith only [hh,hs,hp,sq_abs (∫ t in a..b, f t*g t),
    abs_nonneg (∫ t in a..b, f t*g t)]

/-- Graph node P:main-proposition-region-i#improve-A2-gamma (arXiv v1 L.1138):
exact logarithmic integral along a negative null segment. -/
theorem integral_abs_inv {u v : ℝ} (huv : u ≤ v) (hv : v < 0) :
    (∫ t in u..v, (|t|)⁻¹) = Real.log (|u|/|v|) := by
  have hu := huv.trans_lt hv
  calc
    _ = ∫ t in u..v, -t⁻¹ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le huv] at ht
      dsimp only
      rw [abs_of_neg (ht.2.trans_lt hv),inv_neg]
    _ = -Real.log (v/u) := by rw [intervalIntegral.integral_neg,integral_inv_of_neg hu hv]
    _ = Real.log (|u|/|v|) := by
      rw [abs_of_neg hu,abs_of_neg hv,neg_div_neg_eq,
        Real.log_div hu.ne hv.ne,Real.log_div hv.ne hu.ne]
      ring

/-- Graph node P:main-proposition-region-i#improve-A2-gamma (arXiv v1 L.1138),
also RIA-ES: integrate a singular power on a negative
segment whose endpoint stays strictly below zero. -/
theorem integral_negative_power {u v d : ℝ} (huv : u ≤ v) (hv : v < 0) (hd : 0 < d) :
    (∫ t in u..v, |t|^(-d-1)) ≤ |v|^(-d)/d := by
  have hu := huv.trans_lt hv
  have hU : 0 < -u := neg_pos.mpr hu
  have hV : 0 < -v := neg_pos.mpr hv
  have he : (∫ t in u..v, |t|^(-d-1)) = ∫ x in (-v)..(-u), x^(-d-1) := by
    calc
      _ = ∫ t in u..v, (-t)^(-d-1) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le huv] at ht
        dsimp only
        rw [abs_of_neg (ht.2.trans_lt hv)]
      _ = _ := by simpa only [zero_sub] using
        (intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(-d-1)) 0 (a := u) (b := v))
  have hn : (0:ℝ) ∉ uIcc (-v) (-u) := by
    rw [uIcc_of_le (neg_le_neg huv)]
    intro hh
    linarith only [hh.1,hV]
  rw [he,integral_rpow (Or.inr ⟨by linarith,hn⟩),abs_of_neg hv]
  have hp : 0 ≤ (-u)^(-d) := Real.rpow_nonneg hU.le _
  have hex : -d-1+1 = -d := by ring
  rw [hex]
  apply (le_div_iff₀ hd).2
  have heq : (((-u)^(-d)-(-v)^(-d))/(-d))*d = (-v)^(-d)-(-u)^(-d) := by field_simp; ring
  rw [heq]
  linarith only [hp]

end CriticalCollapse.Ri211
