module

public import CriticalCollapse.Proofs.RiiEps.RetainedLapseEnvelopeIntegral
public import CriticalCollapse.Proofs.RiiEps.RetainedDampedLapse

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory RiiEps

/-- The coefficient term may use one integrable majorant for the ingoing radius
and lapse errors. The endpoint comparison controls (Y) along the whole segment. -/
theorem d2sharp_ingoing_damping {n x s y Cw loss : ℝ}
    (hn : 4 ≤ n) (hx : 0 < x) (hs : 0 < s) (hs1 : s ≤ 1)
    (hy : 0 < y) (hCw : 0 < Cw) :
    let a := 1-1/(2*n)
    let h := a+2
    let β := h/(2*n)
    let X := fun z : ℝ => z^h
    let Y := y^(2*n-1)
    y ≤ Cw*s^β →
    (Real.sqrt (s/x)*((X s+Y)/(X x+Y))^2)*s^(a-loss) ≤
      (1+Cw^(2*n-1))*(x^(-(1/2 : ℝ))*(X s+Y)*s^(a+3/2-loss)/(X x+Y)^2) := by
  intro a h β X Y hWidth
  have hn0 : 0 < n := by linarith
  have ha : 7/8 ≤ a := by
    dsimp [a]
    have hi : 1/(2*n) ≤ (1/8 : ℝ) :=
      (div_le_iff₀ (by positivity : 0 < 2*n)).mpr (by linarith)
    linarith
  have hh : 23/8 ≤ h := by dsimp only [h]; linarith
  have hβn : β*(2*n-1) = a*h := by
    dsimp [β,a]
    field_simp
  have hsX : X s ≤ s := by
    simpa only [X,Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hs hs1 (show 1 ≤ h by linarith)
  have hsY : Y ≤ Cw^(2*n-1)*s := by
    have hi := Real.rpow_le_rpow hy.le hWidth (show 0 ≤ 2*n-1 by linarith)
    rw [Real.mul_rpow hCw.le (by positivity),← Real.rpow_mul hs.le,hβn] at hi
    refine hi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hp := mul_le_mul ha hh (by norm_num : 0 ≤ (23/8 : ℝ)) (by linarith : 0 ≤ a)
    have hExp : 1 ≤ a*h := by linarith
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs hs1 hExp
  have hsum : X s+Y ≤ (1+Cw^(2*n-1))*s := by linarith only [hsX,hsY]
  have hroot : Real.sqrt (s/x) = s^(1/2 : ℝ)*x^(-(1/2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow,Real.div_rpow hs.le hx.le,Real.rpow_neg hx.le,div_eq_mul_inv]
  have hpow : s^(1/2 : ℝ)*s^(a-loss)*s = s^(a+3/2-loss) := by
    conv_lhs => arg 2; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs,← Real.rpow_add hs]
    congr 1
    ring
  calc
    _ = (x^(-(1/2 : ℝ))*(X s+Y)*s^(1/2 : ℝ)*s^(a-loss)/(X x+Y)^2)*(X s+Y) := by
      rw [hroot,div_pow]
      ring
    _ ≤ (x^(-(1/2 : ℝ))*(X s+Y)*s^(1/2 : ℝ)*s^(a-loss)/(X x+Y)^2)*
        ((1+Cw^(2*n-1))*s) := by
      apply mul_le_mul_of_nonneg_left hsum
      dsimp [X,Y]
      positivity
    _ = _ := by
      rw [← hpow]
      ring

/-- The corrected background jet envelope gives a (25/4) bound for the full
coefficient contribution, once weighted by the retained lapse moment. -/
theorem d2sharp_coefficient_integral {n loss Cw k : ℝ}
    (hn : 4 ≤ n) (hCw : 0 < Cw) (hk : 0 < k) (hloss : 0 < loss) :
    let a := 1-1/(2*n)
    let h := a+2
    let β := h/(2*n)
    loss ≤ β/8 →
    ∃ C > 0, ∀ u b W A : ℝ, u ≤ b → b < 0 → -u ≤ 1 → 0 < W → W ≤ 1 →
      0 < A → W ≤ Cw*(-b)^β → W ≤ Cw*(-u)^β →
      let Y := W^(2*n-1)
      let X := fun s : ℝ => s^h
      let damp := fun t => (-u)^(-(1/2 : ℝ))*(X (-t)+Y)*(-t)^(a+3/2-loss)/(X (-u)+Y)^2
      let Θ := fun t : ℝ =>
        let s := -t
        let T := X s
        s^(-(2 : ℝ)) + s^(-(1/2 : ℝ))*W^(-3*n)*min 1 ((Y/T)^2) +
          if Y < T then T^(-(2 : ℝ))*(k*W^(2*n/h))^(-(1/2 : ℝ))*W^(n-1)*
            (s^(a+1)+s^(-(1/2 : ℝ))*W^(n-1)) else 0
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc u b) →
        (∀ t ∈ Icc u b, f t ≤ A*damp t*Θ t) →
        (∫ t in u..b, f t) ≤ C*A*((-u)^(-2-loss)+W*(-u)^(-(25/4 : ℝ))) := by
  intro a h β hsmall
  have hn0 : 0 < n := by linarith
  have hβ : 0 < β := by linarith only [hloss, hsmall]
  have hβ1 : β ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*n)).2
    dsimp [h,a]
    linarith [show 0 ≤ 1/(2*n) by positivity]
  let Q := Cw^(loss/β)*Cw^(n-3-loss/β)/loss
  let C := 1+2*Q+k^(-(1/2 : ℝ))*(2+2*Q)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith only [hQ, show 0 ≤ k^(-(1/2 : ℝ))*(2+2*Q) by positivity]
  refine ⟨C,by linarith,?_⟩
  intro u b W A hub hb hu1 hW hW1 hA hcurve hwidth Y X damp Θ f cf hF
  have hU : 0 < -u := neg_pos.mpr (hub.trans_lt hb)
  have hη' : loss ≤ (23/64 : ℝ) := by linarith
  have hratio : loss/β ≤ n-3 :=
    (div_le_iff₀ hβ).2 (by
      have h := mul_le_mul_of_nonneg_right (show (1/8 : ℝ) ≤ n-3 by linarith) hβ.le
      linarith)
  have hI := retained_lapse_envelope_integral hn hub hb hu1 hW hW1 hCw hCw hk
    hloss hη' hcurve hwidth hratio (fun t => f t/A) (cf.div_const _) (by
      intro t ht
      have hs : 0 < -t := neg_pos.mpr (ht.2.trans_lt hb)
      have hT : 0 ≤ X (-t) := Real.rpow_nonneg hs.le _
      have hh : X (-t)^(-(2 : ℝ)) = (X (-t))⁻¹^2 := by
        rw [Real.rpow_neg hT,Real.rpow_two,inv_pow]
      have eh : 3-1/(2*n) = h := by dsimp [h,a]; ring
      have H := (div_le_iff₀ hA).2 ((hF t ht).trans_eq
        (show A*damp t*Θ t = (damp t*Θ t)*A by ring))
      simpa only [damp, Θ, hh, X, eh, Y, a] using H)
  have hI' : (∫ t in u..b, f t)/A ≤ (-u)^(-2-loss)+(C-1)*W*(-u)^(-(25/4 : ℝ)) := by
    have eh : 3-1/(2*n) = h := by dsimp [h,a]; ring
    have eC : C-1 = 2*Q+k^(-(1/2 : ℝ))*(2+2*Q) := by dsimp only [C]; ring
    simpa only [intervalIntegral.integral_div, eC, Q, β, eh] using hI
  apply ((div_le_iff₀ hA).1 hI').trans
  have h₁ : 0 ≤ (-u)^(-2-loss) := Real.rpow_nonneg hU.le _
  have h₂ : 0 ≤ W*(-u)^(-(25/4 : ℝ)) := by positivity
  have hle : (-u)^(-2-loss)+(C-1)*W*(-u)^(-(25/4 : ℝ)) ≤
      C*((-u)^(-2-loss)+W*(-u)^(-(25/4 : ℝ))) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hC) h₁,h₂]
  exact (mul_le_mul_of_nonneg_right hle hA.le).trans_eq (by ring)

end CriticalCollapse.Cond
