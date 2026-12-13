module

public import CriticalCollapse.Proofs.RiiEps.RetainedLapseSharp
public import CriticalCollapse.Proofs.RiiEps.RetainedLapseCappedRegionII

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory

/-- Graph node RIIE1-D2SHARP (review C-AQ, lapse part of J₄):
the three background second-jet terms integrate against the damped
lapse weight with the pure incoming loss and the sharp outgoing
remainder. The saturated term is bounded by a continuous cap. -/
theorem retained_lapse_envelope_integral
    {n u b W Ccurve Cwidth B loss : ℝ}
    (hn : 4 ≤ n) (hub : u ≤ b) (hb : b < 0) (hU1 : -u ≤ 1)
    (hW : 0 < W) (hW1 : W ≤ 1) (hc : 0 < Ccurve) (hw : 0 < Cwidth) (hB : 0 < B)
    (hloss : 0 < loss) (hloss1 : loss ≤ 23/64) :
    let U := -u
    let a := 1-1/(2*n)
    let h := a+2
    let beta := h/(2*n)
    let Y := W^(2*n-1)
    W ≤ Ccurve*(-b)^beta →
    W ≤ Cwidth*U^beta →
    loss/beta ≤ n-3 →
    let damping := fun t : ℝ => U^(-(1/2 : ℝ))*((-t)^h+Y)*(-t)^(a+3/2-loss)/(U^h+Y)^2
    let theta := fun t : ℝ =>
      let s := -t
      let X := s^h
      s^(-(2 : ℝ)) + s^(-(1/2 : ℝ))*W^(-3*n)*min 1 ((Y/X)^2) +
        if Y < X then X⁻¹^2*(B*W^(2*n/h))^(-(1/2 : ℝ))*W^(n-1)*
          (s^(a+1)+s^(-(1/2 : ℝ))*W^(n-1)) else 0
    ∀ (f : ℝ → ℝ), ContinuousOn f (Icc u b) →
      (∀ t ∈ Icc u b, f t ≤ damping t*theta t) →
      let C := Ccurve^(loss/beta)*Cwidth^(n-3-loss/beta)/loss
      (∫ t in u..b, f t) ≤
        U^(-2-loss)+(2*C+B^(-(1/2 : ℝ))*(2+2*C))*W*U^(-(25/4 : ℝ)) := by
  intro U a h beta Y hCurve hWidth hSmall damping theta f cf hF C
  have hU : 0 < U := neg_pos.mpr (hub.trans_lt hb)
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have ha : 7/8 ≤ a := by
    have hd : 1/(2*n) ≤ (1/8 : ℝ) :=
      (div_le_iff₀ (by positivity : 0 < 2*n)).mpr (by linarith)
    dsimp only [a]
    linarith
  have hh : 0 < h := by dsimp only [h]; linarith
  let F0 := fun t : ℝ => U^(-(1/2 : ℝ))*((-t)^h+Y)*(-t)^(a-1/2-loss)/(U^h+Y)^2
  let F1 := fun t : ℝ => U^(-(1/2 : ℝ))/(U^h+Y)^2 *
      (((-t)^h+Y)*(-t)^h*(min 1 (Y/(-t)^h))^2)*(-t)^(-1-loss)
  let F2 := fun q t : ℝ => U^(-(1/2 : ℝ))*min 2 (((-t)^h+Y)/(-t)^h)*(-t)^q/(U^h+Y)^2
  let E := fun t : ℝ => W^(-(n/h))*(W^(n-1)*F2 (a+1/2-loss) t+W^(2*n-2)*F2 (-1-loss) t)
  have hs (t : ℝ) (ht : t ∈ Icc u b) : 0 < -t := neg_pos.mpr (ht.2.trans_lt hb)
  have cp (q : ℝ) : ContinuousOn (fun t : ℝ => (-t)^q) (Icc u b) :=
    continuousOn_id.neg.rpow_const (fun t ht => Or.inl (hs t ht).ne')
  have cF0 : ContinuousOn F0 (Icc u b) :=
    (((continuousOn_const.mul ((cp h).add continuousOn_const)).mul (cp _)).div_const _)
  have cF1 : ContinuousOn F1 (Icc u b) :=
    ((continuousOn_const.mul ((((cp h).add continuousOn_const).mul (cp h)).mul
      ((continuousOn_const.inf (continuousOn_const.div (cp h)
        (fun t ht => (Real.rpow_pos_of_pos (hs t ht) h).ne'))).pow 2))).mul (cp _))
  have cF2 (q : ℝ) : ContinuousOn (F2 q) (Icc u b) :=
    (((continuousOn_const.mul (continuousOn_const.inf (((cp h).add continuousOn_const).div
      (cp h) (fun t ht => (Real.rpow_pos_of_pos (hs t ht) h).ne')))).mul (cp q)).div_const _)
  have cE : ContinuousOn E (Icc u b) :=
    continuousOn_const.mul ((continuousOn_const.mul (cF2 _)).add (continuousOn_const.mul (cF2 _)))
  have hm0 : (∫ t in u..b, F0 t) ≤ U^(-2-loss) :=
    retained_lapse_pure_moment hub hb ha hY (by linarith)
  have hm1 : W^(-3*n)*(∫ t in u..b, F1 t) ≤ (2*C)*W*U^(-(25/4 : ℝ)) := by
    have hm := retained_lapse_middle_sharp hn hub hb hU1 hW hc hw hloss hloss1 hCurve hWidth hSmall
    refine hm.trans_eq ?_
    dsimp only [C]
    ring
  have hmE : (∫ t in u..b, E t) ≤ (2+2*C)*W*U^(-(25/4 : ℝ)) := by
    have int1 : IntervalIntegrable (fun t => W^(n-1)*F2 (a+1/2-loss) t) volume u b :=
      (continuousOn_const.mul (cF2 _)).intervalIntegrable_of_Icc hub
    have int2 : IntervalIntegrable (fun t => W^(2*n-2)*F2 (-1-loss) t) volume u b :=
      (continuousOn_const.mul (cF2 _)).intervalIntegrable_of_Icc hub
    dsimp only [E]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add int1 int2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hm := retained_lapse_regionII_capped_sharp hn hub hb hU1 hW hW1 hc hw hloss hloss1
      hCurve hWidth hSmall
    refine hm.trans_eq ?_
    dsimp only [C]
    ring
  have hpoint (t : ℝ) (ht : t ∈ Icc u b) :
      damping t*theta t ≤ F0 t+W^(-3*n)*F1 t+B^(-(1/2 : ℝ))*E t := by
    let s := -t
    let X := s^h
    have hs0 := hs t ht
    have hX : 0 < X := Real.rpow_pos_of_pos hs0 _
    have hD : 0 < U^h+Y := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hU _) hY
    have h0 : damping t*s^(-(2 : ℝ)) = F0 t := by
      dsimp only [damping,F0,s]
      rw [div_mul_eq_mul_div,mul_assoc (U^_ * ((-t)^h+Y)),← Real.rpow_add hs0]
      congr 3
      ring
    have hpow : s^(a+3/2-loss)*s^(-(1/2 : ℝ)) = X*s^(-1-loss) := by
      dsimp only [X,h]
      rw [← Real.rpow_add hs0,← Real.rpow_add hs0]
      congr 1
      ring
    have hmin : min 1 ((Y/X)^2) = (min 1 (Y/X))^2 := by
      by_cases H : 1 ≤ Y/X
      · rw [min_eq_left H,min_eq_left (one_le_pow₀ H),one_pow]
      · have H' := le_of_not_ge H
        have hsq : (Y/X)^2 ≤ 1 := by
          simpa only [one_pow] using (pow_le_pow_left₀ (div_nonneg hY hX.le) H' 2)
        rw [min_eq_right H',min_eq_right hsq]
    have h1 : damping t*(s^(-(1/2 : ℝ))*W^(-3*n)*min 1 ((Y/X)^2)) = W^(-3*n)*F1 t := by
      rw [hmin]
      dsimp only [damping,F1]
      change (U^(-(1/2 : ℝ))*(X+Y)*s^(a+3/2-loss)/(U^h+Y)^2)*
          (s^(-(1/2 : ℝ))*W^(-3*n)*(min 1 (Y/X))^2) =
        W^(-3*n)*(U^(-(1/2 : ℝ))/(U^h+Y)^2*((X+Y)*X*(min 1 (Y/X))^2)*s^(-1-loss))
      calc
        _ = (W^(-3*n)*(U^(-(1/2 : ℝ))/(U^h+Y)^2)*((X+Y)*(min 1 (Y/X))^2))*
              (s^(a+3/2-loss)*s^(-(1/2 : ℝ))) := by ring
        _ = _ := by rw [hpow]; ring
    have h2 : damping t*(if Y < X then X⁻¹^2*(B*W^(2*n/h))^(-(1/2 : ℝ))*W^(n-1)*
        (s^(a+1)+s^(-(1/2 : ℝ))*W^(n-1)) else 0) ≤ B^(-(1/2 : ℝ))*E t := by
      by_cases sat : Y < X
      · have hcap : min 2 ((X+Y)/X) = (X+Y)/X :=
          min_eq_right ((div_le_iff₀ hX).2 (by linarith only [sat]))
        have hscale : (B*W^(2*n/h))^(-(1/2 : ℝ)) = B^(-(1/2 : ℝ))*W^(-(n/h)) := by
          rw [Real.mul_rpow hB.le (by positivity), ← Real.rpow_mul hW.le]
          congr 2
          ring
        have hEa : s^(a+3/2-loss)*s^(a+1) = X*s^(a+1/2-loss) := by
          dsimp only [X,h]
          rw [← Real.rpow_add hs0,← Real.rpow_add hs0]
          congr 1
          ring
        have hWpow : W^(n-1)*W^(n-1) = W^(2*n-2) := by
          rw [← Real.rpow_add hW]
          congr 1
          ring
        rw [ite_eq_left sat,hscale]
        apply le_of_eq
        dsimp only [damping,E,F2]
        change (U^(-(1/2 : ℝ))*(X+Y)*s^(a+3/2-loss)/(U^h+Y)^2)*
            (X⁻¹^2*(B^(-(1/2 : ℝ))*W^(-(n/h)))*W^(n-1)*(s^(a+1)+s^(-(1/2 : ℝ))*W^(n-1))) =
          B^(-(1/2 : ℝ))*(W^(-(n/h))*(W^(n-1)*(U^(-(1/2 : ℝ))*min 2 ((X+Y)/X)*
            s^(a+1/2-loss)/(U^h+Y)^2)+W^(2*n-2)*(U^(-(1/2 : ℝ))*min 2 ((X+Y)/X)*
            s^(-1-loss)/(U^h+Y)^2)))
        rw [hcap,← hWpow]
        rw [show s^(a+1/2-loss) = (s^(a+3/2-loss)*s^(a+1))/X from
          (eq_div_iff hX.ne').2 (by rw [hEa]; ring)]
        rw [show s^(-1-loss) = (s^(a+3/2-loss)*s^(-(1/2 : ℝ)))/X from
          (eq_div_iff hX.ne').2 (by rw [hpow]; ring)]
        field_simp [hX.ne',hD.ne']
        <;> ring
      · rw [ite_eq_right sat,mul_zero]
        have hcap : 0 ≤ min 2 ((X+Y)/X) := le_min (by norm_num)
          (div_nonneg (add_nonneg hX.le hY) hX.le)
        dsimp only [E,F2]
        change 0 ≤ B^(-(1/2 : ℝ))*(W^(-(n/h))*(W^(n-1)*(U^(-(1/2 : ℝ))*min 2 ((X+Y)/X)*
            s^(a+1/2-loss)/(U^h+Y)^2)+W^(2*n-2)*(U^(-(1/2 : ℝ))*min 2 ((X+Y)/X)*
            s^(-1-loss)/(U^h+Y)^2)))
        positivity
    change damping t*(s^(-(2 : ℝ)) + s^(-(1/2 : ℝ))*W^(-3*n)*min 1 ((Y/X)^2) +
        if Y < X then X⁻¹^2*(B*W^(2*n/h))^(-(1/2 : ℝ))*W^(n-1)*
          (s^(a+1)+s^(-(1/2 : ℝ))*W^(n-1)) else 0) ≤ _
    rw [mul_add,mul_add,h0,h1]
    exact add_le_add_right h2 _
  have cmid : ContinuousOn (fun t => W^(-3*n)*F1 t) (Icc u b) := continuousOn_const.mul cF1
  have cend : ContinuousOn (fun t => B^(-(1/2 : ℝ))*E t) (Icc u b) := continuousOn_const.mul cE
  have csum : ContinuousOn (fun t => F0 t+W^(-3*n)*F1 t) (Icc u b) := cF0.add cmid
  calc
    _ ≤ ∫ t in u..b, F0 t+W^(-3*n)*F1 t+B^(-(1/2 : ℝ))*E t :=
      intervalIntegral.integral_mono_on hub (cf.intervalIntegrable_of_Icc hub)
        (((cF0.add cmid).add cend).intervalIntegrable_of_Icc hub)
        (fun t ht => (hF t ht).trans (hpoint t ht))
    _ = (∫ t in u..b, F0 t)+W^(-3*n)*(∫ t in u..b, F1 t)+
        B^(-(1/2 : ℝ))*(∫ t in u..b, E t) := by
      rw [intervalIntegral.integral_add (csum.intervalIntegrable_of_Icc hub)
        (cend.intervalIntegrable_of_Icc hub),intervalIntegral.integral_add
        (cF0.intervalIntegrable_of_Icc hub) (cmid.intervalIntegrable_of_Icc hub)]
      simp only [intervalIntegral.integral_const_mul]
    _ ≤ _ := (add_le_add (add_le_add hm0 hm1)
      (mul_le_mul_of_nonneg_left hmE (by positivity))).trans_eq (by ring)

end CriticalCollapse.RiiEps
