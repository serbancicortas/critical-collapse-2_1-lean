module

public import CriticalCollapse.Proofs.RiiEps.RetainedWholeMoment
public import CriticalCollapse.Proofs.RiiEps.RetainedWholeTransversal
public import CriticalCollapse.Proofs.RiiEps.RetainedWholeCubic
public import CriticalCollapse.Proofs.RiiEps.RetainedSaturationSplit

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory RiiEps

/-- The sharp integrals of the first three C-AQ source terms with the model propagator.
Only the outgoing terms pay the outgoing power loss. -/
theorem d2sharp_forcing_integral {n loss outLoss Cw : ℝ}
    (hn : 4 ≤ n) (hCw : 0 < Cw) (hloss : 0 ≤ loss) (hout : outLoss ≤ 1/8) :
    let h := 3-1/(2*n)
    let β := h/(2*n)
    loss ≤ β/8 →
    ∃ C > 0, ∀ u b W : ℝ, u ≤ b → b < 0 → -u ≤ 1 → 0 < W → W ≤ 1 →
      W ≤ Cw*(-b)^β → W ≤ Cw*(-u)^β →
      let Y := W^(2*n-1)
      let M := fun t : ℝ => Real.sqrt ((-t)/(-u))*(((-t)^h+Y)/((-u)^h+Y))^2
      let J := fun t : ℝ => (-t)^(-3-loss) +
        W^(-outLoss)*(W^(-n)*((-t)^(-5/2-loss)*min 1 (Y/(-t)^h)))+
        W^(-outLoss)*(W^(-3*n)*(-t)^(-3/2-loss)*
          min 1 ((-t)^h/Y)*(min 1 (Y/(-t)^h))^3)
      ContinuousOn J (Icc u b) ∧
      (∫ t in u..b, M t * J t) ≤ C*((-u)^(-2-loss)+W*(-u)^(-(25/4 : ℝ))) := by
  intro h β hsmall
  let C₁ := 2*Cw^((3/2+loss)/β)
  let C₂ := 2+2*Cw^((1+loss)/β)*Cw^(n-3)
  let C₃ := 16*Cw^(loss/β)*Cw^(n-3-(outLoss+loss/β))
  let C := 2+C₁+C₂+C₃
  have hn0 : 0 < n := by linarith
  have hβ1 : β ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*n)).2
    dsimp [h]
    linarith [show 0 ≤ 1/(2*n) by positivity]
  have hloss8 : loss ≤ 1/8 := by linarith
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  refine ⟨C,by dsimp only [C]; linarith,?_⟩
  intro u b W hub hb hu1 hW hW1 hcurve hwidth Y M J
  have hU : 0 < -u := neg_pos.mpr (hub.trans_lt hb)
  have hs (t : ℝ) (ht : t ∈ Icc u b) : 0 < -t := neg_pos.mpr (ht.2.trans_lt hb)
  have cp (q : ℝ) : ContinuousOn (fun t : ℝ => (-t)^q) (Icc u b) :=
    continuousOn_id.neg.rpow_const (fun t ht => Or.inl (hs t ht).ne')
  have cM : ContinuousOn M (Icc u b) :=
    (continuousOn_id.neg.div_const _).sqrt.mul
      ((((cp h).add continuousOn_const).div_const _).pow 2)
  have cIn : ContinuousOn (fun t : ℝ => min 1 ((-t)^h/Y)) (Icc u b) :=
    continuousOn_const.inf ((cp h).div_const _)
  have cOut : ContinuousOn (fun t : ℝ => min 1 (Y/(-t)^h)) (Icc u b) :=
    continuousOn_const.inf (continuousOn_const.div (cp h)
      (fun t ht => (Real.rpow_pos_of_pos (hs t ht) _).ne'))
  let J₁ := fun t : ℝ => M t*(-t)^(-3-loss)
  let J₂ := fun t : ℝ => W^(-n)*(M t*(-t)^(-5/2-loss)*min 1 (Y/(-t)^h))
  let J₃ := fun t : ℝ => M t*(W^(-3*n)*(-t)^(-3/2-loss)*
    min 1 ((-t)^h/Y)*(min 1 (Y/(-t)^h))^3)
  have cJ₁ : ContinuousOn J₁ (Icc u b) := cM.mul (cp _)
  have cJ₂ : ContinuousOn J₂ (Icc u b) :=
    continuousOn_const.mul ((cM.mul (cp _)).mul cOut)
  have cJ₃ : ContinuousOn J₃ (Icc u b) :=
    cM.mul (((continuousOn_const.mul (cp _)).mul cIn).mul (cOut.pow 3))
  have cJ : ContinuousOn J (Icc u b) :=
    ((cp _).add (continuousOn_const.mul (continuousOn_const.mul ((cp _).mul cOut)))).add
      (continuousOn_const.mul (((continuousOn_const.mul (cp _)).mul cIn).mul (cOut.pow 3)))
  have h₁ : (∫ t in u..b, J₁ t) ≤ 2*(-u)^(-2-loss)+C₁*W*(-u)^(-(25/4 : ℝ)) :=
    retained_whole_j1_sharp hn hub hb hu1 hW hW1 hCw hloss hloss8 hcurve
  have h₂ : W^(-outLoss)*(∫ t in u..b, J₂ t) ≤ C₂*W*(-u)^(-(25/4 : ℝ)) :=
    retained_whole_j2_sharp hn hub hb hu1 hW hW1 hCw hCw hloss hloss8 hout hcurve hwidth
  have h₃ : W^(-outLoss)*(∫ t in u..b, J₃ t) ≤ C₃*W*(-u)^(-(25/4 : ℝ)) :=
    retained_whole_j3_cubic_sharp hn hub hb hu1 hW hCw hCw hloss hout hsmall hcurve hwidth
  refine ⟨cJ,?_⟩
  have eJ : (fun t => M t*J t) =
      fun t => (J₁ t+W^(-outLoss)*J₂ t)+W^(-outLoss)*J₃ t := by
    funext t
    dsimp only [J,J₁,J₂,J₃]
    ring
  have i₁ : IntervalIntegrable J₁ volume u b := cJ₁.intervalIntegrable_of_Icc hub
  have i₂ : IntervalIntegrable (fun t => W^(-outLoss)*J₂ t) volume u b :=
    (cJ₂.const_mul (W^(-outLoss))).intervalIntegrable_of_Icc hub
  have i₃ : IntervalIntegrable (fun t => W^(-outLoss)*J₃ t) volume u b :=
    (cJ₃.const_mul (W^(-outLoss))).intervalIntegrable_of_Icc hub
  simp only [eJ]
  rw [intervalIntegral.integral_add (i₁.add i₂) i₃,intervalIntegral.integral_add i₁ i₂]
  simp only [intervalIntegral.integral_const_mul]
  calc
    _ ≤ (2*(-u)^(-2-loss)+C₁*W*(-u)^(-(25/4 : ℝ)))+
          C₂*W*(-u)^(-(25/4 : ℝ))+C₃*W*(-u)^(-(25/4 : ℝ)) :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ = 2*(-u)^(-2-loss)+(C₁+C₂+C₃)*(W*(-u)^(-(25/4 : ℝ))) := by ring
    _ ≤ C*((-u)^(-2-loss)+W*(-u)^(-(25/4 : ℝ))) := by
      have h₄ : 2 ≤ C := by dsimp only [C]; linarith
      have h₅ : C₁+C₂+C₃ ≤ C := by dsimp only [C]; linarith
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right h₄ (by positivity))
        (mul_le_mul_of_nonneg_right h₅ (by positivity))

end CriticalCollapse.Cond
