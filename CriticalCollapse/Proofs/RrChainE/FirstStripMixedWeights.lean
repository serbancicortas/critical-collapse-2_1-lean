module

public import CriticalCollapse.Proofs.RrChainE.FirstStripMixedBulk

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.7–2.8, (b2) and (q1)).
Both mixed terms use the same incoming energy on each matching-curve
slice. The negative powers are evaluated at the curve and the positive
power at the incoming boundary. -/
theorem rr64c1_mixedWeightsOnSlice {u b a Y Pexp E : ℝ} {Q : ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (ha : a ∈ Icc (0:ℝ) 1)
    (hQ : ContinuousOn Q (Icc u b))
    (hEnergy : (∫ x in u..b, |x|^a*(Q x)^2) ≤ E) :
    (∫ x in u..b, (|Y|^Pexp*|x|^(-1 : ℝ)+|x|^(2*a+3))*(Q x)^2) ≤
      (|Y|^Pexp*|b|^(-1-a)+|u|^(a+3))*E ∧
    (∫ x in u..b, |x|^(2*a-1)*(Q x)^2) ≤ |b|^(a-1)*E := by
  have hRange (x : ℝ) (hx : x ∈ Icc u b) : |b| ≤ |x| ∧ |x| ≤ |u| := by
    rw [abs_of_neg hb, abs_of_neg (hx.2.trans_lt hb), abs_of_neg (hub.trans_lt hb)]
    exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩
  have hb0 := abs_pos.mpr hb.ne
  have hx0 (x : ℝ) (hx : x ∈ Icc u b) := hb0.trans_le (hRange x hx).1
  have hPower (p : ℝ) : ContinuousOn (fun x : ℝ => |x|^p) (Icc u b) :=
    continuous_abs.continuousOn.rpow_const (fun x hx => Or.inl (hx0 x hx).ne')
  have hWeighted := (hPower a).mul (hQ.pow 2)
  let Cb := |Y|^Pexp*|b|^(-1-a)+|u|^(a+3)
  let Cq := |b|^(a-1)
  have hB : (∫ x in u..b, (|Y|^Pexp*|x|^(-1 : ℝ)+|x|^(2*a+3))*(Q x)^2) ≤
      ∫ x in u..b, Cb*(|x|^a*(Q x)^2) := by
    apply intervalIntegral.integral_mono_on hub
      (((((hPower (-1)).const_mul _).add (hPower _)).mul (hQ.pow 2)).intervalIntegrable_of_Icc hub)
      ((hWeighted.const_mul _).intervalIntegrable_of_Icc hub)
    intro x hx
    change (|Y|^Pexp*|x|^(-1 : ℝ)+|x|^(2*a+3))*(Q x)^2 ≤
      Cb*(|x|^a*(Q x)^2)
    have hLeft : |x|^(-1-a) ≤ |b|^(-1-a) :=
      Real.rpow_le_rpow_of_nonpos hb0 (hRange x hx).1 (by linarith [ha.1])
    have hRight : |x|^(a+3) ≤ |u|^(a+3) :=
      Real.rpow_le_rpow (abs_nonneg x) (hRange x hx).2 (by linarith [ha.1])
    have hRewrite₁ : |x|^(-1 : ℝ) = |x|^(-1-a)*|x|^a := by
      rw [← Real.rpow_add (hx0 x hx), show -1-a+a = -1 by ring]
    have hRewrite₂ : |x|^(2*a+3) = |x|^(a+3)*|x|^a := by
      rw [← Real.rpow_add (hx0 x hx), show a+3+a = 2*a+3 by ring]
    rw [hRewrite₁,hRewrite₂]
    calc
      _ = (|Y|^Pexp*|x|^(-1-a)+|x|^(a+3))*(|x|^a*(Q x)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hLeft (by positivity)) hRight) (by positivity)
  have hQ1 : (∫ x in u..b, |x|^(2*a-1)*(Q x)^2) ≤ ∫ x in u..b, Cq*(|x|^a*(Q x)^2) := by
    apply intervalIntegral.integral_mono_on hub
      (((hPower _).mul (hQ.pow 2)).intervalIntegrable_of_Icc hub)
      ((hWeighted.const_mul _).intervalIntegrable_of_Icc hub)
    intro x hx
    change |x|^(2*a-1)*(Q x)^2 ≤ Cq*(|x|^a*(Q x)^2)
    have hRewrite : |x|^(2*a-1) = |x|^(a-1)*|x|^a := by
      rw [← Real.rpow_add (hx0 x hx), show a-1+a = 2*a-1 by ring]
    rw [hRewrite,mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hb0 (hRange x hx).1 (by linarith [ha.2])) (by positivity)
  rw [intervalIntegral.integral_const_mul] at hB hQ1
  exact ⟨hB.trans (mul_le_mul_of_nonneg_left hEnergy (by dsimp [Cb]; positivity)),
    hQ1.trans (mul_le_mul_of_nonneg_left hEnergy (by dsimp [Cq]; positivity))⟩

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.7–2.8, (b2) and (q1)).
Integrating the two mixed squared weights yields their uniform
incoming power gains, including the regular radius term of (b2). -/
theorem rr64c1_mixedWeightsOnTriangle {n : ℕ} (hn : 4 ≤ n)
    {a K k : ℝ} (ha : a = 1-1/(2*(n : ℝ))) (hK : 0 < K) (hk : 0 < k) :
    let beta := (a+2)*(1-a)
    ∃ C > 0, ∀ {u A B E : ℝ} {uCurve : ℝ → ℝ} {Q : ℝ × ℝ → ℝ},
      A ≤ B → B < 0 → 0 < |u| → |u| ≤ 1 → 0 ≤ E → |A| ≤ K*|u|^beta →
      ContinuousOn uCurve (Icc A B) →
      (∀ y ∈ Icc A B, u ≤ uCurve y ∧ uCurve y < 0 ∧ k*|y|^(1/beta) ≤ |uCurve y|) →
      (∀ y ∈ Icc A B, ContinuousOn (fun x => Q (x,y)) (Icc u (uCurve y))) →
      (∀ y ∈ Icc A B, (∫ x in u..uCurve y, |x|^a*(Q (x,y))^2) ≤ E) →
      let b2 := fun y => ∫ x in u..uCurve y,
        (|y|^(4*(n : ℝ)-2)*|x|^(-1 : ℝ)+|x|^(2*a+3))*(Q (x,y))^2
      let q1 := fun y => ∫ x in u..uCurve y, |x|^(2*a-1)*(Q (x,y))^2
      IntervalIntegrable b2 volume A B → IntervalIntegrable q1 volume A B →
      (∫ y in A..B, b2 y) ≤ C*E*|u|^((a+1)^2) ∧
      (∫ y in A..B, q1 y) ≤ C*E*|u|^(1-a^2) := by
  intro beta
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have haRange : a ∈ Icc (0:ℝ) 1 := by
    change 0 ≤ a ∧ a ≤ 1
    rw [ha]
    constructor
    · exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).2 (by linarith))
    · linarith [show 0 ≤ 1/(2*(n : ℝ)) by positivity]
  have hBeta : 0 ≤ beta := mul_nonneg (by linarith [haRange.1]) (by linarith [haRange.2])
  obtain ⟨C,hC,H⟩ := rr64c1_mixedBulkCurvePowers hn ha hK hk
  refine ⟨C+K,by positivity,?_⟩
  intro u A B E uCurve Q hAB hB hU hU1 hE hWidth hCurve hSlice hQ hEnergy b2 q1 hb2 hq1
  let Tb := fun y => |y|^(4*(n : ℝ)-2)*|uCurve y|^(-1-a)
  let Tq := fun y => |uCurve y|^(a-1)
  have hPow (e : ℝ) : ContinuousOn (fun y => |uCurve y|^e) (Icc A B) :=
    hCurve.abs.rpow_const (fun y hy => Or.inl (abs_pos.mpr (hSlice y hy).2.1.ne).ne')
  have hTb : ContinuousOn Tb (Icc A B) :=
    (continuous_abs.continuousOn.rpow_const
      (fun y hy => Or.inl (abs_pos.mpr (hy.2.trans_lt hB).ne).ne')).mul (hPow _)
  have hTq : ContinuousOn Tq (Icc A B) := hPow _
  have hKernel := H hAB hB hU hWidth hCurve.abs (fun y hy => (hSlice y hy).2.2)
  have hS (y : ℝ) (hy : y ∈ Icc A B) :=
    rr64c1_mixedWeightsOnSlice (Y := y) (Pexp := 4*(n : ℝ)-2) (hSlice y hy).1
      (hSlice y hy).2.1 haRange (hQ y hy) (hEnergy y hy)
  have hbCmp : (∫ y in A..B, b2 y) ≤ ∫ y in A..B, (Tb y+|u|^(a+3))*E :=
    intervalIntegral.integral_mono_on hAB hb2
      (((hTb.add continuousOn_const).mul_const _).intervalIntegrable_of_Icc hAB)
      (fun y hy => (hS y hy).1)
  have hqCmp : (∫ y in A..B, q1 y) ≤ ∫ y in A..B, Tq y*E :=
    intervalIntegral.integral_mono_on hAB hq1
      ((hTq.mul_const _).intervalIntegrable_of_Icc hAB) (fun y hy => (hS y hy).2)
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add
    (hTb.intervalIntegrable_of_Icc hAB) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hbCmp
  rw [intervalIntegral.integral_mul_const] at hqCmp
  have hLen : B-A ≤ K*|u|^beta := by
    refine (show B-A ≤ |A| by rw [abs_of_neg (hAB.trans_lt hB)]; linarith).trans hWidth
  have hRegular : (B-A)*|u|^(a+3) ≤ K*|u|^((a+1)^2) := by
    have hGap : (a+1)^2 ≤ beta+(a+3) := by
      nlinarith only [hBeta,haRange.2,mul_nonneg haRange.1 (sub_nonneg.mpr haRange.2)]
    calc
      _ ≤ K*|u|^beta*|u|^(a+3) := mul_le_mul_of_nonneg_right hLen (by positivity)
      _ = K*|u|^(beta+(a+3)) := by rw [mul_assoc, ← Real.rpow_add hU]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hU hU1 hGap) hK.le
  have hbFinal := add_le_add hKernel.1 hRegular
  have hqFinal := mul_le_mul_of_nonneg_right hKernel.2 hE
  constructor
  · exact hbCmp.trans ((mul_le_mul_of_nonneg_right hbFinal hE).trans_eq (by ring))
  · apply hqCmp.trans (hqFinal.trans _)
    calc
      _ = C*(E*|u|^(1-a^2)) := by ring
      _ ≤ (C+K)*(E*|u|^(1-a^2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

end CriticalCollapse.RrChainE
