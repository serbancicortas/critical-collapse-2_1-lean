module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdScalarBulkRows
public import CriticalCollapse.Proofs.RrChainD.PowerIntegrals

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set MeasureTheory DoubleNull

/-- RR-64-B2, RR-64-B-C23 §5.2. Integrate the twice-commuted
scalar source on the segment from the matching curve. The two
positive exponents use the current time and the negative exponent
uses the matching time, yielding the three required bulk scales. -/
theorem firstStrip_thirdScalarBulk {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ u b v W a m C K : ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hcl : D ⊆ closure (interior D))
    (hr : ∀ q ∈ D, 0 < r q)
    (hub : u ≤ b) (hb : b < 0) (hu : |u| ≤ 1)
    (hW : 0 < W) (hW₁ : W ≤ 1) (ha : 0 ≤ a) (hm : 2 ≤ m)
    (hC : 1 ≤ C) (hK : 0 ≤ K) (hCurve : W^m*|b|^(-1:ℝ) ≤ K)
    (hSeg : ∀ t ∈ Icc u b, (t,v) ∈ D) :
    let U := partialU D
    let V := partialV D
    let B := max 32 (C*(1+K))
    let k := max 1 (Real.sqrt K)
    (∀ t ∈ Icc u b,
      let X := |t|
      X/4 ≤ r (t,v) ∧
      |V r (t,v)| ≤ C*(X^(a+2)+W^(2*m-1)) ∧
      |V (V r) (t,v)| ≤ C*(X^(2*a+3)+X^(a+2)*(W^(m-1)*|b|^(-(1/2):ℝ))+W^(2*m-2)) ∧
      |V (V (V r)) (t,v)| ≤ C*(X^(3*a+4)+X^(a+2)*(W^(m-2)*|b|^(-(1/2):ℝ))+W^(2*m-3)) ∧
      |U φ (t,v)| ≤ C*X^(-1:ℝ) ∧
      |U (V φ) (t,v)| ≤ C*(X^a+W^(m-1)*X^(-(3/2):ℝ)) ∧
      |U (V (V φ)) (t,v)| ≤ C*(X^(2*a+1)+W^(m-2)*X^(-(3/2):ℝ))) →
    |∫ t in u..b, V (V (fun q => (1/2:ℝ)*(r q)^(-1/2:ℝ)*V r q*U φ q)) (t,v)| ≤
      2*(B^5*(8*k+6*(3+k)+1))*
        (|u|^(3*a+7/2)+W^(2*m-3)*|b|^(-1:ℝ)+W^(m-2)*|b|^(-(1/2):ℝ)*|u|^(a+3/2)) := by
  intro U V B k hRows
  let f := fun q => (1/2:ℝ)*(r q)^(-1/2:ℝ)*V r q*U φ q
  let L := B^5*(8*k+6*(3+k)+1)
  let Q := W^(m-2)*|b|^(-(1/2):ℝ)
  let R := W^(2*m-3)
  have hL : 0 ≤ L := by dsimp [L,B,k]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hr₂ : ContDiffOn ℝ 2 r D := hSol.2.2.2.1.of_le (by norm_num)
  have hd := hSol.2.1
  have hf : ContDiffOn ℝ 2 f D :=
    ((contDiffOn_const.mul (hr₂.rpow_const_of_ne (fun q hq => (hr q hq).ne'))).mul
      (contDiffOn_partialV (n := 2) (hSol.2.2.2.1.of_le (by norm_num)) hd)).mul
      (contDiffOn_partialU (n := 2) hSol.2.2.2.2.1 hd)
  have hVVf := contDiffOn_partialV (n := 0) (contDiffOn_partialV (n := 1) hf hd) hd
  have hInt : IntervalIntegrable (fun t => V (V f) (t,v)) volume u b :=
    (hVVf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hSeg)
      |>.intervalIntegrable_of_Icc hub
  have hPoint (t) (ht : t ∈ Icc u b) :
      |V (V f) (t,v)| ≤ L*(|t|^(3*a+5/2)+Q*|t|^(a+1/2)+R*|t|^(-(3/2):ℝ)) := by
    have htn := ht.2.trans_lt hb
    have ht₁ : |t| ≤ 1 := by
      have H : |t| ≤ |u| := by rw [abs_of_neg htn,abs_of_neg (hub.trans_lt hb)]; exact neg_le_neg ht.1
      exact H.trans hu
    have hbt : |b| ≤ |t| := by rw [abs_of_neg hb,abs_of_neg htn]; exact neg_le_neg ht.2
    obtain ⟨hrl,hrv,hrvv,hrvvv,hpu,hpuv,hpuvv⟩ := hRows t ht
    exact firstStrip_thirdScalarBulkRows hSol hcl hr (hSeg t ht) (abs_pos.mpr htn.ne)
      ht₁ hW hW₁ (abs_pos.mpr hb.ne) hbt ha hm hK hC hCurve hrl hrv hrvv hrvvv hpu hpuv hpuvv
  have i₁ := RrChainD.strip2_powerIntegrable hub hb (3*a+5/2)
  have i₂ := (RrChainD.strip2_powerIntegrable hub hb (a+1/2)).const_mul Q
  have i₃ := (RrChainD.strip2_powerIntegrable hub hb (-(3/2):ℝ)).const_mul R
  have hPos {s : ℝ} (hs : 0 ≤ s) :
      (∫ t in u..b, |t|^s) ≤ |u|^(s+1) :=
    (RrChainD.strip2_powerIntegralUpper hub hb (by linarith)).trans
      (div_le_self (by positivity) (by linarith))
  have h₁ : (∫ t in u..b, |t|^(3*a+5/2)) ≤ |u|^(3*a+7/2) := by
    simpa only [show 3*a+5/2+1=3*a+7/2 by ring] using hPos (show 0 ≤ 3*a+5/2 by linarith)
  have h₂ : (∫ t in u..b, |t|^(a+1/2)) ≤ |u|^(a+3/2) := by
    simpa only [show a+1/2+1=a+3/2 by ring] using hPos (show 0 ≤ a+1/2 by linarith)
  have h₃ : (∫ t in u..b, |t|^(-(3/2):ℝ)) ≤ 2*|b|^(-1:ℝ) := by
    have H := RrChainD.strip2_powerIntegralLowerScale hub hb (p := -(3/2)) (by norm_num)
    rw [show -(3/2:ℝ)+1=-(1/2) by norm_num] at H
    have hT : 0 < |b| := abs_pos.mpr hb.ne
    have hT₁ : |b| ≤ 1 := by
      have H' : |b| ≤ |u| := by rw [abs_of_neg hb,abs_of_neg (hub.trans_lt hb)]; exact neg_le_neg hub
      exact H'.trans hu
    apply H.trans
    rw [show -(-(1/2:ℝ))=1/2 by norm_num, show (|b|^(-(1/2):ℝ))/(1/2)=2*|b|^(-(1/2):ℝ) by ring]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by norm_num)) (by norm_num)
  change |∫ t in u..b, V (V f) (t,v)| ≤ _
  calc
    _ ≤ ∫ t in u..b, |V (V f) (t,v)| := intervalIntegral.abs_integral_le_integral_abs hub
    _ ≤ ∫ t in u..b, L*(|t|^(3*a+5/2)+Q*|t|^(a+1/2)+R*|t|^(-(3/2):ℝ)) :=
      intervalIntegral.integral_mono_on hub hInt.abs (((i₁.add i₂).add i₃).const_mul L) hPoint
    _ ≤ L*(|u|^(3*a+7/2)+Q*|u|^(a+3/2)+R*(2*|b|^(-1:ℝ))) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (i₁.add i₂) i₃,
        intervalIntegral.integral_add i₁ i₂]
      simp only [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁
        (mul_le_mul_of_nonneg_left h₂ hQ)) (mul_le_mul_of_nonneg_left h₃ hR)) hL
    _ ≤ 2*L*(|u|^(3*a+7/2)+R*|b|^(-1:ℝ)+Q*|u|^(a+3/2)) := by
      have H : 0 ≤ L*(|u|^(3*a+7/2)+Q*|u|^(a+3/2)) := by positivity
      nlinarith only [H]

end CriticalCollapse.EpsChainB
