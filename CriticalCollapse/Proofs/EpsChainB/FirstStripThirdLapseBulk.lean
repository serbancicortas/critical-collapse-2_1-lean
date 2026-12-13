module

public import CriticalCollapse.Proofs.RrChainD.PowerIntegrals

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set MeasureTheory

/-- RR-64-B2, RR-64-B-C23 §5.3. Integration of the third-lapse source
terms that do not involve the pure third scalar jet. The negative power
is integrated at the matching endpoint before using the width condition. -/
theorem firstStrip_thirdLapseBulkIntegral {u b W a m K C : ℝ} {g : ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hu : |u| ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (ha : 0 ≤ a) (hm : 2 ≤ m) (hC : 0 ≤ C)
    (hCurve : W^m*|b|^(-1:ℝ) ≤ K)
    (hg : IntervalIntegrable g volume u b)
    (hRows : ∀ t ∈ Icc u b, |g t| ≤ C*
      (|t|^(3*a+2)+W^(m-2)*|b|^(-(1/2):ℝ)*|t|^a+
        W^(m-2)*|t|^(a-1/2)+W^(2*m-3)*|t|^(-2:ℝ))) :
    |∫ t in u..b, g t| ≤ C*(4+Real.sqrt K)*
      (|u|^(3*a+3)+W^(m-2)*|b|^(-(1/2):ℝ)) := by
  let Q := W^(m-2)*|b|^(-(1/2):ℝ)
  let U := |u|^(3*a+3)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hT : 0 < |b| := abs_pos.mpr hb.ne
  have hT₁ : |b| ≤ 1 := by
    have H : |b| ≤ |u| := by rw [abs_of_neg hb,abs_of_neg (hub.trans_lt hb)]; exact neg_le_neg hub
    exact H.trans hu
  have hQlow : W^(m-2) ≤ Q := by
    have H := Real.rpow_le_rpow_of_exponent_ge hT hT₁
      (show -(1/2:ℝ) ≤ 0 by norm_num)
    rw [Real.rpow_zero] at H
    exact le_mul_of_one_le_right (by positivity) H
  have root : W^(m/2)*|b|^(-(1/2):ℝ) ≤ Real.sqrt K := by
    have H := Real.sqrt_le_sqrt hCurve
    rw [Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
      ← Real.rpow_mul hW.le,← Real.rpow_mul hT.le] at H
    rw [show m*(1/2:ℝ) = m/2 by ring,show (-1:ℝ)*(1/2) = -(1/2) by norm_num] at H
    exact H
  have negWeight : W^(2*m-3)*|b|^(-1:ℝ) ≤ Real.sqrt K*Q := by
    have H : W^(m-1)*|b|^(-(1/2):ℝ) ≤ Real.sqrt K := by
      apply le_trans _ root
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hW hW₁ (by linarith)) (by positivity)
    calc
      _ = (W^(m-1)*|b|^(-(1/2):ℝ))*Q := by
        dsimp [Q]
        rw [mul_mul_mul_comm,← Real.rpow_add hW,← Real.rpow_add hT]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right H hQ
  have posInt (q : ℝ) (hq : -(1/2:ℝ) ≤ q) :
      (∫ t in u..b, |t|^q) ≤ 2*|u|^(q+1) := by
    have H := RrChainD.strip2_powerIntegralUpper hub hb (p := q) (by linarith)
    apply H.trans
    have hp : 0 < q+1 := by linarith
    exact (div_le_iff₀ hp).2 (by nlinarith [Real.rpow_nonneg (abs_nonneg u) (q+1)])
  have h₁ : (∫ t in u..b, |t|^(3*a+2)) ≤ U := by
    have H := RrChainD.strip2_powerIntegralUpper hub hb (p := 3*a+2) (by linarith)
    rw [show 3*a+2+1=3*a+3 by ring] at H
    exact H.trans (div_le_self hU (by linarith))
  have h₂ : (∫ t in u..b, |t|^a) ≤ 1 := by
    have H := RrChainD.strip2_powerIntegralUpper hub hb (p := a) (by linarith)
    exact H.trans ((div_le_self (by positivity) (by linarith)).trans
      (Real.rpow_le_one (abs_nonneg u) hu (by linarith)))
  have h₃ : (∫ t in u..b, |t|^(a-1/2)) ≤ 2 := by
    apply (posInt (a-1/2) (by linarith)).trans
    have H := Real.rpow_le_one (abs_nonneg u) hu (show 0 ≤ a-1/2+1 by linarith)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H (show 0 ≤ (2:ℝ) by norm_num)
  have h₄ : (∫ t in u..b, |t|^(-2:ℝ)) ≤ |b|^(-1:ℝ) := by
    have H := RrChainD.strip2_powerIntegralLowerScale hub hb (p := -2) (by norm_num)
    simpa only [show (-2:ℝ)+1 = -1 by norm_num,neg_neg,div_one] using H
  have i₁ := RrChainD.strip2_powerIntegrable hub hb (3*a+2)
  have i₂ := (RrChainD.strip2_powerIntegrable hub hb a).const_mul Q
  have i₃ := (RrChainD.strip2_powerIntegrable hub hb (a-1/2)).const_mul (W^(m-2))
  have i₄ := (RrChainD.strip2_powerIntegrable hub hb (-2)).const_mul (W^(2*m-3))
  calc
    _ ≤ ∫ t in u..b, |g t| := intervalIntegral.abs_integral_le_integral_abs hub
    _ ≤ ∫ t in u..b, C*(|t|^(3*a+2)+Q*|t|^a+
          W^(m-2)*|t|^(a-1/2)+W^(2*m-3)*|t|^(-2:ℝ)) :=
      intervalIntegral.integral_mono_on hub hg.abs
        ((((i₁.add i₂).add i₃).add i₄).const_mul C) hRows
    _ ≤ C*(U+Q+W^(m-2)*2+Real.sqrt K*Q) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
        ((i₁.add i₂).add i₃) i₄,intervalIntegral.integral_add (i₁.add i₂) i₃,
        intervalIntegral.integral_add i₁ i₂]
      simp only [intervalIntegral.integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ hC
      exact add_le_add
        (add_le_add (add_le_add h₁ (by simpa using mul_le_mul_of_nonneg_left h₂ hQ))
          (mul_le_mul_of_nonneg_left h₃ (by positivity)))
        ((mul_le_mul_of_nonneg_left h₄ (by positivity)).trans negWeight)
    _ ≤ C*(4+Real.sqrt K)*(U+Q) := by
      have H : 0 ≤ (3+Real.sqrt K)*U+Q := by positivity
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      nlinarith only [H,hQlow]

end CriticalCollapse.EpsChainB
