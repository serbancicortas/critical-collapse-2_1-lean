module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdLapseCoefficient

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set MeasureTheory

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.3. Subtracting the leading scalar
term leaves the integrated oscillation, the matching trace error,
and the error in the incoming coefficient, all on the same segment. -/
theorem firstStrip_thirdLapseScalarIntegral {u b W m a α K A E T B S₀ : ℝ}
    {P S : ℝ → ℝ} {p : ℝ}
    (hub : u ≤ b) (hb : b < 0) (hu : |u| ≤ 1) (hW : 0 < W)
    (ha : 0 ≤ a) (hα : (13/8:ℝ) ≤ α)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hE : 0 ≤ E) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hCurve₁ : W^(m-1) ≤ K*|b|) (hCurve₂ : |b|^(2-α) ≤ K*W)
    (hP : ContinuousOn P (Icc u b)) (hS : ContinuousOn S (Icc u b))
    (hCoef : ∀ t ∈ Icc u b, |P t| ≤ A*|t|^(-(3/2):ℝ))
    (hCoefErr : ∀ t ∈ Icc u b, |P t-p*|t|^(-(3/2):ℝ)| ≤ E*|t|^(1/2-α))
    (hOsc : ∀ t ∈ Icc u b, |S t-S b| ≤ B*
      (|t|^(3*a+7/2)+W^(2*m-3)*|b|^(-1:ℝ)+W^(m-2)*|b|^(-(1/2):ℝ)*|t|^(a+3/2)))
    (hTrace : |S b-S₀| ≤ T*W^(m-2)) (hLead : |S₀| ≤ T*W^(m-3)) :
    |(∫ t in u..b, P t*S t)-(p*S₀)*(∫ t in u..b, |t|^(-(3/2):ℝ))| ≤
      (A*B*(1+2*K)+2*A*T+8*E*T*K)*
        (|u|^(3*a+3)+W^(m-2)*|b|^(-(1/2):ℝ)) := by
  let o := fun t => P t*(S t-S b)
  let q := fun t => P t*(S b-S₀)
  let e := fun t => P t-p*|t|^(-(3/2):ℝ)
  let j := fun t : ℝ => |t|^(-(3/2):ℝ)
  let I := W^(m-2)*|b|^(-(1/2):ℝ)
  let J := |u|^(3*a+3)
  have hj := RrChainD.strip2_powerIntegrable hub hb (-(3/2):ℝ)
  have hp : IntervalIntegrable P volume u b := hP.intervalIntegrable_of_Icc hub
  have ho : IntervalIntegrable o volume u b :=
    (hP.mul (hS.sub continuousOn_const)).intervalIntegrable_of_Icc hub
  have hq : IntervalIntegrable q volume u b := hp.mul_const _
  have he : IntervalIntegrable e volume u b := hp.sub (hj.const_mul _)
  have hoBound : |∫ t in u..b, o t| ≤ A*B*(J+(1+2*K)*I) := by
    refine (firstStrip_thirdLapseScalarErrorIntegral hub hb hu hW ha (C := A*B)
      (by positivity) hCurve₁ ho ?_).trans_eq ?_
    · intro t ht
      dsimp only [o]
      rw [abs_mul]
      exact (mul_le_mul (hCoef t ht) (hOsc t ht) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · dsimp only [J,I]
      ring
  have hpBound : |∫ t in u..b, P t| ≤ A*(2*|b|^(-(1/2):ℝ)) := by
    have hjBound : (∫ t in u..b, j t) ≤ 2*|b|^(-(1/2):ℝ) := by
      apply (RrChainD.strip2_powerIntegralLowerScale hub hb
        (p := -(3/2:ℝ)) (by norm_num)).trans_eq
      rw [show -(3/2:ℝ)+1=-(1/2) by norm_num]
      ring
    exact (intervalIntegral.abs_integral_le_integral_abs hub).trans
      ((intervalIntegral.integral_mono_on hub hp.abs (hj.const_mul A) hCoef).trans
        ((intervalIntegral.integral_const_mul A j).le.trans
          (mul_le_mul_of_nonneg_left hjBound hA)))
  have hqBound : |∫ t in u..b, q t| ≤ 2*A*T*I := by
    dsimp only [q]
    rw [intervalIntegral.integral_mul_const,abs_mul]
    exact (mul_le_mul hpBound hTrace (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [I]; ring)
  have heBound : |∫ t in u..b, S₀*e t| ≤ 8*E*T*K*I := by
    exact (firstStrip_thirdLapseCoefficientIntegral hub hb hW hα hE hT
      hCurve₂ he hCoefErr hLead).trans_eq (by dsimp only [I]; ring)
  have hSplit :
      (∫ t in u..b, P t*S t)-(p*S₀)*(∫ t in u..b, j t) =
        (∫ t in u..b, o t)+(∫ t in u..b, q t)+(∫ t in u..b, S₀*e t) := by
    have hPS : IntervalIntegrable (fun t => P t*S t) volume u b :=
      (hP.mul hS).intervalIntegrable_of_Icc hub
    have hj₀ : IntervalIntegrable (fun t => (p*S₀)*j t) volume u b := hj.const_mul _
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hPS hj₀,
      ← intervalIntegral.integral_add ho hq,
      ← intervalIntegral.integral_add (ho.add hq) (he.const_mul _)]
    exact intervalIntegral.integral_congr (fun t _ => by dsimp only [o,q,e,j]; ring)
  change |(∫ t in u..b, P t*S t)-(p*S₀)*(∫ t in u..b, j t)| ≤
    (A*B*(1+2*K)+2*A*T+8*E*T*K)*(J+I)
  rw [hSplit]
  calc
    _ ≤ |∫ t in u..b, o t|+|∫ t in u..b, q t|+|∫ t in u..b, S₀*e t| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ A*B*(J+(1+2*K)*I)+2*A*T*I+8*E*T*K*I :=
      add_le_add (add_le_add hoBound hqBound) heBound
    _ ≤ _ := by
      have hExtra : 0 ≤ (2*A*B*K+2*A*T+8*E*T*K)*J := by positivity
      apply le_of_sub_nonneg
      convert hExtra using 1
      ring

end CriticalCollapse.EpsChainB
