module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdLapseBulkFromRows
public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdLapseEstimate
public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdLapseScalarIntegral

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set MeasureTheory DoubleNull GarfEight

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.3. On an open corrected side,
the third-lapse estimate follows from the incoming coefficient rows,
the weighted third-scalar oscillation and the corrected matching traces.
Both integrals in the bulk error are estimated from the actual sources. -/
theorem firstStrip_thirdLapseFromRows {D : Set (ℝ × ℝ)}
    {Λ u b v W c m N α H J K C C₀ O T : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D)) (hPos : ∀ q ∈ D, 0 < r q)
    (hub : u ≤ b) (hb : b < 0) (hu : |u| ≤ 1) (hW : W < 0) (hW₁ : |W| ≤ 1)
    (hm : 3 ≤ m) (hmN : m ≤ N) (hc : 2*m*c^2 = 2*m-1) (hc₁ : |c| ≤ 1)
    (hα : 13/8 ≤ α) (hJ : Real.exp (-3*H) ≤ J)
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀) (hO : 0 ≤ O)
    (hT : 12*J*N^3 ≤ T)
    (hCurve₁ : |W|^m*|b|^(-1:ℝ) ≤ K)
    (hCurve₂ : |W|^(m-1) ≤ K*|b|) (hCurve₃ : |b|^(2-α) ≤ K*|W|)
    (hSeg : ∀ t ∈ Icc u b, (t,v) ∈ D)
    (hRect : ∀ t ∈ Ico u b, ∃ l d : ℝ,
      l < d ∧ v ∈ Icc l d ∧ Icc u t ×ˢ Icc l d ⊆ D) :
    let U := partialU D
    let V := partialV D
    let a := c^2
    let x := |W|
    let L := fun q => Real.log (Ω q)
    let B := Real.exp (-3*H)*iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) W
    let S := fun t => Real.sqrt (r (t,v))*V (V (V φ)) (t,v)
    let Q := x^(m-2)*|b|^(-(1/2):ℝ)
    let E := (|Λ|/2*(C^2+2*C^3*(1+K))+6*C^2)*(4+Real.sqrt K) +
      (2*C*O*(1+2*K)+4*C*T+8*(6*C)*T*K)
    (∀ t ∈ Icc u b,
      let X := |t|
      X/4 ≤ r (t,v) ∧ |r (t,v)-X/2| ≤ C*X^(a+2) ∧
      |U φ (t,v)| ≤ C*X^(-1:ℝ) ∧ |U φ (t,v)-c/X| ≤ C*X^(1-α) ∧
      |Ω (t,v)| ≤ C*X^a ∧
      |V L (t,v)| ≤ C*(X^(a+1)+x^(m-1)*|b|^(-(1/2):ℝ)) ∧
      |V (V L) (t,v)| ≤ C*(X^(2*a+2)+Q) ∧
      |V φ (t,v)| ≤ C*(X^(a+1)+x^(m-1)*X^(-(1/2):ℝ)) ∧
      |U (V φ) (t,v)| ≤ C*(X^a+x^(m-1)*X^(-(3/2):ℝ)) ∧
      |V (V φ) (t,v)| ≤ C*(X^(2*a+2)+x^(m-2)*X^(-(1/2):ℝ)) ∧
      |U (V (V φ)) (t,v)| ≤ C*(X^(2*a+1)+x^(m-2)*X^(-(3/2):ℝ))) →
    (∀ t ∈ Icc u b, |S t-S b| ≤ O*(|t|^(3*a+7/2)+x^(2*m-3)*|b|^(-1:ℝ)+Q*|t|^(a+3/2))) →
    |S b-Real.sqrt (|b|/2)*B| ≤ T*x^(m-2) →
    |V (V (V L)) (b,v) - Real.exp (-3*H)*
      iteratedDerivWithin 3 (fun w => Real.log (chartLapse c m b w)) (Iio 0) W| ≤ C₀*Q →
    |V (V (V L)) (u,v)| ≤ (C₀+E+24*J*N^3)*
      (|u|^(3*a+3)+Q+x^(m-3)*|u|^(-(1/2):ℝ)) := by
  intro U V a x L B S Q E hRows hOsc hTrace hLTrace
  let P := fun t => U φ (t,v)/Real.sqrt (r (t,v))
  let p := c*Real.sqrt 2
  let B₀ := Real.sqrt (|b|/2)*B
  let Y := fun t => Λ/2*V (V Ω) (t,v)-U (V (V φ)) (t,v)*V φ (t,v)-
    2*U (V φ) (t,v)*V (V φ) (t,v)
  have hCpos : 0 ≤ C := by linarith only [hC]
  have hJpos := (Real.exp_pos (-3*H)).le.trans hJ
  have hNpos : 0 ≤ N := by linarith only [hm,hmN]
  have hTpos := (show 0 ≤ 12*J*N^3 by positivity).trans hT
  have ha : 0 ≤ a := sq_nonneg c
  have hx : 0 < x := abs_pos.mpr hW.ne
  have hb₀ := abs_pos.mpr hb.ne
  have hD := hSol.2.1
  have hUφ := contDiffOn_partialU (n := 2) hSol.2.2.2.2.1 hD
  have hVφ := contDiffOn_partialV (n := 2) hSol.2.2.2.2.1 hD
  have hVVφ := contDiffOn_partialV (n := 1) hVφ hD
  have hVVVφ := contDiffOn_partialV (n := 0) hVVφ hD
  have hUVφ := contDiffOn_partialU (n := 1) hVφ hD
  have hUVVφ := contDiffOn_partialU (n := 0) hVVφ hD
  have hVVΩ := contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hSol.2.2.1 hD) hD
  have hLine : Continuous (fun t : ℝ => (t,v)) := continuous_id.prodMk continuous_const
  have hr := hSol.2.2.2.1.continuousOn
  have hSqrt : ContinuousOn (fun q => Real.sqrt (r q)) D := Real.continuous_sqrt.comp_continuousOn hr
  have hP : ContinuousOn P (Icc u b) :=
    (hUφ.continuousOn.div hSqrt (fun q hq => (Real.sqrt_pos.mpr (hPos q hq)).ne'))
      |>.comp hLine.continuousOn hSeg
  have hS : ContinuousOn S (Icc u b) :=
    (hSqrt.mul hVVVφ.continuousOn).comp hLine.continuousOn hSeg
  have hY : ContinuousOn Y (Icc u b) :=
    (((hVVΩ.continuousOn.const_mul _).sub (hUVVφ.continuousOn.mul hVφ.continuousOn)).sub
      ((hUVφ.continuousOn.const_mul _).mul hVVφ.continuousOn)).comp hLine.continuousOn hSeg
  have hX₁ (t : ℝ) (ht : t ∈ Icc u b) : |t| ≤ 1 := by
    apply le_trans _ hu
    rw [abs_of_neg (ht.2.trans_lt hb),abs_of_neg (hub.trans_lt hb)]
    exact neg_le_neg ht.1
  have hCoef (t : ℝ) (ht : t ∈ Icc u b) : |P t| ≤ 2*C*|t|^(-(3/2):ℝ) := by
    obtain ⟨hR,_,hφu,_⟩ := hRows t ht
    have hX := abs_pos.mpr (ht.2.trans_lt hb).ne
    have hInv := RiiOwnerB.inverse_sqrt_radius_le hX hR
    have hS₀ := (Real.sqrt_pos.mpr (hPos _ (hSeg t ht))).le
    change |U φ (t,v) / Real.sqrt (r (t,v))| ≤ _
    rw [div_eq_mul_inv,abs_mul,abs_of_nonneg (inv_nonneg.mpr hS₀)]
    calc
      _ ≤ (C*|t|^(-1:ℝ))*(2*|t|^(-(1/2):ℝ)) := by
        apply mul_le_mul hφu _ (by positivity) (by positivity)
        linarith only [hInv, show (Real.sqrt (r (t,v)))⁻¹ = 2*(1/(2*Real.sqrt (r (t,v)))) by ring]
      _ = _ := by
        rw [show (C*|t|^(-1:ℝ))*(2*|t|^(-(1/2):ℝ)) =
          (2*C)*(|t|^(-1:ℝ)*|t|^(-(1/2):ℝ)) by ring, ← Real.rpow_add hX]
        congr 2
        ring
  have hCoefErr (t : ℝ) (ht : t ∈ Icc u b) : |P t-p*|t|^(-(3/2):ℝ)| ≤ (6*C)*|t|^(1/2-α) := by
    obtain ⟨hR,hErr,_,hφ,_⟩ := hRows t ht
    have h := firstStrip_thirdLapseScalarCoefficient (abs_pos.mpr (ht.2.trans_lt hb).ne)
      (hX₁ t ht) (show 1 ≤ a+α by linarith only [ha,hα]) hc₁ hCpos hCpos hR hErr hφ
    exact h.trans_eq (by ring)
  have hB₀ : |B₀| ≤ T*x^(m-3) := by
    have hB : |B| ≤ J*(12*N^3*x^(m-3)*|b|^(-(1/2):ℝ)) := by
      dsimp only [B,x]
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hJ (firstStrip_garfThirdScalarBound hm hmN hc₁ hb hW) (abs_nonneg _) hJpos
    have hSq : Real.sqrt (|b|/2)*|b|^(-(1/2):ℝ) ≤ 1 := by
      have hs := Real.sqrt_le_sqrt (show |b|/2 ≤ |b| by linarith only [hb₀])
      apply (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hb₀]
      norm_num
    rw [show B₀ = Real.sqrt (|b|/2)*B from rfl,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt (|b|/2)*(J*(12*N^3*x^(m-3)*|b|^(-(1/2):ℝ))) :=
        mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)
      _ = (12*J*N^3*x^(m-3))*(Real.sqrt (|b|/2)*|b|^(-(1/2):ℝ)) := by ring
      _ ≤ (12*J*N^3*x^(m-3))*1 := mul_le_mul_of_nonneg_left hSq (by positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hT (by positivity)
  have hErr := firstStrip_thirdLapseScalarIntegral hub hb hu hx ha hα hK
    (show 0 ≤ 2*C by positivity) (show 0 ≤ 6*C by positivity) hTpos hO
    hCurve₂ hCurve₃ hP hS hCoef hCoefErr hOsc hTrace hB₀
  have hOther : |∫ t in u..b, Y t| ≤
      (|Λ|/2*(C^2+2*C^3*(1+K))+6*C^2)*(4+Real.sqrt K)*(|u|^(3*a+3)+Q) := by
    apply firstStrip_thirdLapseBulkFromRows hSol hub hb hu hx hW₁ ha
      (show 2 ≤ m by linarith only [hm]) hC hK hCurve₁ hSeg
    intro t ht
    exact (hRows t ht).2.2.2.2
  have hLead : p*B₀ = c*B*|b|^(1/2:ℝ) := by
    dsimp only [p,B₀]
    rw [Real.sqrt_div hb₀.le,← Real.sqrt_eq_rpow]
    field_simp [Real.sqrt_ne_zero'.mpr (show 0 < (2:ℝ) by norm_num)]
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  apply firstStrip_thirdLapseEstimate hSol hcl hub hSeg hRect hb hW hm hmN hc hc₁ hJ hC₀ hE hLTrace
  let j := fun t : ℝ => |t|^(-(3/2):ℝ)
  have hSplit :
      (∫ t in u..b, (Λ/2)*V (V Ω) (t,v) -
        U (V (V φ)) (t,v)*V φ (t,v) -
        2*U (V φ) (t,v)*V (V φ) (t,v) -
        U φ (t,v)*V (V (V φ)) (t,v)) =
      (∫ t in u..b, Y t)-(∫ t in u..b, P t*S t) := by
    have hYint : IntervalIntegrable Y volume u b := hY.intervalIntegrable_of_Icc hub
    have hPSint : IntervalIntegrable (fun t => P t*S t) volume u b :=
      (hP.mul hS).intervalIntegrable_of_Icc hub
    rw [← intervalIntegral.integral_sub hYint hPSint]
    apply intervalIntegral.integral_congr
    intro t ht
    have hrt := hPos (t,v) (hSeg t (uIcc_of_le hub ▸ ht))
    dsimp only [Y,P,S]
    field_simp [(Real.sqrt_pos.mpr hrt).ne']
  change |(∫ t in u..b, _) + (c*B*|b|^(1/2:ℝ))*(∫ t in u..b, j t)| ≤ E*(|u|^(3*a+3)+Q)
  rw [hSplit,← hLead]
  rw [show (∫ t in u..b, Y t)-(∫ t in u..b, P t*S t)+(p*B₀)*(∫ t in u..b, j t) =
    (∫ t in u..b, Y t)-((∫ t in u..b, P t*S t)-(p*B₀)*(∫ t in u..b, j t)) by ring]
  exact (abs_sub _ _).trans ((add_le_add hOther hErr).trans_eq (by dsimp only [E]; ring))

end CriticalCollapse.EpsChainB
