module

public import CriticalCollapse.Proofs.RrChainC.C23

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set DoubleNull

/-- RR-64-B2-SIDES (RR-64-B-C23 §4.5, C3-ruu): the
incoming derivative of the radius wave equation uses only the
first-order lapse and radius rows. -/
theorem rr64b2Sides_thirdRadiusIncomingEstimate {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ U a C : ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (hU : 0 < U) (hC : 0 ≤ C) (hΩ : |Ω p| ≤ C*U^a)
    (hr : |r p| ≤ C*U) (hru : |partialU D r p| ≤ C)
    (hLu : |partialU D (fun q => Real.log (Ω q)) p| ≤ C*U⁻¹) :
    |partialU D (partialU D (partialV D r)) p| ≤
      (|Λ|/2*C*(C^2+C))*U^a := by
  have hΩu : partialU D Ω p = Ω p*partialU D (fun q => Real.log (Ω q)) p := by
    rw [GT03.partialU_log (hSol.2.1 p hp)
      (hSol.2.2.1.differentiableOn (by norm_num) p hp)
      (hSol.2.2.2.2.2.1 p hp).ne', ← mul_assoc,
      mul_inv_cancel₀ (hSol.2.2.2.2.2.1 p hp).ne', one_mul]
  rw [rr64b2Sides_radiusIncoming hSol hp,hΩu,mul_assoc,← mul_add,
    abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hInner : |partialU D (fun q => Real.log (Ω q)) p*r p + partialU D r p| ≤ C^2+C := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hru)
    rw [abs_mul]
    calc
      _ ≤ (C*U⁻¹)*(C*U) := mul_le_mul hLu hr (abs_nonneg _) (by positivity)
      _ = C^2 := by field_simp
  calc
    _ ≤ |Λ|/2*((C*U^a)*(C^2+C)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hΩ hInner (abs_nonneg _) (by positivity)) (by positivity)
    _ = _ := by ring

/-- RR-64-B2-SIDES (RR-64-B-C23 §4.5, C3-ruV): the mixed
third radius jet is controlled by the corrected first-order row and
the matching-curve power comparison. -/
theorem rr64b2Sides_thirdRadiusMixedEstimate {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ U W T a m C K : ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hi : p ∈ closure (interior D))
    (hU : 0 < U) (hW : 0 < W) (hT : 0 < T) (hTU : T ≤ U) (hT₁ : T ≤ 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hCurve : W^m ≤ K*T)
    (hΩ : |Ω p| ≤ C*U^a) (hr : |r p| ≤ C*U)
    (hrV : |partialV D r p| ≤ C*(U^(a+2)+W^(2*m-1)))
    (hLV : |partialV D (fun q => Real.log (Ω q)) p| ≤
      C*(U^(a+1)+W^(m-1)*T^(-(1/2):ℝ))) :
    |partialU D (partialV D (partialV D r)) p| ≤
      (|Λ|/2*C*(C^2+C*(1+K))) *
        (U^(2*a+2)+U^(a+1)*W^(m-1)*T^(-(1/2):ℝ)) := by
  let X := U^(a+2)
  let Y := U*W^(m-1)*T^(-(1/2):ℝ)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hTpow : 1 ≤ T^(-(1/2):ℝ) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hT hT₁ (show -(1/2:ℝ) ≤ 0 by norm_num)
  have hWY : W^(2*m-1) ≤ K*Y := calc
    _ = W^m * W^(m-1) := by rw [← Real.rpow_add hW, show m+(m-1)=2*m-1 by ring]
    _ ≤ (K*U)*W^(m-1) := mul_le_mul_of_nonneg_right
      (hCurve.trans (mul_le_mul_of_nonneg_left hTU hK)) (by positivity)
    _ ≤ (K*U)*W^(m-1)*T^(-(1/2):ℝ) := le_mul_of_one_le_right (by positivity) hTpow
    _ = K*Y := by dsimp [Y]; ring
  have hΩV : partialV D Ω p = Ω p*partialV D (fun q => Real.log (Ω q)) p := by
    rw [GT03.partialV_log (hSol.2.1 p hp)
      (hSol.2.2.1.differentiableOn (by norm_num) p hp)
      (hSol.2.2.2.2.2.1 p hp).ne', ← mul_assoc,
      mul_inv_cancel₀ (hSol.2.2.2.2.2.1 p hp).ne', one_mul]
  rw [rr64b2Sides_radiusMixed hSol hp hi,hΩV,mul_assoc,← mul_add,
    abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hInner : |partialV D (fun q => Real.log (Ω q)) p*r p + partialV D r p| ≤
      (C^2+C*(1+K))*(X+Y) := by
    have hProduct : |partialV D (fun q => Real.log (Ω q)) p*r p| ≤ C^2*(X+Y) := by
      rw [abs_mul]
      calc
        _ ≤ (C*(U^(a+1)+W^(m-1)*T^(-(1/2):ℝ)))*(C*U) :=
          mul_le_mul hLV hr (abs_nonneg _) (by positivity)
        _ = _ := by
          have H : U*U^(a+1) = X := by
            dsimp only [X]
            conv_lhs => lhs; rw [← Real.rpow_one U]
            rw [← Real.rpow_add hU,show 1+(a+1)=a+2 by ring]
          rw [show (C*(U^(a+1)+W^(m-1)*T^(-(1/2):ℝ)))*(C*U) =
            C^2*(U*U^(a+1)+Y) by dsimp [Y]; ring, H]
    have hR : |partialV D r p| ≤ C*(X+K*Y) :=
      hrV.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hWY) hC)
    exact (abs_add_le _ _).trans ((add_le_add hProduct hR).trans (by
      nlinarith only [mul_nonneg (mul_nonneg hK hC) hX,mul_nonneg hC hY]))
  have hScale : U^a*(X+Y) = U^(2*a+2)+U^(a+1)*W^(m-1)*T^(-(1/2):ℝ) := by
    have h₁ : U^a * U^(a+2) = U^(2*a+2) := by
      rw [← Real.rpow_add hU, show a+(a+2)=2*a+2 by ring]
    have h₂ : U^a * U = U^(a+1) := by
      conv_lhs => rhs; rw [← Real.rpow_one U]
      rw [← Real.rpow_add hU]
    dsimp only [X,Y]
    rw [mul_add,h₁,← h₂]
    ring
  calc
    _ ≤ |Λ|/2*((C*U^a)*((C^2+C*(1+K))*(X+Y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hΩ hInner (abs_nonneg _) (by positivity)) (by positivity)
    _ = _ := by rw [← hScale]; ring

end CriticalCollapse.RrChainC
