module

public import CriticalCollapse.Proofs.FrontierW74.CurveEndpointJets
public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdScalarTraceTransfer
public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdScalarMatching
public import CriticalCollapse.Proofs.RrChainC.CurveNormalizedJetPullback

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set GarfEight RrChainB RrChainC EpsChainB

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §5.3, error (d)).
The sharp weighted third scalar remainder of RR-64-A gives the raw
power-chart error needed for the signed corrected matching value. -/
theorem rr64b2Sides_rawScalarRemainder {T W m K C R e : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hW : 0 < W)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hr : T/4 ≤ R) (hCurve : W^(m-1) ≤ K*T)
    (he : Real.sqrt R*|e| ≤ C*W^(2*m-3)*T^(-1:ℝ)*T^(1/2:ℝ)) :
    |e| ≤ (2*C*K)*(W^(m-2)*T^(-(1/2):ℝ)) := by
  have hr₀ : 0 < R := by linarith
  have hinv := RiiOwnerB.inverse_sqrt_radius_le hT hr
  have h := mul_le_mul he hinv (by positivity) (by positivity)
  have heq : Real.sqrt R*|e| *(1/(2*Real.sqrt R)) = |e|/2 := by
    field_simp [(Real.sqrt_pos.2 hr₀).ne']
  rw [heq] at h
  have hPow : T^(1/2:ℝ)*T^(-(1/2):ℝ) = 1 := by rw [← Real.rpow_add hT]; norm_num
  have h₀ : |e| ≤ 2*C*W^(2*m-3)*T^(-1:ℝ) := by
    rw [show C*W^(2*m-3)*T^(-1:ℝ)*T^(1/2:ℝ)*T^(-(1/2):ℝ) =
      C*W^(2*m-3)*T^(-1:ℝ)*(T^(1/2:ℝ)*T^(-(1/2):ℝ)) by ring,hPow,mul_one] at h
    linarith only [h]
  have hProd : W^(m-1)*T^(-1:ℝ) ≤ K := by
    rw [Real.rpow_neg_one,← div_eq_mul_inv,div_le_iff₀ hT]
    exact hCurve
  calc
    |e| ≤ (2*C*W^(m-2))*(W^(m-1)*T^(-1:ℝ)) := by
      apply h₀.trans_eq
      rw [show W^(2*m-3) = W^(m-2)*W^(m-1) by rw [← Real.rpow_add hW]; congr 1; ring]
      ring
    _ ≤ (2*C*W^(m-2))*K := mul_le_mul_of_nonneg_left hProd (by positivity)
    _ ≤ _ := by
      have hTneg : 1 ≤ T^(-(1/2):ℝ) := by
        simpa only [Real.rpow_zero] using
          (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (show -(1/2:ℝ) ≤ 0 by norm_num))
      calc
        _ = (2*C*K)*W^(m-2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hTneg) (by positivity)

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §5.3, errors (d)–(e)).
The source difference from the Garfinkle third scalar jet, measured in
the original power chart, gives the signed matching value in the
corrected strip. This includes the replacement of the matching radius
by half of the incoming time. -/
theorem rr64b2Sides_signedScalarEndpoint {D S : Set (ℝ × ℝ)}
    {r φ Φ : ℝ × ℝ → ℝ} {f H F : ℝ → ℝ} {l h b V c m N C K J₀ A : ℝ}
    (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S) (hSD : S ⊆ D)
    (hlh : l < h) (hV : V ∈ Icc l h) (hV₀ : V < 0) (hV₁ : |V| ≤ 1)
    (hb : b < 0) (hm : 3 ≤ m) (hmN : m ≤ N) (hc : |c| ≤ 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hH : ContDiffOn ℝ 2 H (Icc l h)) (hf : ContDiffOn ℝ 3 f (Icc l h))
    (hF : ∀ w ∈ Icc l h, HasDerivWithinAt F (Real.exp (H w)) (Icc l h) w)
    (hH₀ : |H V| ≤ Real.log 2) (hH₁ : |derivWithin H (Icc l h) V| ≤ K)
    (hH₂ : |derivWithin (derivWithin H (Icc l h)) (Icc l h) V| ≤ K/|V|)
    (hJ₀ : Real.exp (-3*H V) ≤ J₀) (hΦ : ContDiffOn ℝ 3 Φ D) (hφ : EqOn φ Φ S) :
    let I := Icc l h
    let Ihat := Icc (F l) (F h)
    let p := (b,F V)
    let W := |V|
    let T := |b|
    let B := 8*(1+4*K+2*K^2)*C+A
    (b,F V) ∈ S → MapsTo (fun t => (b,t)) Ihat D →
    EqOn (f ∘ Function.invFunOn F I) (fun t => Φ (b,t)) Ihat →
    |derivWithin f I V| ≤ C*(W^(m-1)*T^(-(1/2):ℝ)) →
    |derivWithin (derivWithin f I) I V| ≤ C*(W^(m-2)*T^(-(1/2):ℝ)) →
    |derivWithin (derivWithin (derivWithin f I) I) I V -
      iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) V| ≤ C*(W^(m-2)*T^(-(1/2):ℝ)) →
    T/4 ≤ r p → r p ≤ T → |r p-T/2| ≤ A*T^(c^2+2) → T^(c^2+1) ≤ K*W →
    |Real.sqrt (r p)*((partialV S)^[3] φ) p - Real.sqrt (T/2)*
      (Real.exp (-3*H V)*iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) V)| ≤
      (B+12*B*J₀*N^3*K)*W^(m-2) := by
  intro I Ihat p W T B hp hmap hFibre h₁ h₂ h₃ hr₀ hr₁ hrErr hCurve
  have hDiffeo := rrF1ChDef_subintervalDiffeomorphism hlh 2 hH hF
  have hMem : F V ∈ Ihat := hDiffeo.mapsTo hV
  have hJet := rr64b2Sides_matchingFibreJet hD hS hSD hDiffeo.uniqueDiffOn' hmap hΦ hφ hFibre
    (show (3:ℕ) ≤ 3 from le_rfl) hMem hp
  have hTrans := (rrF1T2_normalizedJetPullback hlh hV hH hF hf).2.2
  have hBound := firstStrip_thirdScalarTraceTransfer (b := b) (c := c) (m := m)
    (uniqueDiffOn_Icc hlh) hH hf hV hV₀ hV₁ hC hK hH₀ hH₁ hH₂ h₁ h₂ h₃
  have hSigned : |((partialV S)^[3] φ) p - Real.exp (-3*H V)*
      iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) V| ≤ B*(W^(m-2)*T^(-(1/2):ℝ)) := by
    change ((partialV S)^[3] φ) p = _ at hJet
    rw [hJet,hTrans]
    exact hBound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA) (by positivity))
  exact firstStrip_thirdScalarMatchingWeight hb hV₀ hm hmN hc hJ₀ (by dsimp only [B]; positivity)
    hr₀ hr₁ (hrErr.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)))
    hCurve hSigned

end CriticalCollapse.FrontierW74
