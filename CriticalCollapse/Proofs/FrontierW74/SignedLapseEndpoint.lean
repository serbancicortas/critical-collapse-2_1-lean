module

public import CriticalCollapse.Proofs.FrontierW74.CurveEndpointJets
public import CriticalCollapse.Proofs.RrChainC.CurveNormalizedJetPullback
public import CriticalCollapse.Proofs.GarfEight.Chart

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set GarfEight RrChainB RrChainC

/-- Graph node RR-64-B2-SIDES (RR-F1-DOWNSTREAM T2 and C23 §5.3).
The third derivative of the logarithmic matching model in T2 is the
third Garfinkle lapse derivative used in the cancellation. -/
theorem rr64b2Sides_matchingLapseLead {l h b V c m : ℝ}
    (hlh : l < h) (hh : h < 0) (hV : V ∈ Icc l h)
    (hb : b < 0) (hm : 0 < m) (hc : 2*m*c^2 = 2*m-1) :
    4*c^2*iteratedDerivWithin 3 (fun w => Real.log (1+|w|^m*|b|^(-(1/2):ℝ))) (Icc l h) V =
      iteratedDerivWithin 3 (fun w => Real.log (chartLapse c m b w)) (Iio 0) V := by
  let G := fun w : ℝ => Real.log (1+|w|^m*|b|^(-(1/2):ℝ))
  let z := Real.sqrt (-b)
  have hz : 0 < z := Real.sqrt_pos.2 (neg_pos.mpr hb)
  let D := Real.log (2*m)-c^2*Real.log (-b)+4*c^2*Real.log (z/2)
  have hEq : EqOn (fun w => Real.log (chartLapse c m b w)) (fun w => D+4*c^2*G w) (Iio 0) := by
    intro w hw
    have hw₀ : w < 0 := hw
    have hwpos := neg_pos.mpr hw₀
    have hroot : Real.sqrt (-chartV m w) = |w|^m := by
      rw [chartV,neg_neg,Real.sqrt_eq_rpow,← Real.rpow_mul hwpos.le,abs_of_neg hw₀,
        show 2*m*(1/2:ℝ)=m by ring]
    have hφ : chartPhi c m b w = -2*c*(Real.log (z/2)+G w) := by
      change -2*c*Real.log ((z+Real.sqrt (-chartV m w))/2) = _
      rw [hroot]
      have hInv : |b|^(-(1/2):ℝ) = z⁻¹ := by
        rw [abs_of_neg hb,Real.rpow_neg (neg_nonneg.mpr hb.le),← Real.sqrt_eq_rpow]
      have hSplit : (z+|w|^m)/2 = (z/2)*(1+|w|^m*|b|^(-(1/2):ℝ)) := by
        rw [hInv]
        field_simp [hz.ne']
      rw [hSplit,Real.log_mul (by positivity) (by positivity)]
    have H := garfEight_chartCancellation c m hm hc hb hw₀
    unfold D
    rw [hφ] at H
    linarith only [H]
  have hNeg : Icc l h ⊆ Iio 0 := fun _ hw => hw.2.trans_lt hh
  have hSmooth : ContDiffOn ℝ 3 G (Iio 0) := by
    have hPow : ContDiffOn ℝ 3 (fun w : ℝ => |w|^m) (Iio 0) := by
      have hs : ContDiffOn ℝ 3 (fun w : ℝ => (-w)^m) (Iio 0) := by
        intro w hw
        have H := (Real.contDiffAt_rpow_const_of_ne (p := m) (n := 3)
          (neg_ne_zero.mpr (show w < 0 from hw).ne)).comp w contDiffAt_id.neg
        exact H.contDiffWithinAt
      exact hs.congr fun w hw => by rw [abs_of_neg (show w < 0 from hw)]
    exact (contDiffOn_const.add (hPow.mul contDiffOn_const)).log
      (fun w _ => (show 0 < 1+|w|^m*|b|^(-(1/2):ℝ) by positivity).ne')
  have hJet : iteratedDerivWithin 3 G (Icc l h) V = iteratedDerivWithin 3 G (Iio 0) V := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hNeg (uniqueDiffOn_Icc hlh) isOpen_Iio.uniqueDiffOn hSmooth hV]
  change 4*c^2*iteratedDerivWithin 3 G (Icc l h) V = _
  rw [hJet,iteratedDerivWithin_congr hEq (hNeg hV),iteratedDerivWithin_const_add (by norm_num : 0 < 3),
    iteratedDerivWithin_const_mul_field]

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §§4.4, 5.3). The first and
second T2 estimates give the second corrected lapse jet. The T2
third-jet error gives the signed third matching lapse row on the side. -/
theorem rr64b2Sides_lapseEndpointRows {D S : Set (ℝ × ℝ)}
    {L Ωlog : ℝ × ℝ → ℝ} {f H F : ℝ → ℝ} {l h b V c m C K : ℝ}
    (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S) (hSD : S ⊆ D)
    (hlh : l < h) (hh : h < 0) (hV : V ∈ Icc l h) (hV₁ : |V| ≤ 1) (hb : b < 0)
    (hm : 0 < m) (hc : 2*m*c^2 = 2*m-1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hH : ContDiffOn ℝ 2 H (Icc l h)) (hf : ContDiffOn ℝ 3 f (Icc l h))
    (hF : ∀ w ∈ Icc l h, HasDerivWithinAt F (Real.exp (H w)) (Icc l h) w)
    (hH₀ : |H V| ≤ Real.log 2) (hH₁ : |derivWithin H (Icc l h) V| ≤ K)
    (hL : ContDiffOn ℝ 3 L D) (hΩ : EqOn Ωlog L S) :
    let I := Icc l h
    let Ihat := Icc (F l) (F h)
    let p := (b,F V)
    let fhat := f ∘ Function.invFunOn F I
    let W := |V|
    let T := |b|
    let lead := 4*c^2*iteratedDerivWithin 3 (fun w => Real.log (1+|w|^m*T^(-(1/2):ℝ))) I V
    p ∈ S → MapsTo (fun t => (b,t)) Ihat D → EqOn fhat (fun t => L (b,t)) Ihat →
    |derivWithin fhat Ihat (F V)| ≤ C*(W^(m-1)*T^(-(1/2):ℝ)) →
    |iteratedDerivWithin 2 f I V| ≤ C*(W^(m-2)*T^(-(1/2):ℝ)) →
    |iteratedDerivWithin 3 fhat Ihat (F V)-Real.exp (-3*H V)*lead| ≤ C*(W^(m-2)*T^(-(1/2):ℝ)) →
    |((partialV S)^[2] Ωlog) p| ≤ 4*(1+2*K)*C*(W^(m-2)*T^(-(1/2):ℝ)) ∧
    |((partialV S)^[3] Ωlog) p-Real.exp (-3*H V)*
      iteratedDerivWithin 3 (fun w => Real.log (chartLapse c m b w)) (Iio 0) V| ≤
      C*(W^(m-2)*T^(-(1/2):ℝ)) := by
  intro I Ihat p fhat W T lead hp hmap hFibre h₁ h₂ h₃
  have hv := hV.2.trans_lt hh
  have hW := abs_pos.mpr hv.ne
  have hIn := rrF1ChDef_subintervalDiffeomorphism hlh 2 hH hF
  have hMem : F V ∈ Ihat := hIn.mapsTo hV
  have hRead (j : ℕ) (hj : j ≤ 3) := rr64b2Sides_matchingFibreJet hD hS hSD hIn.uniqueDiffOn'
    hmap hL hΩ hFibre hj hMem hp
  have hLead := rr64b2Sides_matchingLapseLead hlh hh hV hb hm hc
  change lead = _ at hLead
  refine ⟨?_, by rw [hRead 3 le_rfl,← hLead]; exact h₃⟩
  obtain ⟨hTra₁,hTra₂,_⟩ := rrF1T2_normalizedJetPullback hlh hV hH hF hf
  have hHalf := rrF1ChDef_jacobianBounds (show |-H V| ≤ Real.log 2 by simpa only [abs_neg] using hH₀)
  have hRaw : |derivWithin f I V| ≤ 2*C*(W^(m-1)*T^(-(1/2):ℝ)) := by
    rw [hTra₁,hatDerivative,abs_mul,abs_of_pos (Real.exp_pos _)] at h₁
    have h := (mul_le_mul_of_nonneg_right hHalf.1 (abs_nonneg (derivWithin f I V))).trans h₁
    linarith only [h]
  have hWeak : W^(m-1) ≤ W^(m-2) := Real.rpow_le_rpow_of_exponent_ge hW hV₁ (by linarith)
  have hEXP : Real.exp (-2*H V) ≤ 4 := by
    rw [show -2*H V = -H V+-H V by ring,Real.exp_add]
    nlinarith only [hHalf.2,Real.exp_pos (-H V),sq_nonneg (Real.exp (-H V)-2),
      mul_nonneg (sub_nonneg.mpr hHalf.2) (show 0 ≤ 2+Real.exp (-H V) by positivity)]
  have h₂' : |derivWithin (derivWithin f I) I V| ≤ C*(W^(m-2)*T^(-(1/2):ℝ)) := by
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using h₂
  rw [hRead 2 (by norm_num),hTra₂,rrF1ChDef_second (uniqueDiffOn_Icc hlh)
    (hH.of_le (by norm_num)) (hf.of_le (by norm_num)) hV,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_pos _).le).trans
  rw [abs_mul]
  have hExtra : |derivWithin H I V| * |derivWithin f I V| ≤
      (2*K*C)*(W^(m-2)*T^(-(1/2):ℝ)) := by
    calc
      _ ≤ K*(2*C*(W^(m-1)*T^(-(1/2):ℝ))) := mul_le_mul hH₁ hRaw (abs_nonneg _) hK
      _ ≤ K*(2*C*(W^(m-2)*T^(-(1/2):ℝ))) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ 4*(C*(W^(m-2)*T^(-(1/2):ℝ))+(2*K*C)*(W^(m-2)*T^(-(1/2):ℝ))) :=
      mul_le_mul hEXP (add_le_add h₂' hExtra) (by positivity) (by norm_num)
    _ = _ := by ring

end CriticalCollapse.FrontierW74
