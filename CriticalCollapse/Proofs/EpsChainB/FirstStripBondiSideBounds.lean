module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripBondiScalarJets
public import CriticalCollapse.Proofs.EpsChainB.FirstStripFixedConeBondi
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPrescribedCorrectedRows

@[expose] public section

namespace CriticalCollapse.EpsChainB

open BdBondi DoubleNull Set

/-- RIIE1-E (E4) and BN-05(d). At a fixed incoming scale, the
corrected C23 radius and scalar rows, together with the first-order
bounds and matching-curve weight, give a single uniform bound for the
three nonzero-order radial scalar derivatives. The calculation uses
the exact derivative domain of the supplied chart side. -/
theorem firstStrip_bondiScalarBoundsFromSideRows
    {U κ C K : ℝ} (hU : 0 < U) (hU₁ : U ≤ 1)
    (hκ : 0 < κ) (hC : 0 < C) (hK : 1 ≤ K) :
    ∃ M > 0, ∀ {a m W T : ℝ}, 0 ≤ a → a ≤ 1 → 3 ≤ m →
      0 < W → W ≤ 1 → 0 < T → T ≤ 1 → W^(m-1) ≤ K*T →
      ∀ {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ},
      UniqueDiffOn ℝ D → ContDiffOn ℝ 3 r D → ContDiffOn ℝ 3 φ D →
      (∀ q ∈ D, partialV D r q ≠ 0) → p ∈ D →
      let V := partialV D
      let R := radial D r
      κ*U ≤ r p →
      κ*(U^(a+2)+W^(2*m-1)) ≤ V r p →
      |V φ p| ≤ C*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)) →
      |V (V r) p| ≤ C*(U^(2*a+3)+U^(a+2)*W^(m-1)*T^(-(1/2):ℝ)+W^(2*m-2)) →
      |V (V (V r)) p| ≤ C*(U^(3*a+4)+U^(a+2)*W^(m-2)*T^(-(1/2):ℝ)+W^(2*m-3)) →
      |Real.sqrt (r p)*V (V φ) p| ≤ C*(W^(m-2)+U^(2*a+5/2)) →
      |Real.sqrt (r p)*V (V (V φ)) p| ≤
        C*(U^(3*a+7/2)+W^(m-3)+W^(m-2)*T^(-(1/2):ℝ)*U^(a+3/2)) →
      |R φ p| ≤ M ∧ |R (R φ) p| ≤ M ∧ |R (R (R φ)) p| ≤ M := by
  let B := (2*C/κ)*(U⁻¹/U^3)
  let A := C*(2+K)*(1+(Real.sqrt (κ*U))⁻¹)
  let L := κ*U^3
  let B₂ := (A+A*B)/L^2
  let B₃ := (A+A*B)/L^3+3*A*B₂/L^2
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hB₃ : 0 ≤ B₃ := by dsimp only [B₃]; positivity
  refine ⟨1+B+B₂+B₃,by positivity,?_⟩
  intro a m W T ha ha₁ hm hW hW₁ hT hT₁ hCurve D r φ p hD hr hφ hPos hp V R
    hRadius hSlope hScalar hr₂ hr₃ hφ₂ hφ₃
  have hFirst : |R φ p| ≤ B :=
    firstStrip_bondiFirstScalarFromPointwise hU hU₁ hW.le ha ha₁ (by linarith)
      hC.le hκ hSlope hScalar
  have hSlope' : L ≤ V r p := by
    have hPow := Real.rpow_le_rpow_of_exponent_ge hU hU₁ (show a+2 ≤ 3 by linarith)
    rw [Real.rpow_ofNat] at hPow
    apply (mul_le_mul_of_nonneg_left (hPow.trans ?_) hκ.le).trans hSlope
    exact le_add_of_nonneg_right (Real.rpow_nonneg hW.le _)
  have powU {e : ℝ} (he : 0 ≤ e) : U^e ≤ 1 := Real.rpow_le_one hU.le hU₁ he
  have powW {e : ℝ} (he : 0 ≤ e) : W^e ≤ 1 := Real.rpow_le_one hW.le hW₁ he
  have hWeight₂ := firstStrip_fixedConeCurveWeight hW hT hT₁ hK hm hCurve
  have hWeight₁ : W^(m-1)*T^(-(1/2):ℝ) ≤ K :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hW hW₁
      (show m-2 ≤ m-1 by linarith)) (by positivity)).trans hWeight₂
  have hRadiusBound {x X Y Z : ℝ}
      (hx : |x| ≤ C*(X+Y+Z)) (hX : X ≤ 1) (hY : Y ≤ K) (hZ : Z ≤ 1) : |x| ≤ A := by
    apply (hx.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hX hY) hZ) hC.le)).trans
    rw [show (1:ℝ)+K+1 = 2+K by ring]
    dsimp only [A]
    exact le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have hR₂ : |V (V r) p| ≤ A := by
    apply hRadiusBound hr₂ (powU (by linarith)) _ (powW (by linarith))
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) (powU (by linarith))).trans hWeight₁
  have hR₃ : |V (V (V r)) p| ≤ A := by
    apply hRadiusBound hr₃ (powU (by linarith)) _ (powW (by linarith))
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) (powU (by linarith))).trans hWeight₂
  have unweight {x : ℝ} (hx : |Real.sqrt (r p)*x| ≤ C*(2+K)) : |x| ≤ A := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hx
    have hs : 0 < Real.sqrt (κ*U) := Real.sqrt_pos.mpr (mul_pos hκ hU)
    have hbound := (le_div_iff₀ hs).mpr
      (by simpa only [mul_comm] using (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt hRadius) (abs_nonneg x)).trans hx)
    exact hbound.trans (by dsimp only [A]; rw [div_eq_mul_inv]; gcongr; linarith)
  have hP₂ : |V (V φ) p| ≤ A := unweight (hφ₂.trans
    (mul_le_mul_of_nonneg_left (by
      linarith only [powW (by linarith : 0 ≤ m-2),powU (by linarith : 0 ≤ 2*a+5/2),hK]) hC.le))
  have hP₃ : |V (V (V φ)) p| ≤ A := by
    apply unweight
    have hMix := (mul_le_of_le_one_right
      (by positivity : 0 ≤ W^(m-2)*T^(-(1/2):ℝ)) (powU (by linarith : 0 ≤ a+3/2))).trans hWeight₂
    exact hφ₃.trans (mul_le_mul_of_nonneg_left (by
      linarith only [powU (by linarith : 0 ≤ 3*a+7/2),powW (by linarith : 0 ≤ m-3),hMix]) hC.le)
  obtain ⟨hSecond,hThird⟩ := firstStrip_bondiScalarJetBounds hD hr hφ hPos hp
    hL hSlope' hA hFirst hR₂ hR₃ hP₂ hP₃
  exact ⟨hFirst.trans (by linarith only [hB₂,hB₃]),
    hSecond.trans (by change B₂ ≤ _; linarith only [hB,hB₃]),
    hThird.trans (by change B₃ ≤ _; linarith only [hB,hB₂])⟩

/-- RIIE1-E (E4), RR-64-B2-SEAM. The original physical radius
datum has continuous radial jets. Bounds established away from the
outgoing seam therefore hold on the entire closed radius image,
including at the seam and without taking higher lapse derivatives there. -/
theorem firstStrip_bondiScalarBoundsIncludeSeam {a s b B : ℝ} {r φ : ℝ → ℝ}
    (hab : a < b) (hsb : s < b)
    (hr : ContDiffOn ℝ 3 r (Icc a b)) (hφ : ContDiffOn ℝ 3 φ (Icc a b))
    (hSlope : ∀ v ∈ Icc a b, 0 < derivWithin r (Icc a b) v) :
    let I := Icc a b
    let J := Icc (r a) (r b)
    let f := φ ∘ Function.invFunOn r I
    (∀ j : ℕ, j ≤ 3 → ∀ v ∈ I, v ≠ s →
      |iteratedDerivWithin j f J (r v)| ≤ B) →
    ContDiffOn ℝ 3 f J ∧
    ∀ j : ℕ, j ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin j f J ρ| ≤ B := by
  intro I J f hBounds
  obtain ⟨hrab,hMaps,_,hf,_⟩ := RiiEps.radial_compact_chart hab hr hφ hSlope
  have hMono : StrictMonoOn r I := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    hr.continuousOn
    (fun v hv => ((hr.differentiableOn (by norm_num) v (interior_subset hv)).hasDerivWithinAt).mono
      interior_subset)
    (fun v hv => hSlope v (interior_subset hv))
  have hJ : r '' I = J := hr.continuousOn.image_Icc_of_monotoneOn hab.le hMono.monotoneOn
  refine ⟨hf,?_⟩
  intro j hj ρ hρ
  obtain ⟨v,hv,rfl⟩ := hJ.symm ▸ hρ
  by_cases h : v = s
  · subst v
    have hCont : ContinuousOn (iteratedDerivWithin j f J) J :=
      hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hrab)
    have hs : Icc s b ⊆ I := Icc_subset_Icc hv.1 le_rfl
    have hContAbs : ContinuousOn (fun x => |iteratedDerivWithin j f J (r x)|)
        (closure (Ioc s b)) := by
      rw [closure_Ioc hsb.ne]
      exact ((hCont.comp hr.continuousOn hMaps).mono hs).abs
    have hSmaller (x : ℝ) (hx : x ∈ Ioc s b) :
        |iteratedDerivWithin j f J (r x)| ≤ B :=
      hBounds j hj x (hs ⟨hx.1.le,hx.2⟩) hx.1.ne'
    have hSclosure : s ∈ closure (Ioc s b) := by
      rw [closure_Ioc hsb.ne]
      exact ⟨le_rfl,hsb.le⟩
    exact le_on_closure hSmaller hContAbs continuousOn_const hSclosure
  · exact hBounds j hj v hv h

end CriticalCollapse.EpsChainB
