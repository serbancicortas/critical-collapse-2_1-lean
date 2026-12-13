module

public import CriticalCollapse.Proofs.NonColl.SeamC23SliceBounds
public import CriticalCollapse.Proofs.NonColl.SeamCorrectedCompactBand
public import CriticalCollapse.Proofs.NonColl.SeamPrescribedSliceBounds

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory NCData Elem GammaCe EpsChainB RrChainA RrChainB RrChainC Rrx294

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, fixed-epsilon application).
All eleven C23 estimates on the actual corrected open sides give one
integrable majorant for the four physical moving-slice forcings. The
radius and first-jet controls follow from the same first-strip solution. -/
theorem seamC3S1_physicalDominationFromC23Rows
    {c Λ uIn eps z : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (ha : (cEps c eps)^2 < 1)
    (he : 0 < eps) (hIn : uIn < uEps eps)
    (source : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (hz : z < firstStripPowerV c eps (uEps eps)) :
    let t := uEps eps
    let B := firstStrip c Λ uIn eps
    let b := 1-(cEps c eps)^2
    let m := 1/(2*b)
    let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
    let J := Icc z Vend
    let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
    let H := fun W => if firstStripPowerV c eps t < W then H₀ (outgoingPowerInverse m W)
      else H₀ (outgoingPowerInverse m (firstStripPowerV c eps t))
    let χ := renormalizedV H Vend
    let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let F := fun q : ℝ × ℝ => (q.1,χ q.2)
    let inv := Function.invFunOn χ J
    let back := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ (inv q.2))
    let R := r ∘ back
    let Φ := φ ∘ back
    let O := fun q => Ω (back q)/(b*(-(back q).2)^(b-1))*Real.exp (-H (inv q.2))
    let d := cEps c eps
    let K := (curveCoeffEps c Λ eps)^b
    let β := 2-alphaC d
    let curveU := fun W : ℝ => -(|inv W| /K)^(1/β)
    let left := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' Iio t)
    let right := (F ∘ P) '' (B ∩ Prod.snd ⁻¹' Ioi t)
    let L := fun q => Real.log (O q)
    let Sleft := B ∩ Prod.snd ⁻¹' Iio t
    let Sright := B ∩ Prod.snd ⁻¹' Ioi t
    let v (D : Set (ℝ × ℝ)) := partialV D
    let u (D : Set (ℝ × ℝ)) := partialU D
    let m₀ := fun D => u D (v D φ)
    let n₀ := fun D => u D (v D r)
    let g₂ := fun D p => (-3*v D r p*m₀ D p - n₀ D p*v D φ p - v D (v D r) p*u D φ p) / (2 * Real.sqrt (r p))
    let l₂ := fun D p => -(u D φ p*v D (v D φ) p + m₀ D p*v D φ p) + Λ/2*v D Ω p
    let g₃ := fun D p => (-5*v D r p*v D (m₀ D) p - 4*v D (v D r) p*m₀ D p - 2*n₀ D p*v D (v D φ) p -
      v D (n₀ D) p*v D φ p - v D (v D (v D r)) p*u D φ p) / (2 * Real.sqrt (r p))
    let l₃ := fun D p => -(u D φ p*v D (v D (v D φ)) p + 2*m₀ D p*v D (v D φ) p + v D (m₀ D) p*v D φ p) + Λ/2*v D (v D Ω) p
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    (∀ u ∈ Icc uIn t, u < vCurveEps c Λ eps u) →
    IsDoubleNullSolution 3 Λ B Ω r φ →
    (∀ p ∈ B, 0 < r p) →
    IsDoubleNullSolution 3 Λ (P '' B)
      (fun q => Ω (w q)/(b*(-(w q).2)^(b-1))) (r ∘ w) (φ ∘ w) →
    ContDiffOn ℝ 1 H J → (∀ W ∈ J, |H W| ≤ Real.log 2) → MapsTo Prod.snd (P '' B) J →
    ∀ C : ℝ, 0 ≤ C →
    (∀ D ∈ ({left,right} : Set (Set (ℝ × ℝ))), ∀ q ∈ D,
      let Dᵤ := partialU D
      let V := partialV D
      let U := |q.1|
      let W := |q.2|
      let Uc := |curveU q.2|
      |V (V R) q| ≤ C*(U^(2*d^2+3) + U^(d^2+2)*W^(m-1)*Uc^(-(1/2):ℝ) + W^(2*m-2)) ∧
      |Real.sqrt (R q) * V (V Φ) q| ≤ C*(W^(m-2) + U^(2*d^2+5/2)) ∧
      |Dᵤ (V (V Φ)) q| ≤ C*(U^(-(3/2):ℝ)*W^(m-2) + U^(2*d^2+1)) ∧
      |Dᵤ (V L) q| ≤ C*(U^(d^2) + W^(m-1)*U^(-(3/2):ℝ)) ∧
      |Dᵤ (Dᵤ (V R)) q| ≤ C*(U^(d^2)) ∧
      |Dᵤ (V (V R)) q| ≤ C*(U^(2*d^2+2) + U^(d^2+1)*W^(m-1)*Uc^(-(1/2):ℝ)) ∧
      |Dᵤ (V (V L)) q| ≤ C*(U^(2*d^2+1) + U^(-(3/2):ℝ)*W^(m-2)) ∧
      |V (V L) q| ≤ C*(U^(2*d^2+2) + W^(m-2)*Uc^(-(1/2):ℝ)) ∧
      |V (V (V R)) q| ≤ C*(U^(3*d^2+4) + U^(d^2+2)*W^(m-2)*Uc^(-(1/2):ℝ) + W^(2*m-3)) ∧
      |Real.sqrt (R q) * V (V (V Φ)) q| ≤ C*(U^(3*d^2+7/2) + W^(m-3) + W^(m-2)*Uc^(-(1/2):ℝ)*U^(d^2+3/2)) ∧
      |V (V (V L)) q| ≤ C*(U^(3*d^2+3) + W^(m-2)*Uc^(-(1/2):ℝ) + W^(m-3)*U^(-(1/2):ℝ)) ∧
      |V (V (V (V R))) q| ≤ C*(U^(4*d^2+5) + U^(d^2+2)*W^(m-2)*Uc^(-(1/2):ℝ) + W^(m-3))) →
    ∃ C ≥ 0, (∀ x y : ℝ, IntervalIntegrable (fun _ : ℝ => C) volume x y) ∧
    ∀ S ∈ ({Sleft,Sright} : Set (Set (ℝ × ℝ))),
      ∀ x y w : ℝ, (∀ s ∈ Ioc x y, (s,w) ∈ S) → ∀ s : ℝ,
      ‖(Ioc x y).indicator (fun t => g₂ S (t,w)) s‖ ≤ C ∧
      ‖(Ioc x y).indicator (fun t => l₂ S (t,w)) s‖ ≤ C ∧
      ‖(Ioc x y).indicator (fun t => g₃ S (t,w)) s‖ ≤ C ∧
      ‖(Ioc x y).indicator (fun t => l₃ S (t,w)) s‖ ≤ C := by
  intro t B b m Vend J H₀ H χ P F inv back R Φ O d K β curveU left right L Sleft Sright
    v u m₀ n₀ g₂ l₂ g₃ l₃ w hWidth hB hPos hPower hH hSmall hMaps C hC hRows
  let T := F '' (P '' B)
  have ht := uEps_neg he
  have hEnd : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps t hΛ hc ht
  have hb : 0 < b := sub_pos.mpr ha
  have hVend : z < Vend := by
    apply hz.trans
    change firstStripPowerV c eps t < firstStripPowerV c eps (epsilonSeam c Λ eps)
    unfold firstStripPowerV
    apply neg_lt_neg
    rw [abs_of_neg ht,abs_of_neg hEnd]
    exact Real.rpow_lt_rpow (neg_nonneg.mpr hEnd.le) (neg_lt_neg source.hab)
      (by unfold firstStripIndex; positivity)
  have hPcont : ContinuousOn P B := continuous_fst.continuousOn.prodMk
    ((negativePowerChart_contDiffOn b 1).continuousOn.comp continuous_snd.continuousOn
      (fun p hp => hp.2.trans_lt hEnd))
  obtain ⟨hCompact,_,_,_⟩ := seamC3S1_compactPhysicalStrip hΛ hc he hWidth
    hB.2.2.2.1.continuousOn (fun p hp _ => hPos p hp)
  obtain ⟨_,r₀,hr₀,uLo,huLo,wLo,hwLo,cLo,hcLo,uHi,wHi,cHi,hBox⟩ :=
    seamC3S1_compactCorrectedStripScales hΛ hc ha he hWidth hB.2.2.2.1.continuousOn
      (fun p hp _ => hPos p hp) hH hSmall hMaps
  obtain ⟨M,hM,hJets⟩ := seamC3S1_compactCorrectedFirstJets hVend hH
    (hCompact.image_of_continuousOn hPcont) hMaps hPower
  have hSides := seamC3S1_prescribedCorrectedOpenSides hΛ hc ha he hIn source hz hH hMaps hB hPos
  have hFirst (D) (hD : D ∈ ({left,right} : Set (Set (ℝ × ℝ)))) :=
    hJets D (hSides D hD).1 (hSides D hD).2.1.2.1
  obtain ⟨K₂,hK₂,_,hCorr⟩ := seamC3S1_correctedC23SliceDominators
    (S := left) (T := right) (band := T) (x₀ := uIn) (y₀ := t)
    hC hM hr₀ huLo hwLo hcLo hBox (fun D hD => (hSides D hD).2)
    (fun D hD q hq => hFirst D hD q hq.1) hRows
  let K₁ := max (M^2/(2*Real.sqrt r₀)) (M^2+|Λ/2| *M)
  have hK₁ : 0 ≤ K₁ :=
    (div_nonneg (sq_nonneg _) (mul_nonneg two_pos.le (Real.sqrt_nonneg _))).trans (le_max_left _ _)
  have hSideImage (S : Set (ℝ × ℝ)) (hS : S ∈ ({Sleft,Sright} : Set (Set (ℝ × ℝ)))) :
      (F ∘ P) '' S ∈ ({left,right} : Set (Set (ℝ × ℝ))) := by
    rcases show S = Sleft ∨ S = Sright by
      simpa only [mem_insert_iff,mem_singleton_iff] using hS with rfl | rfl
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_singleton _)
  refine seamC3S1_prescribedPhysicalSliceDominators hΛ hc ha he source hz
    hH hMaps hB K₁ K₂ hK₁ hK₂ ?_ ?_
  · intro S hS D q hq
    have hD := hSideImage S hS
    obtain ⟨_,hO,_,hrV,hφU,hφV,_⟩ := hFirst D hD q hq
    exact (seamC3S1_firstForcingBound (Λ := Λ) hr₀
      (hBox q ((hSides D hD).1 hq)).2.2.2 hM hrV hφV hφU hO).2
  · intro S hS D x y w' hSlice s
    have hD := hSideImage S hS
    exact hCorr D hD x y w' (fun t' ht' =>
      ⟨hSlice t' ht',(hSides D hD).1 (hSlice t' ht')⟩) s

end CriticalCollapse.NonColl
