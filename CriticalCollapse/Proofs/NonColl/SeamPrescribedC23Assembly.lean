module

public import CriticalCollapse.Proofs.NonColl.SeamC23PhysicalDomination
public import CriticalCollapse.Proofs.NonColl.SeamPrescribedBandWithC23

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory NCData Elem GammaCe EpsChainB RrChainA RrChainB RrChainC Rrx294
open scoped Topology

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, prescribed-geometry application).
For a fixed member of the prescribed first-strip family, every C23 row
in its actual corrected chart gives the physical majorant used in the
seam pasting theorem. The resulting matched band is in the original
double-null gauge and includes the entire seam of that strip. -/
theorem seamC3S1_prescribedBandFromC23Rows
    {c Λ uIn : ℝ} (hΛ : Λ < 0) (hc : c ≠ 0) (hIn : uIn < 0)
    (hCut : |uIn| < (curveCoeffEps c Λ 0)^(-(1/(c^2+1)))) :
    ∃ ε₀ > 0, ∀ eps ∈ Ioo 0 ε₀,
    let t := uEps eps
    let B := firstStrip c Λ uIn eps
    let G := regionIEps uIn t c Λ eps
    ∀ {Ω r φ : ℝ × ℝ → ℝ},
    ((cEps c eps)^2 < 1) →
    IsDoubleNullSolution 2 Λ (G ∪ B) Ω r φ →
    IsDoubleNullSolution 3 Λ G Ω r φ →
    (∀ p ∈ G ∪ B, p.1 < p.2 → 0 < r p) →
    ∀ (source : NonCollapsingSolutionData t (epsilonSeam c Λ eps) eps Λ)
      (z : ℝ), z < firstStripPowerV c eps t →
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
    let Lhat := fun q => Real.log (O q)
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    IsDoubleNullSolution 3 Λ B Ω r φ →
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
      |Dᵤ (V Lhat) q| ≤ C*(U^(d^2) + W^(m-1)*U^(-(3/2):ℝ)) ∧
      |Dᵤ (Dᵤ (V R)) q| ≤ C*(U^(d^2)) ∧
      |Dᵤ (V (V R)) q| ≤ C*(U^(2*d^2+2) + U^(d^2+1)*W^(m-1)*Uc^(-(1/2):ℝ)) ∧
      |Dᵤ (V (V Lhat)) q| ≤ C*(U^(2*d^2+1) + U^(-(3/2):ℝ)*W^(m-2)) ∧
      |V (V Lhat) q| ≤ C*(U^(2*d^2+2) + W^(m-2)*Uc^(-(1/2):ℝ)) ∧
      |V (V (V R)) q| ≤ C*(U^(3*d^2+4) + U^(d^2+2)*W^(m-2)*Uc^(-(1/2):ℝ) + W^(2*m-3)) ∧
      |Real.sqrt (R q) * V (V (V Φ)) q| ≤ C*(U^(3*d^2+7/2) + W^(m-3) + W^(m-2)*Uc^(-(1/2):ℝ)*U^(d^2+3/2)) ∧
      |V (V (V Lhat)) q| ≤ C*(U^(3*d^2+3) + W^(m-2)*Uc^(-(1/2):ℝ) + W^(m-3)*U^(-(1/2):ℝ)) ∧
      |V (V (V (V R))) q| ≤ C*(U^(4*d^2+5) + U^(d^2+2)*W^(m-2)*Uc^(-(1/2):ℝ) + W^(m-3))) →
    ∃ δ > 0,
      let Q := B ∩ Prod.snd ⁻¹' Icc (t-δ) (t+δ)
      let L := fun p => Real.log (Ω p)
      B ∩ Prod.snd ⁻¹' {t} ⊆ Q ∧ IsDoubleNullSolution 3 Λ Q Ω r φ ∧
      ∀ A ⊆ Q, UniqueDiffOn ℝ A → ∀ p ∈ B ∩ Prod.snd ⁻¹' {t},
        (∀ i j : ℕ, i+j ≤ 3 →
          Filter.Tendsto ((partialU A)^[i] ((partialV A)^[j] φ)) (𝓝[A] p)
            (𝓝 (((partialU Q)^[i] ((partialV Q)^[j] φ)) p)) ∧
          Filter.Tendsto ((partialU A)^[i] ((partialV A)^[j] L)) (𝓝[A] p)
            (𝓝 (((partialU Q)^[i] ((partialV Q)^[j] L)) p))) ∧
        (∀ i j : ℕ, i+j ≤ 4 →
          Filter.Tendsto ((partialU A)^[i] ((partialV A)^[j] r)) (𝓝[A] p)
            (𝓝 (((partialU Q)^[i] ((partialV Q)^[j] r)) p))) := by
  obtain ⟨e₁,he₁,hCross⟩ := seamC3S1_firstStripCrossingCutoff hΛ hc hIn hCut
  obtain ⟨e₂,he₂,hWidth⟩ := exists_smallEps_orderCutoff hΛ hc hCut
  obtain ⟨e₃,he₃,hBand⟩ := seamC3S1_prescribedBandWithC23Majorant hΛ hc hIn hCut
  refine ⟨min e₁ (min e₂ e₃),lt_min he₁ (lt_min he₂ he₃),?_⟩
  intro eps he t B G Ω r φ ha hCommon hRegion hr source z hz
    b m Vend J H₀ H χ P F inv back R Φ O d K β curveU left right Lhat
    w hB hPower hH hHsmall hMaps C hC hRows
  have hTail : eps < min e₂ e₃ := he.2.trans_le (min_le_right _ _)
  obtain ⟨hd,hu,_,_⟩ := hCross eps ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have hWidth' := (hWidth eps he.1 (hTail.trans_le (min_le_left _ _))).2
  have hWide := vCurveEps_gt_u_onInterval hΛ hd hIn (uEps_neg he.1) hWidth'
  have hPos (p : ℝ × ℝ) (hp : p ∈ B) : 0 < r p :=
    hr p (Or.inr hp) ((hWide p.1 ⟨hp.1.1,hp.1.2.1⟩).trans_le hp.1.2.2.1)
  obtain ⟨M,_,hIntegral,hMajorant⟩ := seamC3S1_physicalDominationFromC23Rows hΛ hd ha
    he.1 hu source hz hWide hB hPos hPower hH hHsmall hMaps C hC hRows
  have hSₗ : IsDoubleNullSolution 3 Λ (B ∩ Prod.snd ⁻¹' Iio t) Ω r φ :=
    Model2.isDoubleNullSolution_mono hB inter_subset_left
    (hB.2.1.inter (isOpen_Iio.preimage continuous_snd))
  have hSᵣ : IsDoubleNullSolution 3 Λ (B ∩ Prod.snd ⁻¹' Ioi t) Ω r φ :=
    Model2.isDoubleNullSolution_mono hB inter_subset_left
    (hB.2.1.inter (isOpen_Ioi.preimage continuous_snd))
  refine hBand eps ⟨he.1,hTail.trans_le (min_le_right _ _)⟩ hCommon hRegion hr
    hSₗ hSᵣ (hIntegral uIn t) ?_
  intro A hA U V M' H' G₃ N₃ x y w' hSlice s
  exact (hMajorant A hA x y w' hSlice s).2.2

end CriticalCollapse.NonColl
