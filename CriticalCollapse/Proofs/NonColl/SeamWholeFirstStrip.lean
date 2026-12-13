module

public import CriticalCollapse.Proofs.NonColl.SeamPhysicalFirstStrip

@[expose] public section

namespace CriticalCollapse.NonColl

open Set NCData Elem Rrx294 RrChainC
open scoped Topology

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4). Once the common
first-strip solution and the Region I matching patch are supplied,
one band covers the entire physical first-strip seam, including the
initial-cone and matching-curve endpoints. The band stays within the
open interval of outgoing labels whose inverse curve lies in the
regular Region I patch. -/
theorem seamC3S1_classicalAlongWholeFirstStrip
    {c Λ uIn : ℝ} (hΛ : Λ < 0) (hc : c ≠ 0) (hIn : uIn < 0)
    (hCut : |uIn| < (curveCoeffEps c Λ 0)^(-(1 / (c^2+1)))) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
    let v := uEps ε
    let B := firstStrip c Λ uIn ε
    let C := vCurveEps c Λ ε
    let E := inverseEpsilonCurve c Λ ε
    ∀ {D R : Set (ℝ × ℝ)} {K : Set ℝ} {Ω r φ : ℝ × ℝ → ℝ},
    IsOpen K → K ⊆ Ioo uIn v → E v ∈ K →
    MapsTo (fun u => (u,C u)) K R → R ⊆ D → R ⊆ closure (interior R) →
    IsClosed D → IsDoubleNullSolution 2 Λ D Ω r φ →
    IsDoubleNullSolution 3 Λ R Ω r φ → (∀ p ∈ D, 0 < r p) → B ⊆ D →
    IsDoubleNullSolution 3 Λ (B ∩ Prod.snd ⁻¹' Iio v) Ω r φ →
    IsDoubleNullSolution 3 Λ (B ∩ Prod.snd ⁻¹' Ioi v) Ω r φ →
    ∃ δ > 0,
      let Q := B ∩ Prod.snd ⁻¹' Icc (v-δ) (v+δ)
      let L := fun p => Real.log (Ω p)
      B ∩ Prod.snd ⁻¹' {v} ⊆ Q ∧ IsDoubleNullSolution 3 Λ Q Ω r φ ∧
      ∀ A ⊆ Q, UniqueDiffOn ℝ A → ∀ p ∈ B ∩ Prod.snd ⁻¹' {v},
        (∀ i j : ℕ, i+j ≤ 3 →
          Filter.Tendsto ((partialU A)^[i] ((partialV A)^[j] φ)) (𝓝[A] p)
            (𝓝 (((partialU Q)^[i] ((partialV Q)^[j] φ)) p)) ∧
          Filter.Tendsto ((partialU A)^[i] ((partialV A)^[j] L)) (𝓝[A] p)
            (𝓝 (((partialU Q)^[i] ((partialV Q)^[j] L)) p))) ∧
        (∀ i j : ℕ, i+j ≤ 4 →
          Filter.Tendsto ((partialU A)^[i] ((partialV A)^[j] r)) (𝓝[A] p)
            (𝓝 (((partialU Q)^[i] ((partialV Q)^[j] r)) p))) := by
  obtain ⟨ε₀,hε₀,hCross⟩ := seamC3S1_firstStripCrossingCutoff hΛ hc hIn hCut
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε v B C E D R K Ω r φ hK hKr hvK hCurve hRD hRc hClosed hCommon hI hr hB hLeft hRight
  obtain ⟨hce,hav,hlo,hhi⟩ := hCross ε hε
  have hE : Continuous E := by
    unfold E inverseEpsilonCurve
    exact ((Real.continuous_rpow_const (by positivity)).comp
      (continuous_id.neg.div_const _)).neg
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp ((hK.preimage hE).mem_nhds hvK)
  let δ := min d (min (v - C uIn) (epsilonSeam c Λ ε - v)) / 4
  have hδ : 0 < δ := div_pos (lt_min hd (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi))) (by norm_num)
  have hδd : 2*δ < d := by
    dsimp only [δ]
    linarith [min_le_left d (min (v-C uIn) (epsilonSeam c Λ ε-v))]
  have hδlo : C uIn < v-2*δ := by
    dsimp only [δ]
    linarith [(min_le_right d _).trans (min_le_left (v-C uIn) (epsilonSeam c Λ ε-v))]
  have hδhi : v+2*δ < epsilonSeam c Λ ε := by
    dsimp only [δ]
    linarith [(min_le_right d _).trans (min_le_right (v-C uIn) (epsilonSeam c Λ ε-v))]
  have hRange : MapsTo E (Icc (v-2*δ) (v+2*δ)) K := by
    intro w hw
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hw.1],by linarith [hw.2]⟩
  let S := B ∩ Prod.snd ⁻¹' Ioo (v-2*δ) v
  let T := B ∩ Prod.snd ⁻¹' Ioo v (v+2*δ)
  have hCalculus (J : Set ℝ) (hJ : IsOpen J) (hJsub : J ⊆ Icc (v-2*δ) (v+2*δ)) :=
    seamC3S1_firstStripBandCalculus hΛ hce hε.1 hav.le hδlo hδhi hJsub hJ.uniqueDiffOn
      (by rw [hJ.interior_eq]; exact subset_closure)
  have hS : IsDoubleNullSolution 3 Λ S Ω r φ := by
    apply Model2.isDoubleNullSolution_mono hLeft (fun _ hp => ⟨hp.1,hp.2.2⟩)
    exact (hCalculus _ isOpen_Ioo fun _ hw => ⟨hw.1.le,by linarith [hw.2]⟩).1
  have hT : IsDoubleNullSolution 3 Λ T Ω r φ := by
    apply Model2.isDoubleNullSolution_mono hRight (fun _ hp => ⟨hp.1,hp.2.1⟩)
    exact (hCalculus _ isOpen_Ioo fun _ hw => ⟨by linarith [hw.1],hw.2.le⟩).1
  have hBand := seamC3S1_classicalOnPhysicalFirstStripBand hΛ hce hε.1 hav.le hδlo
    (by linarith : v-2*δ < v-δ) (by linarith : v-δ < v)
    (by linarith : v < v+δ) (by linarith : v+δ < v+2*δ) hδhi
    hK hKr hRange hCurve hRD hRc hClosed hCommon hI hr (fun _ hp => hB hp.1) hS hT
  have hCover : B ∩ Prod.snd ⁻¹' {v} ⊆ B ∩ Prod.snd ⁻¹' Icc (v-δ) (v+δ) := by
    intro p hp
    have heq : p.2 = v := hp.2
    exact ⟨hp.1,(show p.2 ∈ Icc (v-δ) (v+δ) by rw [heq]; exact ⟨by linarith,by linarith⟩)⟩
  exact ⟨δ,hδ,hCover,hBand.1,fun A hA hUnique p hp => hBand.2 A hA hUnique p (hCover hp)⟩

end CriticalCollapse.NonColl
