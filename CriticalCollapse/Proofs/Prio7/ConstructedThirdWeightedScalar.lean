module

public import CriticalCollapse.Proofs.Prio7.ConstructedThirdRadius
public import CriticalCollapse.Proofs.Prio7.ThirdWeightedScalarConeTrace
public import CriticalCollapse.Proofs.Prio7.ClippedThirdScalarTransport

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull GarfExact NCData Elem Ri211 Riabc272 Ria279
open Rrx294 GammaCe MiscBGB Rij276 RiEps RrChainA

/-- R63B-4 K6b (RR-63B-STEPS §5.2). Above the seam, the actual
T2-8 trace and the twice-commuted wave bound give the third outgoing
weighted scalar jet on the prescribed development. -/
theorem r63b4_constructedThirdWeightedScalarAboveSeam {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n:ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∃ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      (∀ v, (a,v) ∈ G →
        D.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      ∀ p ∈ G, a < p.2 →
        let w := fun q => Real.sqrt (D.radiusEps q)*(D.phiEps q-phi ce q)
        |partialV G (partialV G (partialV G w)) p| ≤
          B*Real.sqrt (D.radiusEps p)*|p.1|^(ce^2+1)*|p.2|^(-ce^2-2) := by
  obtain ⟨_,_,_,_,_,_,W,hW,U₁,hU₁,e₁,he₁,heMax,H₁⟩ := r63b4_constructedThirdRadiusAndForcing hn hΛ
  obtain ⟨T,hT,U₂,hU₂,e₂,he₂,he16,H₂⟩ := r63b2_thirdWeightedScalarConeTrace hn hΛ
  obtain ⟨_,_,U₃,hU₃,e₃,he₃,_,H₃⟩ := r63b3_rowsOnPrescribedDevelopment hn hΛ
  obtain ⟨U₄,hU₄,H₄⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min U₁ (min U₂ (min U₃ U₄))
  let e := min e₁ (min e₂ e₃)
  refine ⟨T+8*W,by positivity,U,lt_min hU₁ (lt_min hU₂ (lt_min hU₃ hU₄.1)),
    e,lt_min he₁ (lt_min he₂ he₃),(min_le_left _ _).trans heMax,?_⟩
  intro c hc uIn hu eps he a G ce
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  simp only [U,le_min_iff] at huAbs
  obtain ⟨hu₁,hu₂,hu₃,hu₄⟩ := huAbs
  have hCone {b : ℝ} (hb : |uIn| ≤ b) : uIn ∈ Ico (-b) (0:ℝ) := by
    rw [abs_of_neg hu.2] at hb
    exact ⟨by linarith only [hb],hu.2⟩
  have heIn := he.2.trans_le (min_le_right e (eps1 uIn))
  have heMin := he.2.trans_le (min_le_left e (eps1 uIn))
  simp only [e,lt_min_iff] at heMin
  obtain ⟨he₁',he₂',he₃'⟩ := heMin
  have ha := uEps_neg he.1
  obtain ⟨hIn,_,hCl⟩ := H₄ c hc uIn (hCone hu₄) eps ⟨he.1,lt_min (he₂'.trans_le he16) heIn⟩
  obtain ⟨D,hDB,hDG,hdB,hd,hTrace,_,hRows⟩ :=
    H₁ c hc uIn (hCone hu₁) eps ⟨he.1,lt_min he₁' heIn⟩
  change D.domainEps = G at hDG
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := hDG ▸ D.solutionEps
  have hLow := H₃ c hc uIn hu.2 hu₃ eps he.1 he₃' hIn D hDG hd hTrace
  have hGeo (p : ℝ × ℝ) (hp : p ∈ G) : (p.2-p.1)/4 ≤ D.radiusEps p :=
    (hLow p hp).2.2.2.2.2.1
  have hG0 : G ⊆ D0 := r63b3srcClipped_epsD07 hΛ ha
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.1.le (he₂'.le.trans he16)
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  refine ⟨D,hDB,hDG,hdB,hd,hTrace,?_⟩
  intro p hp hAbove w
  let l := (a+p.2)/2
  have hal : a < l := by dsimp [l]; linarith only [hAbove]
  have hlv : l < p.2 := by dsimp [l]; linarith only [hAbove]
  obtain ⟨hMem,hSeg⟩ := rrP_outgoingTransportSegment hΛ hce ha hp hAbove.le
  have hRect : Icc p.1 a ×ˢ Icc l p.2 ⊆ G := by
    intro q hq
    have hh := hSeg q.1 hq.1
    exact ⟨hh.1,hh.2.1,hq.1.2.trans (hal.le.trans hq.2.1),hq.2.2.trans hh.2.2.2⟩
  have hE : D.domainEps ⊆ D0 := hDG.symm ▸ hG0
  have hT' := H₂ c eps uIn (epsilonSeam c Λ eps) hc he.1 he₂'.le hu.2 hu₂
    D hDB hdB hE p hp hAbove hMem.2 (D.radiusEps p) (hGeo p hp)
  change |partialV D.domainEps (partialV D.domainEps (partialV D.domainEps w)) (a,p.2)| ≤ _ at hT'
  rw [hDG] at hT'
  have h := r63b4_thirdWeightedScalarAboveSeam (c := ce) (LocRi191.gtContU_solution_two hs)
    hG0 hs.2.2.2.2.1 hCl hGeo hp.2.1 hal hlv hRect hW.le hT'
    (fun q hq hOff => (hRows q hq hOff).2.2)
  exact h.trans_eq (by ring)

end CriticalCollapse.Prio7
