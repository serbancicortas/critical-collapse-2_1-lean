module

public import CriticalCollapse.Proofs.RrChainA.ClippedPast
public import CriticalCollapse.Proofs.RrChainA.ImprovedLapseOnRegion
public import CriticalCollapse.Proofs.RrChainA.ImprovedLapseSeamTransport
public import CriticalCollapse.Proofs.RrChainA.CleanLapseBelowSeam

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Rij276 Rrx294 GammaCe

/-- R63B-4 K4d–K4e, RR-63B-STEPS L217–218. The improved log-lapse
transport on the closed region uses the same solution on both sides of
the seam. The physical estimate retains the background lapse on the
primitive of the signed cone anomaly. -/
theorem r63b4_improvedLapseClosedWeights {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ E > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c eps uIn : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    0 < eps → eps < e → uIn < 0 → |uIn| ≤ U → uIn < uEps eps →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∀ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      D.domainEps = G →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps →
      ∀ A ≥ 0, ∀ B ≥ 0, ∀ C ≥ 1,
      let f := fun q => D.phiEps q-phi ce q
      let r := D.radiusEps
      let L := logLapseError D.OmegaEpsSq ce
      let h1 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      let H := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))
      (∀ p ∈ G,
        let X := |p.1|/|p.2|
        let Z := |p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)
        (p.2-p.1)/4 ≤ r p ∧ r p ≤ |p.1| ∧ (r p)^2*X^(ce^2) ≤ 1 ∧
        partialU G r p ≤ 0 ∧ 0 ≤ partialV G r p ∧
        |partialV G f p| ≤ A*(r p)^2*Z ∧
        |partialU G f p| ≤ B*r p*Z*|p.2| ∧
        D.OmegaEpsSq p ≤ C*X^(ce^2)) →
      let J := E+(4/3)*B+4*A+4*A*B+2*|Λ| *C
      ∀ p ∈ G,
        |partialV G L p-(if a < p.2 then h1 p.2 else 0)| ≤
          J*r p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2)) ∧
        |L p-(if a < p.2 then H p.2 else 0)| ≤
          4*J*r p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2+1/2)) ∧
        |D.OmegaEpsSq p-lapse ce p| ≤
          C*(4*J)*r p*(|p.1|^(2*ce^2+1/2)*|p.2|^(-2*ce^2+1/2))+
          16*C*lapse ce p*|(if a < p.2 then H p.2 else 0)| := by
  obtain ⟨E,hE,U,hU,e,he,he16,HA⟩ := r63b4_improvedLapseAboveSeam hn hΛ
  obtain ⟨L,hL,UL,hUL,eL,heL,hecap,HB⟩ := rrF1L1_cleanBelowSeam_source hn hΛ
  refine ⟨E+L,by positivity,min U UL,lt_min hU hUL,min e eL,lt_min he heL,
    (min_le_right _ _).trans hecap,?_⟩
  intro c eps uIn hc heps he' hu hU' hi a G ce D hDom hDE hData hd
    A hA B hB C hC f r ℓ h1 H hRows J
  have h16 : eps ≤ 1/16 := (he'.le.trans (min_le_left _ _)).trans he16
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hshift := rrP_parameterShifts hc₀ hc₁ heps.le h16
  have hd₀ : 3/4 ≤ ce^2 := hshift.2.2.2.1.le
  have hd₁ : ce^2 ≤ 1 := hshift.2.2.2.2.1.trans hc₁.le
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hd₀])
  have ha := uEps_neg heps
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce ha).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq r D.phiEps := by
    rw [← hDE]
    exact D.solutionEps
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hJA : E+(4/3)*B+4*A+4*A*B+2*|Λ| *C ≤ J := by
    dsimp [J]
    linarith only [hL]
  have hJB : L ≤ J := by
    dsimp [J]
    have h1 := mul_nonneg hA hB
    have h2 := mul_nonneg (abs_nonneg Λ) hC0
    nlinarith only [hE,hA,hB,h1,h2]
  have hJ : 0 ≤ J := hL.le.trans hJB
  have hAbove := HA c eps uIn hc heps (he'.le.trans (min_le_left _ _)) hu
    (hU'.trans (min_le_left _ _)) D hDom hDE hData hd A hA B hB C hC0
    (fun p hp => by
      obtain ⟨h0,h1,h2,h3,_,h4,h5,h6⟩ := hRows p hp
      exact ⟨h0,h1,h2,h3,h4,h5,h6⟩)
  have hBelow := HB c hc uIn hu (hU'.trans (min_le_right _ _)) eps heps
    (he'.trans_le (min_le_right _ _)) hi D.OmegaEpsSq r D.phiEps hs hd
  have hSigned (p : ℝ × ℝ) (hp : p ∈ G) :
      |partialV G ℓ p-(if a < p.2 then h1 p.2 else 0)| ≤
        J*r p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2)) := by
    have hr := (hd.1 p hp).1
    by_cases h : a < p.2
    · rw [ite_eq_left h]
      exact (hAbove p hp h).1.trans (by gcongr)
    · rw [ite_eq_right h,sub_zero]
      exact (hBelow p hp (le_of_not_gt h)).2.2.2.1.trans (by gcongr)
  intro p hp
  have hp0 := hG0 hp
  have hpTop : p.2 ≤ epsilonSeam c Λ eps :=
    (r63b3_regionIEps_compactPast ha).2.1 hp |>.2.2.2
  have hSeg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ G :=
    ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hInt := r63b4_improvedLogLapseSeamTransport D (hDE.symm ▸ hG0) hd₀
    hp.2.1 hp0.1 hpTop hp0.2 hJ
    (fun t ht => hDE.symm ▸ hSeg t ht) (hDE.symm ▸ hd)
    (fun t ht => by rw [hDE]; exact (hRows _ (hSeg t ht)).2.2.2.2.1)
    (fun t ht => by rw [hDE]; exact hSigned _ (hSeg t ht))
  have hLog : |ℓ p-(if a < p.2 then H p.2 else 0)| ≤
      4*J*r p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2+1/2)) := hInt
  exact ⟨hSigned p hp,hLog,r63b4_improvedPhysicalLapse hG0 hp
    (hs.2.2.2.2.2.1 _ hp) hC hd₁ le_rfl (hRows p hp).2.2.2.2.2.2.2 hLog⟩

end CriticalCollapse.RrChainA
