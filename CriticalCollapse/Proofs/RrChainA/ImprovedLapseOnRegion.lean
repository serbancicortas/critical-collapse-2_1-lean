module

public import CriticalCollapse.Proofs.RrChainA.ImprovedLapseForcing
public import CriticalCollapse.Proofs.RrChainA.FirstLapseBoundary
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Rij276 Rrx294 GammaCe

/-- R63B-4 K4d and RR-F1-L1 at the improved first weight.
The B15 integral, actual anomaly trace and transferred T2-L1 estimate
give the signed and unsigned bound above the seam on the same solution. -/
theorem r63b4_improvedLapseAboveSeam {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ E > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ c eps uIn : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    0 < eps → eps ≤ e → uIn < 0 → |uIn| ≤ U →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∀ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      D.domainEps = G →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps →
      ∀ A ≥ 0, ∀ B ≥ 0, ∀ C ≥ 0,
      let f := fun q => D.phiEps q-phi ce q
      let r := D.radiusEps
      let L := logLapseError D.OmegaEpsSq ce
      let h1 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      (∀ p ∈ G,
        let X := |p.1|/|p.2|
        let W := |p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)
        (p.2-p.1)/4 ≤ r p ∧ r p ≤ |p.1| ∧ (r p)^2*X^(ce^2) ≤ 1 ∧
        partialU G r p ≤ 0 ∧
        |partialV G f p| ≤ A*(r p)^2*W ∧
        |partialU G f p| ≤ B*r p*W*|p.2| ∧
        D.OmegaEpsSq p ≤ C*X^(ce^2)) →
      let J := E+(4/3)*B+4*A+4*A*B+2*|Λ| *C
      ∀ p ∈ G, a < p.2 →
        let W := |p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2)
        |partialV G L p-h1 p.2| ≤ J*r p*W ∧
        |partialV G L p| ≤ J*r p*W+|h1 p.2| := by
  obtain ⟨E,hE,U,hU,e,he,he16,H⟩ := rrF1L1_firstBoundaryConverted hn hΛ
  refine ⟨E,hE,U,hU,e,he,he16,?_⟩
  intro c eps uIn hc heps heCut huIn hu a G ce D hDB hDG hD hd
    A hA B hB C hC f r L h1 hRows J p hp hpAbove W
  have ha := uEps_neg heps
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 heps.le (heCut.trans he16)
  have hdlo : 3/4 ≤ ce^2 := hShift.2.2.2.1.le
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hdlo])
  have hcAbs : |ce| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg ce) zero_le_one,sq_abs,one_pow]
    exact hShift.2.2.2.2.1.trans hc1.le
  have hG0 := (r63b3srcClipped_epsRegion8 (uIn := uIn) (Λ := Λ) hce ha).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  change D.domainEps = G at hDG
  have hs : IsDoubleNullSolution 2 Λ G D.OmegaEpsSq r D.phiEps := by
    rw [← hDG]
    exact LocRi191.gtContU_solution_two D.solutionEps
  obtain ⟨_,hSeg⟩ := rrP_outgoingTransportSegment hΛ hce ha hp hpAbove.le
  have hRad (s : ℝ) (ht : s ∈ Icc p.1 a) : r (s,p.2) ≤ r p := by
    have hSeg' (w : ℝ) (hw : w ∈ uIcc p.1 s) : (w,p.2) ∈ G := by
      rw [uIcc_of_le ht.1] at hw
      exact hSeg w ⟨hw.1,hw.2.trans ht.2⟩
    have hFTC := Energy2.integral_partialU_segment hs.2.1
      (hs.2.2.2.1.of_le (by norm_num)) hSeg'
    have hInt := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ht.1
      (fun w hw => neg_nonneg.mpr ((hRows _ (hSeg w ⟨hw.1,hw.2.trans ht.2⟩)).2.2.2.1))
    rw [intervalIntegral.integral_neg,hFTC] at hInt
    exact sub_nonpos.mp (neg_nonneg.mp hInt)
  obtain ⟨hGap,hRU,hSmall,_,_⟩ := hRows p hp
  have hBulk := r63b4_improvedLapseIncomingSegment hs hd hG0 hcAbs hdlo hA hB hC
    hp.2.1 hpAbove.le (hG0 hp).2 hSeg hRad hRU (by linarith only [hGap]) hSmall
    (fun s ht => (hRows _ (hSeg s ht)).2.2.2.2)
  have hEnd := hSeg a ⟨hp.2.1,le_rfl⟩
  let bg := (1-eps)^2*derivWithin (fun w =>
      Real.log (D.OmegaSq (a,w))-Real.log (garfinkleGamma c (a,w)/2))
        (Icc a (epsilonSeam c Λ eps)) p.2
  have htrace := rrF1L1_actualFirstTransport hΛ hce heps D hDG (a,p.2) hEnd hpAbove
  rw [intervalIntegral.integral_same,sub_zero] at htrace
  change partialV G L (a,p.2)-h1 p.2 = bg at htrace
  have hbnd := (H c eps uIn hc heps heCut huIn hu D hDB hD p hp hpAbove).2 (r p) hGap
  change |bg| ≤ E*r p*W at hbnd
  have hSplit : partialV G L p-h1 p.2 =
      (partialV G L p-partialV G L (a,p.2))+bg := by
    rw [← htrace]
    ring
  have hSigned : |partialV G L p-h1 p.2| ≤ J*r p*W := by
    rw [hSplit]
    exact ((abs_add_le _ _).trans (add_le_add hBulk hbnd)).trans_eq (by dsimp only [J,W]; ring)
  have hTri := abs_add_le (partialV G L p-h1 p.2) (h1 p.2)
  rw [sub_add_cancel] at hTri
  exact ⟨hSigned,hTri.trans (add_le_add hSigned le_rfl)⟩

end CriticalCollapse.RrChainA
