module

public import CriticalCollapse.Proofs.RrChainA.SecondLapseBoundaryTrace
public import CriticalCollapse.Proofs.RrChainA.SecondLapseForcing
public import CriticalCollapse.Proofs.RrChainA.FirstLapseTransport

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Rij276 Rrx294 GammaCe

/-- K5d and RR-F1-L1. On the actual above-seam incoming segment,
the signed second-lapse transport has the exact physical boundary jet
and the distinct cosmological shift term. -/
theorem rrF1L1_actualSecondTransport {n : ℕ} {Λ c eps uIn : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (heps : 0 < eps) (he16 : eps ≤ 1/16)
    (D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (hDB : D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn)
    (hDE : D.domainEps = regionIEps uIn (uEps eps) c Λ eps) :
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    let L := logLapseError D.OmegaEpsSq ce
    let Lb := logLapseError D.OmegaSq c
    let h2 := fun v => eps*(2-eps)*
      (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
        partialV D.domain D.radius (a,v)-
        (partialV D.domain (partialV D.domain D.radius) (a,v)/
          partialV D.domain D.radius (a,v))^2)
    let F := fun q =>
      -(partialV G (partialU G D.phiEps) q * partialV G D.phiEps q +
        partialU G D.phiEps q * partialV G (partialV G D.phiEps) q -
        (partialV G (partialU G (phi ce)) q * partialV G (phi ce) q +
          partialU G (phi ce) q * partialV G (partialV G (phi ce)) q)) +
        (Λ/2)*partialV G D.OmegaEpsSq q
    G ⊆ closure (interior G) →
    ∀ p ∈ G, a < p.2 →
      partialV G (partialV G L) p+Λ/2-h2 p.2 =
        (1-eps)^2*(partialV D.domain (partialV D.domain Lb) (a,p.2)+Λ/2)+
          eps*(2-eps)*Λ/2-∫ t in p.1..a, F (t,p.2) := by
  intro a G ce L Lb h2 F hClose p hp hAbove
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 heps.le he16
  have hCe : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hG := r63b3srcClipped_epsRegion8 (uIn := uIn) (Λ := Λ) hCe (uEps_neg heps)
  have hB0 : D.domain ⊆ D0 := by
    rw [hDB]
    exact regionK_subset_D0 (rrP_curveCoefficient_pos hΛ)
  have hG0 : G ⊆ D0 := hG.trans (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  change D.domainEps = G at hDE
  have hE0 : D.domainEps ⊆ D0 := hDE.symm ▸ hG0
  have hSol : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDE]
    exact D.solutionEps
  have hRef := Model2.isDoubleNullSolution_mono (garfExact_solution ce 3 (by norm_num)) hG0 hSol.2.1
  obtain ⟨hMem,hSeg⟩ := rrP_outgoingTransportSegment hΛ hCe (uEps_neg heps) hp hAbove.le
  have hBneg : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps a hΛ hCe (uEps_neg heps)
  have hTrace := rrF1L1_secondBoundaryTrace (c := c) D hBneg hB0 hE0 p.2 hMem
  rw [hDE] at hTrace
  exact rrF1L1_secondJetShiftedTransport hSol hRef hp.2.1
    (fun t ht => ⟨hSeg t ht,hClose (hSeg t ht)⟩) hTrace

end CriticalCollapse.RrChainA
