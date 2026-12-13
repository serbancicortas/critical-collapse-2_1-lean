module

public import CriticalCollapse.Proofs.RrChainA.FirstLapseBoundary
public import CriticalCollapse.Proofs.RrChainA.FirstLapseMajorant

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Rij276 Rrx294 GammaCe

/-- R63B-4 K2a and RR-F1-L1, first derivative above the seam
(arXiv v1 L.1203; RR-F1-DOWNSTREAM L50–58). The exact signed transport and
both first-order scalar bounds give the renormalized estimate and its
unsigned consequence on the actual domain. The analytic inputs are the
pointwise K1 and C0 lapse rows for this same development. -/
theorem rrF1L1_firstSignedAboveSeam {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∀ c eps uIn : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    0 < eps → eps ≤ epsB → uIn < 0 → |uIn| ≤ U →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    let K := curveCoeffEps c Λ eps
    let δ := (1-ce^2)*(3+2*ce^2)/2
    ∀ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      D.domainEps = G →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      let f := fun q => D.phiEps q-phi ce q
      let L := logLapseError D.OmegaEpsSq ce
      let h1 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      ∀ A ≥ 0, ∀ C ≥ 0,
        (∀ p ∈ G, |p.1| ≤ 1 ∧ D.OmegaEpsSq p ≤ C*(|p.1|/|p.2|)^(ce^2) ∧
          |partialU G f p| ≤ A*|p.1|^δ ∧
          |partialV G f p| ≤ A*(|p.1| *(|p.1|/|p.2|)^(ce^2)+|p.1|^δ)) →
        let J := B+((1+A)*A+|Λ|/2*C)*K^(1/2-ce^2)+((1+A)*A)/δ+2*A
        ∀ p ∈ G, a < p.2 →
          |partialV G L p-h1 p.2| ≤ J*(|p.1|^δ*Real.sqrt (|p.1|/|p.2|)) ∧
          |partialV G L p| ≤ J*(|p.1|^δ*Real.sqrt (|p.1|/|p.2|))+|h1 p.2| := by
  obtain ⟨B,hB,U,hU,e,he,he16,H⟩ := rrF1L1_firstBoundaryConverted hn hΛ
  refine ⟨B,hB,U,hU,e,he,he16,?_⟩
  intro c eps uIn hc heps hecut huIn hUC a G ce K δ D hDB hDG hD f L h1 A hA C hC hRows J p hp ha
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 heps.le (hecut.trans he16)
  have hce0 : 1/2 ≤ ce^2 := by linarith only [hShift.2.2.2.1]
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hce0])
  have hce1 : ce^2 < 1 := hShift.2.2.2.2.1.trans_lt hc1
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hG := r63b3srcClipped_epsRegion8 (uIn := uIn) (Λ := Λ) hce (uEps_neg heps)
  have hG0 := hG.trans (regionK_subset_D0 hK)
  have hs : IsDoubleNullSolution 2 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDG]
    exact LocRi191.gtContU_solution_two D.solutionEps
  have hg := Model2.isDoubleNullSolution_mono (garfExact_solution ce 2 le_rfl) hG0 hs.2.1
  have hSegment := (rrP_outgoingTransportSegment hΛ hce (uEps_neg heps) hp ha.le).2
  have hI := rrF1L1_firstForcingOnSegment hs hG hK hce0 hce1 hA hC hRows
    p hp a hp.2.1 ha.le hSegment
  have hBnd := (H c eps uIn hc heps hecut huIn hUC D hDB hD p hp ha).1
  have hTransport := rrF1L1_actualFirstTransport hΛ hce heps D hDG p hp ha
  let Q := (1-eps)^2*derivWithin (fun w =>
    Real.log (D.OmegaSq (a,w))-Real.log (garfinkleGamma c (a,w)/2))
      (Icc a (epsilonSeam c Λ eps)) p.2
  let F := fun q => -(partialU G D.phiEps q*partialV G D.phiEps q-
    partialU G (phi ce) q*partialV G (phi ce) q)+(Λ/2)*D.OmegaEpsSq q
  let w := |p.1|^δ*Real.sqrt (|p.1|/|p.2|)
  change |Q| ≤ B*w at hBnd
  change partialV G L p-h1 p.2 = Q-∫ s in p.1..a, F (s,p.2) at hTransport
  have eI : (∫ s in p.1..a, F (s,p.2)) =
      ∫ s in p.1..a, partialU G (partialV G L) (s,p.2) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hp.2.1]
    intro s hs'
    exact (rrF1L1_firstJetForcing hs hg (hSegment s hs')).symm
  rw [eI] at hTransport
  let T := ∫ s in p.1..a, partialU G (partialV G L) (s,p.2)
  have hClean : |partialV G L p-h1 p.2| ≤ J*w := by
    rw [hTransport]
    calc
      _ ≤ |Q|+|T| := abs_sub _ _
      _ ≤ B*w+((((1+A)*A+|Λ|/2*C)*K^(1/2-ce^2))+((1+A)*A)/δ+2*A)*w :=
        add_le_add hBnd hI
      _ = _ := by dsimp only [J]; ring
  refine ⟨hClean,?_⟩
  have htri := abs_add_le (partialV G L p-h1 p.2) (h1 p.2)
  rw [sub_add_cancel] at htri
  exact htri.trans (add_le_add hClean le_rfl)

end CriticalCollapse.RrChainA
