module

public import CriticalCollapse.Proofs.RrChainA.SecondLapseBoundaryTrace
public import CriticalCollapse.Proofs.RrChainA.FirstLapseTransport
public import CriticalCollapse.Proofs.Ria279.C3LapseSourceIdentityFive
public import CriticalCollapse.Proofs.Ria279.LapseRectangleTransport
public import Mathlib.Topology.TietzeExtension

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Ria279 Rij276 Rrx294 GammaCe

/-- The differentiated rectangle transport extends to its closed upper
edge by continuity. This permits third lapse transport at the actual
curved boundary using only the C3 solution and the differentiated wave. -/
private theorem rectangleTransportUpper {G : Set (ℝ × ℝ)} {L Q : ℝ × ℝ → ℝ}
    {u a b v : ℝ} (hua : u ≤ a) (hbv : b < v) (hG : UniqueDiffOn ℝ G)
    (hL : ContDiffOn ℝ 1 L G) (hQ : ContDiffOn ℝ 1 Q G)
    (hRect : Icc u a ×ˢ Icc b v ⊆ G) (hEq : EqOn (partialU G L) Q G) :
    partialV G L (a,v)-partialV G L (u,v) = ∫ s in u..a, partialV G Q (s,v) := by
  let R := Icc u a ×ˢ Icc b v
  have hR : IsClosed R := isClosed_Icc.prod isClosed_Icc
  have hCont := (contDiffOn_partialV (n := 0) hQ hG).continuousOn.mono hRect
  let f : C(R,ℝ) := ⟨fun p => partialV G Q p.1,continuousOn_iff_continuous_domRestrict.mp hCont⟩
  obtain ⟨g,hg⟩ := f.exists_restrict_eq hR
  have hEqg (p : ℝ × ℝ) (hp : p ∈ R) : g p = partialV G Q p :=
    congrArg (fun k : C(R,ℝ) => k ⟨p,hp⟩) hg
  let lhs := fun t => partialV G L (a,t)-partialV G L (u,t)
  let rhs := fun t => ∫ s in u..a, g (s,t)
  have hLcont := (contDiffOn_partialV (n := 0) hL hG).continuousOn
  have hLhs : ContinuousOn lhs (Icc b v) :=
    (hLcont.comp (by fun_prop) (fun t ht => hRect ⟨⟨hua,le_rfl⟩,ht⟩)).sub
      (hLcont.comp (by fun_prop) (fun t ht => hRect ⟨⟨le_rfl,hua⟩,ht⟩))
  have hRhs : ContinuousOn rhs (Icc b v) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (by fun_prop) (continuous_const : Continuous (fun _ : ℝ => a))).continuousOn
  have hInt (t : ℝ) (ht : t ∈ Icc b v) :
      rhs t = ∫ s in u..a, partialV G Q (s,t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hua]
    exact fun s hs => hEqg (s,t) ⟨hs,ht⟩
  have hInner : EqOn lhs rhs (Ioo b v) := fun t ht =>
    (ribLapse2_rectangle_transport hua ht.1 ht.2 hG hL hQ hRect hEq).trans
      (hInt t ⟨ht.1.le,ht.2.le⟩).symm
  have hc : Icc b v ⊆ closure (Ioo b v) := by rw [closure_Ioo hbv.ne]
  exact (Set.EqOn.of_subset_closure hInner hLhs hRhs Ioo_subset_Icc_self hc ⟨hbv.le,le_rfl⟩).trans
    (hInt v ⟨hbv.le,le_rfl⟩)

/-- K6d and RR-F1-L1. The exact signed third-anomaly term enters at the
prescribed cone and is transported unchanged. The bulk derivative is in
wave order, which is available on a C3 solution. -/
theorem rrF1L1_actualThirdTransport {n : ℕ} {Λ c eps uIn : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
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
    let h3 := derivWithin h2 (Icc a (epsilonSeam c Λ eps))
    G ⊆ closure (interior G) →
    ∀ p ∈ G, a < p.2 →
      partialV G (partialV G (partialV G L)) p-h3 p.2 =
        (1-eps)^2*partialV D.domain (partialV D.domain (partialV D.domain Lb)) (a,p.2) -
          ∫ t in p.1..a, partialV G (partialV G (partialU G (partialV G L))) (t,p.2) := by
  intro a G ce L Lb h2 h3 hClose p hp hAbove
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 heps.le he16
  have hCe : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hK : 0 < curveCoeffEps c Λ eps := rrP_curveCoefficient_pos hΛ
  have hGS := r63b3srcClipped_epsRegion8 (uIn := uIn) (Λ := Λ) hCe (uEps_neg heps)
  have hB0 : D.domain ⊆ D0 := by
    rw [hDB]
    exact regionK_subset_D0 (rrP_curveCoefficient_pos hΛ)
  have hG0 : G ⊆ D0 := hGS.trans (regionK_subset_D0 hK)
  change D.domainEps = G at hDE
  have hE0 : D.domainEps ⊆ D0 := hDE.symm ▸ hG0
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDE]
    exact D.solutionEps
  have hs0 := LocRi191.gtContU_solution_two hs
  have hsRef := garfExact_solution ce 3 (by norm_num)
  have hL : ContDiffOn ℝ 3 L G :=
    (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub
      ((hsRef.2.2.1.log (fun q hq => (hsRef.2.2.2.2.2.1 q hq).ne')).mono hG0)
  have hFirst := contDiffOn_partialV (n := 2) hL hs.2.1
  have hJet := contDiffOn_partialV (n := 1) hFirst hs.2.1
  have hWave := ribC3lapse_waveSourceRegularity (c := ce) hs0 hG0 hs.2.2.2.2.1
  have hF := contDiffOn_partialV (n := 1) hWave hs.2.1
  have hComm : EqOn (partialU G (partialV G (partialV G L)))
      (partialV G (partialU G (partialV G L))) G :=
    fun q hq => partialU_partialV_comm hFirst hs.2.1 hq (hClose hq)
  let b := (a+p.2)/2
  have hbv : b < p.2 := by dsimp [b]; linarith only [hAbove]
  have hab : a < b := by dsimp [b]; linarith only [hAbove]
  obtain ⟨hMem,hSeg⟩ := rrP_outgoingTransportSegment hΛ hCe (uEps_neg heps) hp hAbove.le
  have hRect : Icc p.1 a ×ˢ Icc b p.2 ⊆ G := by
    intro q hq
    have H := hSeg q.1 hq.1
    exact ⟨H.1,H.2.1,hq.1.2.trans (hab.le.trans hq.2.1),hq.2.2.trans H.2.2.2⟩
  have hTr := rectangleTransportUpper hp.2.1 hbv hs.2.1 hJet hF hRect hComm
  have hBneg : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps a hΛ hCe (uEps_neg heps)
  have hBoundary := rrF1L1_thirdBoundaryTrace (c := c) D hBneg hB0 hE0 p.2 hMem
  rw [hDE] at hBoundary
  change partialV G (partialV G (partialV G L)) (a,p.2) = _ + h3 p.2 at hBoundary
  rw [hBoundary,Prod.mk.eta] at hTr
  linarith only [hTr]

end CriticalCollapse.RrChainA
