module

public import CriticalCollapse.Proofs.RrChainB.I2CoveredSliceBounds
public import CriticalCollapse.Proofs.RrChainB.I2SliceContinuation
public import CriticalCollapse.Proofs.RrChainB.I2MixedCentre

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- RR-63-DC2-I2, the constructed Region I coverage step
(RR-63A-CLOSE §3 and P63-65-RERUNS §3.3): the maximal mixed
development covers the complete epsilon region. The lapse supplier
is proved from the closed difference bootstrap on covered slices;
no lapse-bound or named missing-predecessor hypothesis is used. The
prescribed cone and background are standing fields; the full centre
data follow from the landed mixed collar. -/
theorem rr63Dc2I2_fullCoverageFromSourceData {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ U > 0, U ≤ 1/2 ∧ ∃ e > 0, e ≤ 1/16 ∧
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let b := vCurveEps c L eps a
      let D := regionIEps uIn a c L eps
      let BG := regionK (c^2) (curveCoeffEps c L 0/4) uIn
      let F := phiCenterLog (cEps c eps)
      ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L BG O r phi →
      HasCenterData BG (phiCenterLog c) O r phi →
      ∀ X : ℝ, b ≤ X → a < b →
      ∀ XL : ℝ → ℝ × ℝ × ℝ,
      (∀ v ∈ Icc a b, (a,v) ∈ BG ∧
        (XL v).1 = r (a,v) ∧ (XL v).2.2 = (1-eps)*phi (a,v)) →
      ∀ {eta : ℝ} {Od rd fd : ℝ × ℝ → ℝ},
      Gcc258.MixedData 3 L uIn a X eta F XL Od rd fd →
      ∀ m : LocRi191.BackwardDevelopment 3 L (Geom.kM uIn a X) (Geom.dataM uIn a X)
        centerLine F (fun p => Real.exp (Gcc258.mixedDatum a F XL p).2.1)
        (fun p => (Gcc258.mixedDatum a F XL p).1)
        (fun p => (Gcc258.mixedDatum a F XL p).2.2),
      LocRi191.IsMaximalBackwardDevelopment m →
      D ⊆ m.domain := by
  obtain ⟨U,hU,hU1,e,he,he16,H⟩ := rr63Dc2I2_lapseOnCoveredSlices hn hL ht
  refine ⟨U,hU,hU1,e,he,he16,?_⟩
  intro c hc uIn hu eps heps a b D BG F O r phi hs hd X hbX hab XL htrace
    eta Od rd fd hmix m hmax
  have ha : a < 0 := uEps_neg heps.1
  have hm := rr63Dc2I2_mixedFullCentre hL ha hmix m hmax
  have hcone (v : ℝ) (hv : v ∈ Icc a b) : 1/2 ≤ partialV m.domain m.radius (a,v) := by
    have hBG : MapsTo (fun v : ℝ => (a,v)) (Icc a b) BG := fun v hv => (htrace v hv).1
    have hData (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ Geom.dataM uIn a X :=
      Or.inr ⟨rfl,hv.1,hv.2.trans hbX⟩
    have hMD : MapsTo (fun v : ℝ => (a,v)) (Icc a b) m.domain :=
      fun v hv => m.contains (hData v hv)
    have hEq : EqOn (fun v => m.radius (a,v)) (fun v => r (a,v)) (Icc a b) := by
      intro t ht
      have hd' : m.radius (a,t) = (XL t).1 := by
        simpa only [Gcc258.mixedDatum,Prod.fst,ite_true] using m.data.2.1 (hData t ht)
      exact hd'.trans (htrace t ht).2.1
    have hM := trace_hasDerivWithinAt hMD
      (m.solution.2.2.2.1.differentiableOn (by norm_num) (a,v) (hMD hv))
    have hB := trace_hasDerivWithinAt hBG
      (hs.2.2.2.1.differentiableOn (by norm_num) (a,v) (hBG hv))
    have hJ := (uniqueDiffOn_Icc hab v hv).eq_deriv _ hM (hB.congr_of_mem hEq hv)
    rw [hJ]
    exact Prio7.rr63B_backgroundOutgoingLower
      (div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)) hL.le hs hd _ (hBG hv)
  obtain ⟨M,hM,hSlices⟩ := H c hc uIn hu eps heps O r phi hs hd X hbX hab XL
    (fun v hv => (htrace v hv).2) m hm
  obtain ⟨_,_,_,HC⟩ := Rm267.gtContM hL hmix m hmax
  apply rr63Dc2I2_coverageFromCoveredSlices ha hbX hM m hSlices
  intro t ht hBound
  obtain ⟨hPc,hPt⟩ := rr63Dc2I2_regionCompactPast (uIn := t) ha hbX
  have hP : Geom.IsBPast (Geom.kM uIn a X) (regionIEps t a c L eps) := by
    refine ⟨fun p hp => ?_,?_⟩
    · have h := hPt.1 hp
      exact ⟨ht.1.trans h.1,h.2⟩
    · intro p hp q hq hqp
      exact hPt.2 p hp q ⟨hp.1.trans hqp.1,hq.2⟩ hqp
  apply HC (regionIEps t a c L eps) (1/2) M hPc hP (by norm_num)
  intro p hp
  have hpD : p ∈ D := ⟨ht.1.trans hp.1.2.1,hp.1.2.2⟩
  exact ⟨by
    have hr := (rr63Dc2I2_mixedRadiusLower hL.le ha hbX m hcone p ⟨hp.1.1,hpD⟩).2
    linarith only [hr],hBound p hp.1⟩

end CriticalCollapse.RrChainB
