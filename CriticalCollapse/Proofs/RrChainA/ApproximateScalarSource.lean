module

public import CriticalCollapse.Proofs.RrChainA.ApproximateStrip
public import CriticalCollapse.Proofs.RrChainC.FirstStripSourceNegativeTriangle
public import CriticalCollapse.Proofs.B0ChainB.SourceExports
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone
public import CriticalCollapse.Proofs.Prio9.BackgroundChart
public import CriticalCollapse.Proofs.Prio9.BackgroundCentre

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set B0 B0x287 B0ChainB Elem Geom Gcc258 LocRi191 DoubleNull NCData Rrx294

/-- The incoming data for the second-strip scalar on a prescribed first-strip
development. The construction gives the actual common-chart trace at the
seam and the scaled background outgoing trace, and proves the approximate
scalar's equation on the full closed second strip. -/
theorem approximateSolutionStrip_scalarFromFirstStrip
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ VCap > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ),
    ∀ V0 ∈ Ioc (0 : ℝ) VCap, ∃ epsCap > 0,
    ∀ eps ∈ Ioo (0 : ℝ) (min epsCap (eps1 uIn)),
      let a := uEps eps
      let v := epsilonSeam (b0c n) Λ eps
      let V := epsilonVSeam n (b0c n) Λ eps
      let Q := kM uIn a v
      let T := strip2 uIn a V
      ∃ ΩB rB φB Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (b0P n uIn V0) ΩB rB φB ∧
        IsDoubleNullSolution 3 Λ (b0D uIn) (paperLapse n ΩB)
          (fun p => rB (toUV n p)) (fun p => φB (toUV n p)) ∧
        HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n ΩB)
          (fun p => rB (toUV n p)) (fun p => φB (toUV n p)) ∧
        IsDoubleNullSolution 3 Λ Q Ω r φ ∧
        IsDoubleNullSolution 3 Λ (regionIEps uIn a (b0c n) Λ eps) Ω r φ ∧
        HasCenterData (regionIEps uIn a (b0c n) Λ eps)
          (phiCenterLog (cEps (b0c n) eps)) Ω r φ ∧
        (∀ w ∈ Icc a v, r (a,w) = rB (a,b0Vchart n w) ∧
          φ (a,w) = (1-eps)*φB (a,b0Vchart n w)) ∧
        let trace := fun p : ℝ × ℝ => φ (p.1,v)+(1-eps)*(φB (a,p.2)-φB (a,V))
        let φa := stripPhiA a V trace
        ContDiffOn ℝ 3 φa T ∧
        (∀ u ∈ Icc uIn a, φa (u,V) = φ (u,v)) ∧
        (∀ w ∈ Icc V 0, φa (a,w) = (1-eps)*φB (a,w)) ∧
        ∀ p ∈ T, 2*partialU T (partialV T φa) p = |p.1|⁻¹*partialV T φa p := by
  obtain ⟨UB,VB,hUB,hVB,HB⟩ := b0Extpos_source n hn Λ hΛ
  obtain ⟨UF,hUF,HF⟩ := RrChainC.rr64b1_sourceNegativeTriangle n hn Λ hΛ
  obtain ⟨US,hUS,eS,heS,_,HS⟩ := RrChainD.strip2G_sourceSeamBetween n hn hΛ
  let U := min UB (min UF (min US (1/2)))
  let VCap := min VB 1
  refine ⟨U,by dsimp [U]; positivity,VCap,lt_min hVB one_pos,?_⟩
  intro uIn hu V0 hV0
  have hCut : |uIn| ≤ U := by
    rw [abs_of_neg hu.2]
    exact (neg_lt.mp hu.1).le
  have huB : |uIn| ≤ UB := hCut.trans (min_le_left _ _)
  have huF : uIn ∈ Ioo (-UF) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans_lt hu.1,hu.2⟩
  have huS : |uIn| ≤ US :=
    (hCut.trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have huHalf : |uIn| ≤ 1/2 :=
    (hCut.trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ΩB,rB,φB,hSOL,hExt⟩ :=
    HB uIn V0 huB hu.2 hV0.1 (hV0.2.trans (min_le_left _ _))
  obtain ⟨paper,dv,mass⟩ := Prio9.bn06_backgroundChart hn hu.2 hV0.1 hSOL.1
  have mono := b0Mono_fromSolution_of_inputs hn hΛ hu.2 hV0.1 hSOL
  have centre := Prio9.bn06_backgroundCentreData (GtMisc.gt19_solution_two paper)
    (fun u hu => by simpa only [toUV,b0VGamma] using (hSOL.2.2 u hu).1)
    (fun u hu => by rw [dv (u,u) ⟨hu.1,le_rfl,hu.2⟩]; exact (hSOL.2.2 u hu).2.2.2)
    (fun u hu => by rw [mass (u,u) ⟨hu.1,le_rfl,hu.2⟩]; exact (hSOL.2.2 u hu).2.1)
    (fun u hu => by simpa only [toUV,b0VGamma] using (hSOL.2.2 u hu).2.2.1)
    (fun p hp => (mono p hp).2.2)
  obtain ⟨eF,heF,source⟩ := HF uIn huF V0 ⟨hV0.1,hV0.2.trans (min_le_right _ _)⟩
  refine ⟨min eF eS,lt_min heF heS,?_⟩
  intro eps he a v V Q T
  have heav : eps < min eF eS := he.2.trans_le (min_le_left _ _)
  have heF' : eps ∈ Ioo (0:ℝ) eF := ⟨he.1,heav.trans_le (min_le_left _ _)⟩
  have hea : uIn < a :=
    ((bn01_between_iff hu.2 (by rw [abs_of_neg hu.2] at huHalf; linarith) he.1).2
      (he.2.trans_le (min_le_right _ _))).1
  have ha := uEps_neg he.1
  obtain ⟨hav,hvStar,hStar,hVlo,_⟩ :=
    HS uIn hu.2 huS eps he.1 (heav.le.trans (min_le_right _ _)) hea
  have hv : v < 0 := hvStar.trans hStar
  have hV : V < 0 := b0Vchart_neg hv
  obtain ⟨vStar,_,O,R,P,G,_,_,_,δ,_,Ωc,rc,φc,hMix,d,_,_,hRI,hRICentre,_,
    hQ,_,_,hScalar,hTrace⟩ :=
    source _ ΩB rB φB hSOL hExt centre eps heF'
  let trace := fun p : ℝ × ℝ => d.scalar (p.1,v)+(1-eps)*(φB (a,p.2)-φB (a,V))
  have hIn : MapsTo (fun u : ℝ => (u,v)) (Icc uIn a) Q :=
    fun _ h => ⟨h.1,h.2,h.2.trans hav.le,le_rfl⟩
  have hOut : MapsTo (fun w : ℝ => (a,w)) (Icc V 0) (b0P n uIn V0) :=
    fun _ h => ⟨hea.le,ha,hVlo.le.trans h.1,h.2.trans hV0.1.le⟩
  have hCorner : d.scalar (a,v) = (1-eps)*φB (a,V) :=
    (hTrace v ⟨hav.le,le_rfl⟩).2.2
  have hUreg : ContDiffOn ℝ 3 (fun u => trace (u,V)) (Icc uIn a) := by
    simpa only [trace,sub_self,mul_zero,add_zero] using (show ContDiffOn ℝ 3 (fun u : ℝ => d.scalar (u,v)) (Icc uIn a) from
      hScalar.comp (by fun_prop) hIn)
  have hVreg : ContDiffOn ℝ 3 (fun w => trace (a,w)) (Icc V 0) := by
    change ContDiffOn ℝ 3
      (fun w => d.scalar (a,v)+(1-eps)*(φB (a,w)-φB (a,V))) (Icc V 0)
    have hOutReg : ContDiffOn ℝ 3 (fun w : ℝ => φB (a,w)) (Icc V 0) :=
      hSOL.1.2.2.2.2.1.comp (by fun_prop) hOut
    exact contDiffOn_const.add (contDiffOn_const.mul (hOutReg.sub contDiffOn_const))
  have hAct : IsDoubleNullSolution 3 Λ Q d.lapse d.radius d.scalar :=
    Model2.isDoubleNullSolution_mono d.solution hQ (gtContU_uniqueDiff_kM hea hav)
  have hMatches := approximateSolutionStrip_scalarData a V trace ha
  refine ⟨ΩB,rB,φB,d.lapse,d.radius,d.scalar,hSOL.1,paper,centre,hAct,hRI,hRICentre,?_,?_,?_,?_,?_⟩
  · intro w hw
    exact (hTrace w hw).2
  · exact approximateSolutionStrip_scalarRegularity ha hUreg hVreg
  · intro u _
    rw [hMatches.1]
    simp [trace]
  · intro w _
    rw [hMatches.2]
    dsimp only [trace]
    rw [hCorner]
    ring
  · exact approximateSolutionStrip_scalarWave hea ha hV (hUreg.of_le (by norm_num))
      (hVreg.of_le (by norm_num))

end CriticalCollapse.RrChainA
