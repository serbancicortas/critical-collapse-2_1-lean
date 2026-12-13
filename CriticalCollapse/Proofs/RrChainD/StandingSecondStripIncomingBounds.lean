module

public import CriticalCollapse.Proofs.RrChainD.FirstStripPrescribedCorrectedPointwise
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone
public import CriticalCollapse.Proofs.RrChainD.SourceRegionICoverage
public import CriticalCollapse.Proofs.Rrx294.ApproximateFields
public import CriticalCollapse.Proofs.BnChainA.RegionISourceIdentification

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set B0 B0x287 Elem NCData Rrx294 Ri211 Gcc258 Geom LocRi191 MiscBGB

/-- STRIP2-CLOSE §§2–3, incoming data on N. The four quantitative
incoming bounds follow on the prescribed mixed development for every
standing background. The pointwise first-strip supplier is built from the
prescribed data on that development. -/
theorem strip2G_standingIncomingBounds {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1/2 ∧ ∃ e > 0, e ≤ 1/16 ∧ ∃ C > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 > (0 : ℝ),
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
    let t := uEps eps
    let c := b0c n
    let v := epsilonSeam c Λ eps
    let a := phiCenterLog (cEps c eps)
    ∀ X : ℝ, v ≤ X →
    ∀ XL : ℝ → ℝ × ℝ × ℝ,
    ∀ {η : ℝ} {OD RD FD : ℝ × ℝ → ℝ},
    MixedData 3 Λ uIn t X η a XL OD RD FD →
    ∀ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
    IsMaximalBackwardDevelopment d →
    (∀ w ∈ Icc t v,
      d.radius (t,w) = r (t,b0Vchart n w) ∧
      d.scalar (t,w) = (1-eps)*φ (t,b0Vchart n w)) →
    let V := epsilonVSeam n c Λ eps
    let γ := Model2.renormLapse d.domain d.lapse d.radius
    kM uIn t v ⊆ d.domain ∧
    ∀ gEnd : ℝ → ℝ, gEnd V = γ (t,v) →
    ∀ u ∈ Icc uIn t,
      |partialU d.domain d.scalar (u,v)| ≤ C*|u|^(-1:ℝ) ∧
      |d.radius (u,v)-|u|/2| ≤ C*|u|^(c^2+2) ∧
      |partialU d.domain d.radius (u,v)+1/2| ≤ C*|u|^2 ∧
      |Real.log (γ (u,v)/stripGammaA Λ ((cEps c eps)^2) t gEnd (u,V))| ≤
        C*|u|^(2-c^2*(c^2+1)) := by
  obtain ⟨UI,hUI,hUIhalf,eI,heI,heI16,HI⟩ := strip2G_sourceRegionICoverage hn hΛ
  obtain ⟨_,_,US,hUS,eS,heS,_,_,_,_,_,_,_,_,C,hC,HS⟩ :=
    rr64b1_prescribedCorrectedPointwise hn hΛ
  obtain ⟨UT,hUT,eT,heT,_,HT⟩ := strip2G_sourceSeamBetween n hn hΛ
  let UB := bgSourceCutoff hn hΛ
  let U := min UI (min US (min UT UB))
  let e := min eI (min eS eT)
  refine ⟨U,lt_min hUI (lt_min hUS (lt_min hUT (bgSourceCutoff_pos hn hΛ))),
    (min_le_left _ _).trans hUIhalf,e,lt_min heI (lt_min heS heT),
    (min_le_left _ _).trans heI16,C,hC,?_⟩
  intro uIn hu V0 hV0 Ω r φ hB eps he t c v a X hX XL η OD RD FD hMix d hMax hTrace V γ
  have hu' {u : ℝ} (h : U ≤ u) : uIn ∈ Ico (-u) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have he' {E : ℝ} (h : e ≤ E) : eps ∈ Ioo (0:ℝ) (min E (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min h le_rfl)⟩
  have hSmallI := hu' (min_le_left UI _)
  have hSmallS := hu' ((min_le_right UI _).trans (min_le_left US _))
  have hSmallB := hu' ((min_le_right UI _).trans ((min_le_right US _).trans (min_le_right UT UB)))
  have hSmallT : |uIn| ≤ UT := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans ((min_le_right UI _).trans
      ((min_le_right US _).trans (min_le_left UT UB)))
  have hεI := he' (min_le_left eI _)
  have hεS := he' ((min_le_right eI _).trans (min_le_left eS eT))
  have hεT : eps ≤ eT := he.2.le.trans ((min_le_left _ _).trans
    ((min_le_right eI _).trans (min_le_right eS eT)))
  have hIn : uIn < t := ((bn01_between_iff hu.2
    (by linarith only [hSmallI.1,hUIhalf]) he.1).mpr (he.2.trans_le (min_le_right _ _))).1
  obtain ⟨hTop,hBelow,hNeg,_,_⟩ := HT uIn hu.2 hSmallT eps he.1 hεT hIn
  have hI := HI uIn hSmallI V0 hV0 Ω r φ hB eps hεI X hX XL hMix d hMax hTrace
  obtain ⟨hSol,hCentre⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV0 hB
  have hBackground := BnChainA.bnasm_regionI_background_agreement hn hΛ hSmallB
    (hSol 3 (by norm_num)) hCentre
  have hPrescribed (w : ℝ) (hw : w ∈ Icc t v) :
      d.radius (t,w) = bgSourceRadius hn hΛ uIn (t,w) ∧
      d.scalar (t,w) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (t,w)) := by
    have hwD : (t,w) ∈ b0D uIn := ⟨hIn.le,hw.1,hw.2.trans_lt (hBelow.trans hNeg)⟩
    obtain ⟨_,hr,hφ⟩ := hBackground (t,w) hwD
    have hb : b0c n ≠ 0 := (b0Par_c_pos n hn).ne'
    refine ⟨(hTrace w hw).1.trans hr,?_⟩
    have heq := (hTrace w hw).2.trans (congrArg (fun y => (1-eps)*y) hφ)
    simpa only [c,div_self hb,one_mul] using heq
  obtain ⟨hCover,_,_,hBounds,_⟩ := HS c (b0c_sq_eq n hn) uIn hSmallS eps hεS hIn hTop
    X η XL OD RD FD hMix d hMax hI hPrescribed (b0Par_c_pos n hn)
  exact ⟨hCover,hBounds⟩

end CriticalCollapse.RrChainD
