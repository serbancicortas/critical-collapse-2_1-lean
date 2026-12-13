module

public import CriticalCollapse.Proofs.RrChainA.AnomalyBoundarySharpness

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact GammaCe Rij276

/-- RR-F1-L1, K5d. Differentiate the signed cone identity once more
on the actual closed interval. The output uses frozen physical jet
operators in both developments and recovers the exact signed h₂. -/
theorem rrF1L1_secondBoundaryTrace {a b eps c Λ : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (hb : b < 0)
    (hB : D.domain ⊆ D0) (hE : D.domainEps ⊆ D0) :
    let L := logLapseError D.OmegaSq c
    let LE := logLapseError D.OmegaEpsSq ((1-eps)*c)
    ∀ v ∈ Icc a b,
      partialV D.domainEps (partialV D.domainEps LE) (a,v) =
        (1-eps)^2*partialV D.domain (partialV D.domain L) (a,v) +
          eps*(2-eps)*
            (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
              partialV D.domain D.radius (a,v) -
              (partialV D.domain (partialV D.domain D.radius) (a,v)/
                partialV D.domain D.radius (a,v))^2) := by
  intro L LE v hv
  let I := Icc a b
  have refLog (d : ℝ) : ContDiffOn ℝ 2 (fun p => Real.log (lapse d p)) D0 := by
    have hs := garfExact_solution d 2 le_rfl
    exact hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hL : ContDiffOn ℝ 2 L D.domain := by
    exact ((D.solution.2.2.1.of_le (by norm_num)).log
      (fun p hp => (D.solution.2.2.2.2.2.1 p hp).ne')).sub
        ((refLog c).mono hB)
  have hLE : ContDiffOn ℝ 2 LE D.domainEps := by
    exact ((D.solutionEps.2.2.1.of_le (by norm_num)).log
      (fun p hp => (D.solutionEps.2.2.2.2.2.1 p hp).ne')).sub
        ((refLog ((1-eps)*c)).mono hE)
  have hRef (d : ℝ) (w : ℝ) (hw : w ∈ I) :
      Real.log (garfinkleGamma d (a,w)/2) = Real.log (lapse d (a,w)) := by
    rw [LocexRi184.garfinkleGamma_eq d
      (show (a,w) ∈ garfinkleDomain from ⟨hw.1,hw.2.trans_lt hb⟩)]
    simp [GarfExact.gamma]
  have hTrace (w : ℝ) (hw : w ∈ I) :
      partialV D.domainEps LE (a,w) = (1-eps)^2*partialV D.domain L (a,w) +
        eps*(2-eps)*(partialV D.domain (partialV D.domain D.radius) (a,w)/
          partialV D.domain D.radius (a,w)) := by
    have hID := rrF1L1_firstBoundaryJet D hb c hw
    have hU := trace_hasDerivWithinAt D.cone
      (hL.differentiableOn (by norm_num) _ (D.cone w hw))
    have hUE := trace_hasDerivWithinAt D.coneEps
      (hLE.differentiableOn (by norm_num) _ (D.coneEps w hw))
    have eU : EqOn (fun z => Real.log (D.OmegaSq (a,z))-Real.log (garfinkleGamma c (a,z)/2))
        (fun z => L (a,z)) I := fun z hz => by dsimp [L,logLapseError]; rw [hRef c z hz]
    have eUE : EqOn (fun z => Real.log (D.OmegaEpsSq (a,z))-
          Real.log (garfinkleGamma ((1-eps)*c) (a,z)/2)) (fun z => LE (a,z)) I :=
      fun z hz => by dsimp [LE,logLapseError]; rw [hRef ((1-eps)*c) z hz]
    rw [(hU.congr_of_mem eU hw).derivWithin (uniqueDiffOn_Icc D.hab _ hw),
      (hUE.congr_of_mem eUE hw).derivWithin (uniqueDiffOn_Icc D.hab _ hw)] at hID
    exact hID
  have hBgJet := (contDiffOn_partialV (n := 1) hL D.solution.2.1).differentiableOn one_ne_zero
  have hEpsJet := (contDiffOn_partialV (n := 1) hLE D.solutionEps.2.1).differentiableOn one_ne_zero
  have hLeft := trace_hasDerivWithinAt D.coneEps (hEpsJet _ (D.coneEps v hv))
  have hRight := ((trace_hasDerivWithinAt D.cone (hBgJet _ (D.cone v hv))).const_mul
    ((1-eps)^2)).add (rrF1H_secondDerivative D hv)
  exact (uniqueDiffOn_Icc D.hab _ hv).eq_deriv _ hLeft
    (hRight.congr_of_mem hTrace hv)

/-- K6d and RR-F1-L1, exact third cone jet. The third anomaly is
the within-cone derivative of h₂, so its signed contribution is carried
without a new quantitative assumption on third jets. -/
theorem rrF1L1_thirdBoundaryTrace {a b eps c Λ : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (hb : b < 0)
    (hB : D.domain ⊆ D0) (hE : D.domainEps ⊆ D0) :
    let L := logLapseError D.OmegaSq c
    let LE := logLapseError D.OmegaEpsSq ((1-eps)*c)
    let I := Icc a b
    let h2 := fun v => eps*(2-eps)*
      (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
        partialV D.domain D.radius (a,v)-
        (partialV D.domain (partialV D.domain D.radius) (a,v)/
          partialV D.domain D.radius (a,v))^2)
    ∀ v ∈ I,
      partialV D.domainEps (partialV D.domainEps (partialV D.domainEps LE)) (a,v) =
        (1-eps)^2*partialV D.domain (partialV D.domain (partialV D.domain L)) (a,v) +
          derivWithin h2 I v := by
  intro L LE I h2 v hv
  have refLog (d : ℝ) : ContDiffOn ℝ 3 (fun p => Real.log (lapse d p)) D0 := by
    have hs := garfExact_solution d 3 (by norm_num)
    exact hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hL : ContDiffOn ℝ 3 L D.domain :=
    (D.solution.2.2.1.log (fun p hp => (D.solution.2.2.2.2.2.1 p hp).ne')).sub
      ((refLog c).mono hB)
  have hLE : ContDiffOn ℝ 3 LE D.domainEps :=
    (D.solutionEps.2.2.1.log (fun p hp => (D.solutionEps.2.2.2.2.2.1 p hp).ne')).sub
      ((refLog ((1-eps)*c)).mono hE)
  let R := partialV D.domain D.radius
  let R₂ := partialV D.domain R
  let R₃ := partialV D.domain R₂
  have hR : ContDiffOn ℝ 3 R D.domain := contDiffOn_partialV (n := 3) D.solution.2.2.2.1 D.solution.2.1
  have hR₂ : ContDiffOn ℝ 2 R₂ D.domain := contDiffOn_partialV (n := 2) hR D.solution.2.1
  have hR₃ : ContDiffOn ℝ 1 R₃ D.domain := contDiffOn_partialV (n := 1) hR₂ D.solution.2.1
  have hPath : ContDiffOn ℝ 1 (fun w : ℝ => (a,w)) I := by fun_prop
  have hNonzero (w : ℝ) (hw : w ∈ I) : R (a,w) ≠ 0 := (D.dRadius_pos w hw).ne'
  have hDen : ContDiffOn ℝ 1 (fun w => R (a,w)) I := (hR.of_le (by norm_num)).comp hPath D.cone
  have hNum₂ : ContDiffOn ℝ 1 (fun w => R₂ (a,w)) I := (hR₂.of_le (by norm_num)).comp hPath D.cone
  have hNum₃ : ContDiffOn ℝ 1 (fun w => R₃ (a,w)) I := hR₃.comp hPath D.cone
  have hH : ContDiffOn ℝ 1 h2 I :=
    contDiffOn_const.mul ((hNum₃.div hDen hNonzero).sub ((hNum₂.div hDen hNonzero).pow 2))
  have hBgJet := (contDiffOn_partialV (n := 1)
    (contDiffOn_partialV (n := 2) hL D.solution.2.1) D.solution.2.1).differentiableOn one_ne_zero
  have hEpsJet := (contDiffOn_partialV (n := 1)
    (contDiffOn_partialV (n := 2) hLE D.solutionEps.2.1) D.solutionEps.2.1).differentiableOn one_ne_zero
  have hLeft := trace_hasDerivWithinAt D.coneEps (hEpsJet _ (D.coneEps v hv))
  have hRight := ((trace_hasDerivWithinAt D.cone (hBgJet _ (D.cone v hv))).const_mul
    ((1-eps)^2)).add ((hH.differentiableOn one_ne_zero v hv).hasDerivWithinAt)
  exact (uniqueDiffOn_Icc D.hab _ hv).eq_deriv _ hLeft
    (hRight.congr_of_mem (rrF1L1_secondBoundaryTrace D hb hB hE) hv)

end CriticalCollapse.RrChainA
