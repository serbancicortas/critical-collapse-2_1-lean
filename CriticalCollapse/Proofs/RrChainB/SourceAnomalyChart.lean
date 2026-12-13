module

public import CriticalCollapse.Proofs.RrChainB.ChartSeam
public import CriticalCollapse.Proofs.Prio7.SourceBoundaryContract

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull GammaCe NCData Elem Ri211 Rrx294

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM sections 0 and 3.4):
the actual background anomaly is C3 on its closed prescribed cone.
The regularity is derived from the source radius rather than assumed
as an extra anomaly hypothesis. -/
theorem rrF1ChDef_actualAnomalyC3 {a b eps L : ℝ}
    (S : NonCollapsingSolutionData a b eps L) :
    ContDiffOn ℝ 3 (fun v => eps*(2-eps)*
      Real.log (2*partialV S.domain S.radius (a,v))) (Icc a b) := by
  have hr : ContDiffOn ℝ 3 (partialV S.domain S.radius) S.domain :=
    contDiffOn_partialV S.solution.2.2.2.1 S.solution.2.1
  have hpath : ContDiffOn ℝ 3 (fun v : ℝ => (a,v)) (Icc a b) := by fun_prop
  have htrace := hr.comp hpath S.cone
  exact contDiffOn_const.mul ((contDiffOn_const.mul htrace).log
    (fun v hv => (mul_pos (by norm_num) (S.dRadius_pos v hv)).ne'))

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM sections 0 and 3.4):
the constant extension of the actual prescribed anomaly gives a C2
integral chart and inverse through the original seam. Its seam Jacobian
is exactly one. The original source range is retained and every anomaly
regularity/zero-jet premise is proved from the source carrier and the
complete read-only RR-F1-H theorem. This is the source-v construction;
outgoing V composition and quantitative strip bounds remain separate. -/
theorem rrF1ChDef_actualSeamChart {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ U > 0, U ≤ 1 ∧
    ∀ uRR epsRR : ℝ, uRR ≤ U → epsRR ≤ 1/16 →
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-uRR) (0 : ℝ),
    ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
    ∀ S : NonCollapsingSolutionData (uEps eps) (epsilonSeam c L eps) eps L,
    S.domain = regionK (c^2) (curveCoeffEps c L 0) uIn →
    HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
    let a := uEps eps
    let b := epsilonSeam c L eps
    let H := fun v => eps*(2-eps)*Real.log (2*partialV S.domain S.radius (a,v))
    let E := fun v => if a < v then H v else H a
    ContDiffOn ℝ 3 H (Icc a b) ∧ H a = 0 ∧ derivWithin H (Icc a b) a = 0 ∧
    ∀ A : ℝ, A < a →
      ContDiffOn ℝ 1 E (Icc A b) ∧
      IsIncrDiffeoOn 2 (renormalizedV E b)
        (Function.invFunOn (renormalizedV E b) (Icc A b))
        (Icc A b) (Icc (renormalizedV E b A) b) ∧
      HasDerivAt (renormalizedV E b) 1 a := by
  obtain ⟨C,hC,b0,hb0,U,hU,hU1,HH⟩ := Prio7.rrF1H_sourceContract hn hL
  refine ⟨U,hU,hU1,?_⟩
  intro uRR epsRR huRR heRR c hc uIn hu eps he S hdom hd a b H E
  obtain ⟨Hall,hH0,hh10,_⟩ := HH uRR epsRR huRR heRR c hc uIn hu eps he S hdom hd
  change H a = 0 at hH0
  have hC3 : ContDiffOn ℝ 3 H (Icc a b) := rrF1ChDef_actualAnomalyC3 S
  have hda := (Hall a ⟨le_rfl,S.hab.le⟩).2.1
  rw [hh10] at hda
  have hz : derivWithin H (Icc a b) a = 0 :=
    hda.derivWithin (uniqueDiffOn_Icc S.hab a ⟨le_rfl,S.hab.le⟩)
  refine ⟨hC3,hH0,hz,?_⟩
  intro A hA
  have HS := rrF1ChDef_seamChart hA S.hab (hC3.of_le (by norm_num)) hz
  simpa only [E,hH0,Real.exp_zero] using HS

end CriticalCollapse.RrChainB
