module

public import CriticalCollapse.Proofs.EpsChainA.ChartGlue

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set

/-- Graph node P:non-collapsing-data-on-uepsilon-definition
(source L2303–2328, L2330; graph reading VP-15), global data assembly.
Once the two prescribed charts have been expressed in the common V
coordinate, their exact overlap gives C4 radius, C3 scalar and positive
C3 squared lapse on the entire cone. The area-radius scalar datum is
constructed and proved C3 and unique. Existence of a maximal development
is not asserted. The chart/source instantiation is a separate obligation. -/
theorem nonCollapsingDataOnUEpsilonDefinition_glueAreaData
    {L VC V0 eps : ℝ} (hLVC : L < VC) (hVC : VC < 0) (hV0 : 0 < V0)
    {rMinus phiMinus OMinus rPlus phiPlus OPlus : ℝ → ℝ}
    (hrMinus : ContDiffOn ℝ 4 rMinus (Ico L 0))
    (hphiMinus : ContDiffOn ℝ 3 phiMinus (Ico L 0))
    (hOMinus : ContDiffOn ℝ 3 OMinus (Ico L 0))
    (hrPlus : ContDiffOn ℝ 4 rPlus (Icc VC V0))
    (hphiPlus : ContDiffOn ℝ 3 phiPlus (Icc VC V0))
    (hOPlus : ContDiffOn ℝ 3 OPlus (Icc VC V0))
    (hrMatch : EqOn rPlus rMinus (Ico VC 0))
    (hphiMatch : EqOn phiPlus phiMinus (Ico VC 0))
    (hOMatch : EqOn OPlus OMinus (Ico VC 0))
    (hrPosMinus : ∀ V ∈ Ico L 0, 0 < derivWithin rMinus (Ico L 0) V)
    (hrPosPlus : ∀ V ∈ Icc VC V0, 0 < derivWithin rPlus (Icc VC V0) V)
    (hOPosMinus : ∀ V ∈ Ico L 0, 0 < OMinus V)
    (hOPosPlus : ∀ V ∈ Icc VC V0, 0 < OPlus V)
    (hrCenter : rMinus L = 0) :
    ∃ R PhiEps OmegaEpsSq psi : ℝ → ℝ,
      ContDiffOn ℝ 4 R (Icc L V0) ∧
      ContDiffOn ℝ 3 PhiEps (Icc L V0) ∧
      ContDiffOn ℝ 3 OmegaEpsSq (Icc L V0) ∧
      (∀ V ∈ Icc L V0, 0 < derivWithin R (Icc L V0) V) ∧
      (∀ V ∈ Icc L V0, 0 < OmegaEpsSq V) ∧ R L = 0 ∧
      (∀ V ∈ Ico L 0,
        R V = rMinus V ∧ PhiEps V = (1-eps)*phiMinus V ∧ OmegaEpsSq V = OMinus V) ∧
      (∀ V ∈ Icc VC V0,
        R V = rPlus V ∧ PhiEps V = (1-eps)*phiPlus V ∧ OmegaEpsSq V = OPlus V) ∧
      0 < R V0 ∧ ContDiffOn ℝ 3 psi (Icc 0 (R V0)) ∧
      (∀ V ∈ Icc L V0, psi (R V) = PhiEps V) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc L V0, other (R V) = PhiEps V) →
        EqOn other psi (Icc 0 (R V0))) := by
  let R := fun V => if V < 0 then rMinus V else rPlus V
  let P := fun V => if V < 0 then phiMinus V else phiPlus V
  let O := fun V => if V < 0 then OMinus V else OPlus V
  obtain ⟨hR,hRm,hRp⟩ := coneCharts_contDiffOn_glue hVC hrMinus hrPlus hrMatch
  obtain ⟨hP,hPm,hPp⟩ := coneCharts_contDiffOn_glue hVC hphiMinus hphiPlus hphiMatch
  obtain ⟨hO,hOm,hOp⟩ := coneCharts_contDiffOn_glue hVC hOMinus hOPlus hOMatch
  have hrPos := coneCharts_derivWithin_pos hLVC hVC hV0
    (hrMinus.of_le (by norm_num)) (hrPlus.of_le (by norm_num)) hrMatch hrPosMinus hrPosPlus
  have hL0 := hLVC.trans hVC
  have hR0 : R L = 0 := (hRm ⟨le_rfl,hL0⟩).trans hrCenter
  have hOpos : ∀ V ∈ Icc L V0, 0 < O V := by
    intro V hV
    by_cases hn : V < 0
    · simpa only [O,ite_eq_left hn] using hOPosMinus V ⟨hV.1,hn⟩
    · simpa only [O,ite_eq_right hn] using hOPosPlus V ⟨hVC.le.trans (le_of_not_gt hn),hV.2⟩
  obtain ⟨hOuter,hPsi,hTrace,hUnique⟩ := Eps290.coneAreaScalar_finiteCone
    (hL0.trans hV0) (hR.of_le (by norm_num)) hP hrPos hR0 eps
  refine ⟨R,fun V => (1-eps)*P V,O,
    Eps290.coneAreaScalar eps (Icc L V0) R P,
    hR,contDiffOn_const.mul hP,hO,hrPos,hOpos,hR0,?_,?_,hOuter,hPsi,hTrace,hUnique⟩
  · intro V hV
    exact ⟨hRm hV,congrArg (fun x => (1-eps)*x) (hPm hV),hOm hV⟩
  · intro V hV
    exact ⟨hRp hV,congrArg (fun x => (1-eps)*x) (hPp hV),hOp hV⟩

end CriticalCollapse.EpsChainA
