module

public import CriticalCollapse.Proofs.MiscBGB.CommonBackgroundChart
public import CriticalCollapse.Proofs.B0ChainA.In41Bridge
public import CriticalCollapse.Proofs.B0ChainA.NegativeExtension
public import CriticalCollapse.Proofs.B0ChainA.InteriorSelected

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem

/-- S2-K20 background regularity through V=0 (BDFAM-CLOSE sections
2.3 and 2.6): the REG41 extension of the same selected physical fields
pastes into the full negative chart. This derives the classical
C3/C4/C3 solution on the closed half of the common chart and keeps all
negative-chart field identifications, including the centre and seam.
The landed REG41 solution is applied to the actual six extensions and
radius lower row supplied by the source construction. -/
theorem bgCommon_closed_chart_solution {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hLambda ∧
    ∀ uIn ∈ Ico (-U) 0,
      let D := B0.toUV n '' B0.b0D uIn
      let Dclosed := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧
        B0.b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
      ∃ O r phi : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Lambda Dclosed O r phi ∧
        EqOn O (bgCommonLapse hn hLambda uIn) D ∧
        EqOn r (bgCommonRadius hn hLambda uIn) D ∧
        EqOn phi (bgCommonScalar hn hLambda uIn) D := by
  obtain ⟨UP,hUP,hUP1,HP⟩ := B0ChainA.b0_source_cutoff n Lambda hLambda
  let U := min UP (bgSourceCutoff hn hLambda)
  have hU : 0 < U := lt_min hUP (bgSourceCutoff_pos hn hLambda)
  have hUU : U ≤ bgSourceCutoff hn hLambda := min_le_right _ _
  refine ⟨U,hU,(min_le_left _ _).trans hUP1,hUU,?_⟩
  intro uIn huIn D Dclosed
  have hu : uIn ∈ Ico (-bgSourceCutoff hn hLambda) 0 :=
    ⟨by linarith only [huIn.1,hUU],huIn.2⟩
  have huCut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have hP := HP uIn (huCut.trans (min_le_left _ _))
  have hSrc := (bgSource_spec hn hLambda uIn hu).2.1
  have hInputs := B0ChainA.in41_regularityInputs_fromSourceBounds hn hLambda
    (bgSourceCoefficient_pos hn hLambda) hSrc.2.1 hSrc.2.2.2.2.1
    (fun p hp => (hSrc.2.2.2.2.2.1 p hp).1)
  obtain ⟨Oe,re,pe,hOe,hre,hpe,hSol,_⟩ :=
    B0ChainA.b0Reg41_full_solution hn hLambda hu.2 hInputs
  have hEq := bgCommon_regionII_eq hn hLambda uIn hu
  have hNeg := bgSource_common_chart_solution hn hLambda uIn hu 3 (by norm_num)
  obtain ⟨O,r,phi,hFields,_,hClosed⟩ := B0ChainA.negative_extension_paste hn hLambda hu.2 hP
    hNeg hSol ⟨hOe.trans hEq.1.symm,hre.trans hEq.2.1.symm,hpe.trans hEq.2.2.symm⟩
  exact ⟨O,r,phi,hClosed,hFields⟩

end CriticalCollapse.MiscBGB
