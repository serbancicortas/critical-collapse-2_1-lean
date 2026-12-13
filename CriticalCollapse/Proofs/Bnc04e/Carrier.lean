module

public import CriticalCollapse.Proofs.Bnc04d.Main
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Sequences

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Filter Topology MeasureTheory Bnc04b Bnc04c

/-- The measurable linear subspace of pointwise bounded functions, with the
inherited supremum norm;, as corrected by. -/
def borelSubspace (α : Type*) [MeasurableSpace α] : Submodule ℝ (BoundedFields α) where
  carrier := {f | Measurable (fun x => f x)}
  zero_mem' := measurable_const
  add_mem' hf hg := hf.add hg
  smul_mem' _ _ hf := measurable_const.mul hf

/-- Bounded Borel pointwise functions (no almost-everywhere quotient),
 . -/
abbrev BorelFields (α : Type*) [MeasurableSpace α] := borelSubspace α

instance {α : Type*} [MeasurableSpace α] : CoeFun (BorelFields α) (fun _ => α → ℝ) :=
  ⟨fun f => f.val⟩

/-- Graph node BNC09-04, : equality in the
pointwise Borel carrier is equality at every point. -/
theorem bnc0904_borel_ext {α : Type*} [MeasurableSpace α]
    {f g : BorelFields α} (h : ∀ x, f x = g x) : f = g := by
  apply Subtype.ext
  apply lp.ext
  exact funext h

/-- Graph node BNC09-04, : Borel bounded
functions form a closed subspace for the pointwise supremum norm. -/
theorem bnc0904_borelSubspace_closed (α : Type*) [MeasurableSpace α] :
    IsClosed (borelSubspace α : Set (BoundedFields α)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hfg
  apply measurable_of_tendsto_metrizable hf
  exact (lp.uniformContinuous_coe.continuous.tendsto g).comp hfg

noncomputable instance (α : Type*) [MeasurableSpace α] : CompleteSpace (BorelFields α) :=
  (bnc0904_borelSubspace_closed α).completeSpace_coe

/-- The quantitative quadrant carrier B of, on the punctured closed
quadrant D of, with its Borel sigma algebra. -/
abbrev QuadrantBorel (uEdge η : ℝ) := BorelFields (bncPuncturedQuadrant uEdge η)

/-- Graph node BNC09-04, : evaluation of a
bounded Borel field is bounded by its pointwise supremum norm. -/
theorem bnc0904_borel_eval_bound {α : Type*} [MeasurableSpace α]
    (f : BorelFields α) (x : α) : ‖f.val x‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f.val x

/-- Graph node BNC09-04, : the punctured
quadrant is a Borel subset of the plane. -/
theorem bnc0904_punctured_measurable (uEdge η : ℝ) :
    MeasurableSet (bncPuncturedQuadrant uEdge η) :=
  (measurableSet_Icc.prod measurableSet_Icc).diff (measurableSet_singleton _)

/-- Zero extension of a bounded Borel quadrant field to the plane,
 . This fixes the missing endpoint canonically. -/
noncomputable def zeroExtend {uEdge η : ℝ} (f : QuadrantBorel uEdge η) : ℝ × ℝ → ℝ :=
  Function.extend Subtype.val (fun p => f.val p) (fun _ => 0)

/-- Graph node BNC09-04, : the canonical
zero extension is Borel measurable on the plane. -/
theorem bnc0904_zeroExtend_measurable {uEdge η : ℝ} (f : QuadrantBorel uEdge η) :
    Measurable (zeroExtend f) :=
  (MeasurableEmbedding.subtype_coe (bnc0904_punctured_measurable uEdge η)).measurable_extend
    f.property measurable_const

/-- Graph node BNC09-04, : zero extension
agrees pointwise with the supplied field everywhere on D. -/
@[simp] theorem bnc0904_zeroExtend_coe {uEdge η : ℝ} (f : QuadrantBorel uEdge η)
    (p : bncPuncturedQuadrant uEdge η) : zeroExtend f p = f.val p := by
  exact Function.Injective.extend_apply Subtype.val_injective _ _ p

end CriticalCollapse.Bnc04e
