module

public import CriticalCollapse.Proofs.Bnc04e.Carrier

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Bnc04b Bnc04c Bnc04d

/-- Borel pullback between bounded pointwise supremum spaces,
 . -/
noncomputable def borelPullback {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : β → α) (hs : Measurable s) : BorelFields α →L[ℝ] BorelFields β :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨boundedPullback s f.val,f.property.comp hs⟩
      map_add' := by intro f g; apply Subtype.ext; exact map_add _ _ _
      map_smul' := by intro c f; apply Subtype.ext; exact map_smul _ _ _ }
    1 (fun f => by
      change ‖boundedPullback s f.val‖ ≤ 1*‖f‖
      exact ((boundedPullback s).le_opNorm f.val).trans
        (mul_le_mul_of_nonneg_right (bnc0904_boundedPullback_norm s) (norm_nonneg f)))

/-- The coordinate on a prescribed edge of Q, parametrized by [0,eta]
as in x=u_*-u and y=v-u_* in. -/
def edgeParameter {uEdge η : ℝ} (vertical : Bool)
    (p : bncPuncturedQuadrant uEdge η) : Icc (0:ℝ) η := by
  refine ⟨if vertical then uEdge-p.val.1 else p.val.2-uEdge,?_⟩
  cases vertical <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · constructor <;> linarith [p.property.1.2.1,p.property.1.2.2]
  · constructor <;> linarith [p.property.1.1.1,p.property.1.1.2]

/-- Graph node BNC09-04, : pulling
edge data back to the quadrant preserves Borel measurability. -/
theorem bnc0904_edgeParameter_measurable (uEdge η : ℝ) (vertical : Bool) :
    Measurable (@edgeParameter uEdge η vertical) := by
  cases vertical <;> apply Measurable.subtype_mk <;> fun_prop

/-- Prescribed bounded Borel data on the actual one-dimensional edge
lift to B by the constant characteristic profile,. -/
noncomputable def borelEdgeProfile {uEdge η : ℝ} (vertical : Bool) :
    BorelFields (Icc (0:ℝ) η) →L[ℝ] QuadrantBorel uEdge η :=
  borelPullback (edgeParameter vertical) (bnc0904_edgeParameter_measurable uEdge η vertical)

end CriticalCollapse.Bnc04e
