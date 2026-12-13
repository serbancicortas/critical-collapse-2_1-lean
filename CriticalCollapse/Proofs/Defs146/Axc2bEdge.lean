module

public import CriticalCollapse.Proofs.Defs146.Axc2bClassicalSolve

@[expose] public section

namespace CriticalCollapse.Defs146

open Set Filter Topology Bnc04b Bnc04c Bnc04d

/-- Graph node GT-CT-AXC2b (L.794–806), endpoint lemma: a continuous
weight times a bounded profile is continuous if the profile is continuous
where the weight is nonzero. This allows an unassigned corner trace. -/
theorem gtCtAxc2b_weighted_profile_continuous {X : Type*} [TopologicalSpace X]
    {w f : X → ℝ} (hw : Continuous w) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B)
    (hf : ContinuousOn f {x | w x ≠ 0}) : Continuous (fun x => w x*f x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hz : w x=0
  · change Tendsto (fun y => w y*f y) (𝓝 x) (𝓝 (w x*f x))
    rw [hz,zero_mul]
    have ht : Tendsto w (𝓝 x) (𝓝 0) := by simpa only [hz] using (hw.continuousAt (x := x)).tendsto
    have hb' : IsBoundedUnder (· ≤ ·) (𝓝 x) (Norm.norm ∘ f) :=
      ⟨B,by change ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ B; exact Eventually.of_forall hb⟩
    exact ht.op_zero_isBoundedUnder_le hb' (fun a b : ℝ => a*b)
      (fun a b => norm_mul_le a b)
  · have hopen : IsOpen {x | w x ≠ 0} := isOpen_ne_fun hw continuous_const
    exact hw.continuousAt.mul (hf.continuousAt (hopen.mem_nhds hz))

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–806): a
bounded edge profile continuous away from the corner gives a continuous
weighted edge forcing on the entire punctured quadrant. No limit of the
unweighted mixed derivative at the corner is assumed. -/
theorem gtCtAxc2b_edgeRow_continuous_off_corner
    {uEdge η m M q : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) (vertical : Bool)
    (hq : 0 < q) (f : QuadrantFields uEdge η)
    (hf : ContinuousOn (fun p => f p)
      {p : bncPuncturedQuadrant uEdge η | r (characteristicPoint uEdge vertical p 0) ≠ 0}) :
    Continuous (fun p => edgeRow hη g vertical hq f p) := by
  have hw := gtCtAxc2b_edgeRow_continuous hη g vertical hq
    (f := boundedConst (α := bncPuncturedQuadrant uEdge η) 1) continuous_const
  change Continuous (fun p : bncPuncturedQuadrant uEdge η => edgeWeight uEdge r vertical q p*1) at hw
  simp only [mul_one] at hw
  have hsub : {p : bncPuncturedQuadrant uEdge η | edgeWeight uEdge r vertical q p ≠ 0} ⊆
      {p : bncPuncturedQuadrant uEdge η | r (characteristicPoint uEdge vertical p 0) ≠ 0} := by
    intro p hp hr
    apply hp
    simp [edgeWeight,hr,Real.zero_rpow (by linarith : q/2 ≠ 0)]
  exact gtCtAxc2b_weighted_profile_continuous hw
    (fun p => lp.norm_apply_le_norm ENNReal.top_ne_zero f p) (hf.mono hsub)

end CriticalCollapse.Defs146
