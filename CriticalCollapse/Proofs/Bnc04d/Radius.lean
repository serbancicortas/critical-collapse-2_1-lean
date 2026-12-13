module

public import CriticalCollapse.Proofs.Bnc04d.ClosedJets

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Filter Topology Bnc04b Bnc04c Ode4

/-- The quantitative geometry in,,
with general positive common lower and upper slopes m,M. The node uses
m=(1-theta)/2, M=(1+theta)/2. All derivatives are within Q. -/
structure CornerGeometry (uEdge η : ℝ) (r : ℝ × ℝ → ℝ) (m M : ℝ) : Prop where
  regular : ContDiffOn ℝ 3 r (bncQuadrant uEdge η)
  corner : r (uEdge,uEdge) = 0
  lower_pos : 0 < m
  slopes : ∀ p ∈ bncQuadrant uEdge η,
    m ≤ -partialU (bncQuadrant uEdge η) r p ∧
    -partialU (bncQuadrant uEdge η) r p ≤ M ∧
    m ≤ partialV (bncQuadrant uEdge η) r p ∧
    partialV (bncQuadrant uEdge η) r p ≤ M

/-- Graph node BNC09-04, : the two-sided
radius comparison follows from slope bounds, even at degenerate endpoints. -/
theorem bnc0904_interval_slopes {l h m M : ℝ} {f df : ℝ → ℝ}
    (hlh : l ≤ h) (hc : ContinuousOn f (Icc l h))
    (hd : ∀ t ∈ Ioo l h, HasDerivAt f (df t) t)
    (hb : ∀ t ∈ Ioo l h, m ≤ df t ∧ df t ≤ M) :
    m*(h-l) ≤ f h-f l ∧ f h-f l ≤ M*(h-l) := by
  rcases hlh.eq_or_lt with he | hp
  · subst h
    simp
  · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f df hp hc hd
    have hm := (hb t ht).1
    have hM := (hb t ht).2
    rw [he] at hm hM
    exact ⟨(le_div_iff₀ (sub_pos.mpr hp)).mp hm,
      (div_le_iff₀ (sub_pos.mpr hp)).mp hM⟩

/-- Graph node BNC09-04, : vertical radius
slice derivatives on the full closed quadrant. -/
theorem bnc0904_radius_sliceV {uEdge η m M : ℝ} {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r m M) {u v : ℝ}
    (hu : u ∈ Icc (uEdge-η) uEdge) (hv : v ∈ Icc uEdge (uEdge+η)) :
    HasDerivWithinAt (fun t => r (u,t)) (partialV (bncQuadrant uEdge η) r (u,v))
      (Icc uEdge (uEdge+η)) v :=
  Calc.hasDerivWithinAt_slice_partialV hu (g.regular.differentiableOn (by norm_num) (u,v) ⟨hu,hv⟩)

/-- Graph node BNC09-04, : horizontal radius
slice derivatives on the full closed quadrant. -/
theorem bnc0904_radius_sliceU {uEdge η m M : ℝ} {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r m M) {u v : ℝ}
    (hu : u ∈ Icc (uEdge-η) uEdge) (hv : v ∈ Icc uEdge (uEdge+η)) :
    HasDerivWithinAt (fun t => r (t,v)) (partialU (bncQuadrant uEdge η) r (u,v))
      (Icc (uEdge-η) uEdge) u :=
  Calc.hasDerivWithinAt_slice_partialU hv (g.regular.differentiableOn (by norm_num) (u,v) ⟨hu,hv⟩)

/-- Graph node BNC09-04, : the radius is
between m(x+y) and M(x+y), derived from the actual within-domain slopes. -/
theorem bnc0904_radius_comparison {uEdge η m M : ℝ} {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r m M) {p : ℝ × ℝ}
    (hp : p ∈ bncQuadrant uEdge η) :
    m*(p.2-p.1) ≤ r p ∧ r p ≤ M*(p.2-p.1) := by
  have hη : 0 ≤ η := by linarith [hp.1.1,hp.1.2]
  have heI : uEdge ∈ Icc (uEdge-η) uEdge := ⟨by linarith,le_rfl⟩
  have heJ : uEdge ∈ Icc uEdge (uEdge+η) := ⟨le_rfl,by linarith⟩
  have hcU : ContinuousOn (fun u => r (u,uEdge)) (Icc p.1 uEdge) :=
    g.regular.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun u hu => ⟨⟨hp.1.1.trans hu.1,hu.2⟩,heJ⟩)
  have hcV : ContinuousOn (fun v => r (p.1,v)) (Icc uEdge p.2) :=
    g.regular.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv => ⟨hp.1,⟨hv.1,hv.2.trans hp.2.2⟩⟩)
  have hdU : ∀ u ∈ Ioo p.1 uEdge,
      HasDerivAt (fun u => r (u,uEdge)) (partialU (bncQuadrant uEdge η) r (u,uEdge)) u := by
    intro u hu
    exact (bnc0904_radius_sliceU g ⟨hp.1.1.trans hu.1.le,hu.2.le⟩ heJ).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hp.1.1 hu.1) hu.2)
  have hdV : ∀ v ∈ Ioo uEdge p.2,
      HasDerivAt (fun v => r (p.1,v)) (partialV (bncQuadrant uEdge η) r (p.1,v)) v := by
    intro v hv
    exact (bnc0904_radius_sliceV g hp.1 ⟨hv.1.le,hv.2.le.trans hp.2.2⟩).hasDerivAt
      (Icc_mem_nhds hv.1 (lt_of_lt_of_le hv.2 hp.2.2))
  obtain ⟨hUl,hUh⟩ := bnc0904_interval_slopes hp.1.2 hcU hdU (m := -M) (M := -m) (by
    intro u hu
    have hs := g.slopes (u,uEdge) ⟨⟨hp.1.1.trans hu.1.le,hu.2.le⟩,heJ⟩
    constructor <;> linarith [hs.1,hs.2.1])
  obtain ⟨hVl,hVh⟩ := bnc0904_interval_slopes hp.2.1 hcV hdV (by
    intro v hv
    exact ⟨(g.slopes (p.1,v) ⟨hp.1,⟨hv.1.le,hv.2.le.trans hp.2.2⟩⟩).2.2.1,
      (g.slopes (p.1,v) ⟨hp.1,⟨hv.1.le,hv.2.le.trans hp.2.2⟩⟩).2.2.2⟩)
  rw [g.corner] at hUl hUh
  constructor <;> nlinarith

/-- Graph node BNC09-04, : positivity on
the punctured quadrant follows from the quantitative geometry. -/
theorem bnc0904_radius_positive {uEdge η m M : ℝ} {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r m M) {p : ℝ × ℝ}
    (hp : p ∈ bncPuncturedQuadrant uEdge η) : 0 < r p := by
  have hgap : p.1 < p.2 := by
    by_contra h
    have hx : p.1 = uEdge := by linarith [hp.1.1.2,hp.1.2.1]
    have hy : p.2 = uEdge := by linarith [hp.1.1.2,hp.1.2.1]
    exact hp.2 (Prod.ext hx hy)
  exact (mul_pos g.lower_pos (sub_pos.mpr hgap)).trans_le (bnc0904_radius_comparison g hp.1).1

end CriticalCollapse.Bnc04d
