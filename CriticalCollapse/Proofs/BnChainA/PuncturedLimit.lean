module

public import Mathlib
public import CriticalCollapse.Proofs.Bnc181.RpLoc

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology Bnc181

/-- Graph node BNC09-Rp-LOC#limit-c3, removal of the missing vertex
: continuity of every approximant extends uniform
Cauchy control from a dense punctured set to the entire closed domain.
No modulus uniform in the approximant index is required. -/
theorem bnc09RpLoc_uniformCauchy_on_closure
    {E F : Type*} [TopologicalSpace E] [PseudoMetricSpace F]
    {S T : Set E} (hclosure : closure T = S) {f : ℕ → E → F}
    (hf : ∀ n, ContinuousOn (f n) S) (hC : UniformCauchySeqOn f atTop T) :
    UniformCauchySeqOn f atTop S := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro δ hδ
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hC (δ/2) (by positivity)
  refine ⟨N,?_⟩
  intro n hn m hm x hx
  have hle : dist (f n x) (f m x) ≤ δ/2 := by
    apply le_on_closure (fun y hy => (hN n hn m hm y hy).le)
      ((show ContinuousOn (fun x => dist (f n x) (f m x)) S from
        fun x hx => (hf n x hx).dist (hf m x hx)).mono (by rw [hclosure])) continuousOn_const
    rwa [hclosure]
  exact hle.trans_lt (by linarith)

/-- Graph node BNC09-Rp-LOC#limit-c3, continuous extension of the
third-derivative limit: completeness gives a
uniform limit on the entire closed domain, and that limit is continuous
at the vertex as well as away from it. -/
theorem bnc09RpLoc_continuous_limit_on_closure
    {E F : Type*} [TopologicalSpace E] [MetricSpace F] [CompleteSpace F] [Nonempty F]
    {S T : Set E} (hclosure : closure T = S) {f : ℕ → E → F}
    (hf : ∀ n, ContinuousOn (f n) S) (hC : UniformCauchySeqOn f atTop T) :
    ∃ g : E → F, TendstoUniformlyOn f g atTop S ∧ ContinuousOn g S := by
  classical
  have hc := bnc09RpLoc_uniformCauchy_on_closure hclosure hf hC
  have hex : ∀ x : E, ∃ y : F, x ∈ S → Tendsto (fun n => f n x) atTop (𝓝 y) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq hx)
      exact ⟨y,fun _ => hy⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty F),fun h => (hx h).elim⟩
  choose g hg using hex
  have hu := hc.tendstoUniformlyOn_of_tendsto hg
  exact ⟨g,hu,hu.continuousOn (Eventually.of_forall hf).frequently⟩

/-- Graph node BNC09-Rp-LOC#limit-c3, source geometry
: deleting the corner from the nondegenerate closed
quadrant leaves a dense subset of that same quadrant. -/
theorem bnc09RpLoc_punctured_quadrant_dense {c η : ℝ} (hη : 0 < η) :
    closure (bnc09Quadrant c η \ {(c,c)}) = bnc09Quadrant c η := by
  let Q := bnc09Quadrant c η
  have hclosed : IsClosed Q := isClosed_Icc.prod isClosed_Icc
  have hconv : Convex ℝ Q := (convex_Icc _ _).prod (convex_Icc _ _)
  have hint : (interior Q).Nonempty := by
    refine ⟨(c-η/2,c+η/2),?_⟩
    change (c-η/2,c+η/2) ∈ interior (Icc (c-η) c ×ˢ Icc c (c+η))
    rw [interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hsub : interior Q ⊆ Q \ {(c,c)} := by
    intro p hp
    refine ⟨interior_subset hp,?_⟩
    intro he
    have heq : p=(c,c) := mem_singleton_iff.mp he
    change p ∈ interior (Icc (c-η) c ×ˢ Icc c (c+η)) at hp
    rw [interior_prod_eq,interior_Icc,interior_Icc,heq] at hp
    exact (lt_irrefl c) hp.1.2
  apply subset_antisymm (closure_minimal sdiff_subset hclosed)
  have he : closure (interior Q) = Q :=
    (hconv.closure_interior_eq_closure_of_nonempty_interior hint).trans hclosed.closure_eq
  exact he.symm.subset.trans (closure_mono hsub)

/-- Graph node BNC09-Rp-LOC#limit-c3, closed-quadrant limit
: a uniformly Cauchy third-derivative sequence off
the corner has a continuous uniform limit including the corner. -/
theorem bnc09RpLoc_continuous_limit_including_corner
    {F : Type*} [MetricSpace F] [CompleteSpace F] [Nonempty F]
    {c η : ℝ} (hη : 0 < η) {f : ℕ → (ℝ × ℝ) → F}
    (hf : ∀ n, ContinuousOn (f n) (bnc09Quadrant c η))
    (hC : UniformCauchySeqOn f atTop (bnc09Quadrant c η \ {(c,c)})) :
    ∃ g : (ℝ × ℝ) → F, TendstoUniformlyOn f g atTop (bnc09Quadrant c η) ∧
      ContinuousOn g (bnc09Quadrant c η) :=
  bnc09RpLoc_continuous_limit_on_closure (bnc09RpLoc_punctured_quadrant_dense hη) hf hC

end CriticalCollapse.BnChainA
