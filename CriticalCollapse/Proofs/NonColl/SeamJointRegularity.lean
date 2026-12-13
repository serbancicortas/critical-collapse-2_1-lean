module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Multilinear.Basis

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter
open scoped Topology

private theorem continuousOn_closure_of_traces
    {E F : Type*} [MetricSpace E] [MetricSpace F] {S : Set E} {f : E → F}
    (h : ∀ x ∈ closure S, ContinuousWithinAt f S x) : ContinuousOn f (closure S) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := (Metric.continuousWithinAt_iff.mp (h x hx)) (ε / 2) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro y hy hxy
  have hy' : y ∈ closure (Metric.ball x δ ∩ S) :=
    Metric.isOpen_ball.inter_closure ⟨hxy, hy⟩
  have hmaps : MapsTo f (Metric.ball x δ ∩ S) (Metric.closedBall (f x) (ε / 2)) :=
    fun z hz => (hball hz.2 hz.1).le
  have hdist := ((h y hy).mono inter_subset_right).mem_closure hy' hmaps
  rw [Metric.isClosed_closedBall.closure_eq, Metric.mem_closedBall] at hdist
  linarith

private theorem taylorOn_closure_of_continuousJets
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {S : Set E} {f : E → F} {J : E → FormalMultilinearSeries ℝ E F}
    (hopen : IsOpen S) (hconv : Convex ℝ S)
    (hside : HasFTaylorSeriesUpToOn k f J S)
    (hzero : ∀ x ∈ closure S, (J x 0).curry0 = f x)
    (hcont : ∀ i : ℕ, i ≤ k → ContinuousOn (J · i) (closure S)) :
    HasFTaylorSeriesUpToOn k f J (closure S) := by
  refine ⟨hzero, ?_, fun i hi => hcont i (by exact_mod_cast hi)⟩
  intro i hi x hx
  have hiNat : i < k := by exact_mod_cast hi
  have hd : ∀ y ∈ S, HasFDerivAt (J · i) (J y i.succ).curryLeft y :=
    fun y hy => (hside.fderivWithin i hi y hy).hasFDerivAt (hopen.mem_nhds hy)
  have hc := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin i.succ => E) F).continuous
  have ht := (hc.continuousAt.tendsto.comp (hcont i.succ hiNat x hx)).mono_left
    (nhdsWithin_mono x subset_closure)
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hconv hopen
    (fun y hy => (hcont i hiNat.le y hy).mono subset_closure)
  exact ht.congr' (eventually_nhdsWithin_of_forall (fun y hy => (hd y hy).fderiv.symm))

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, use of the representations).
When the open-side jets have common continuous extensions, the extended jets
are the actual within-domain derivatives on the union, including the cut.
The two domains may be convex neighbourhoods with an initial endpoint in
their closures. In the source application the order is three. -/
theorem seamC3S1_jointRegularityOfTraces
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {S T : Set E} {f : E → F} {J : E → FormalMultilinearSeries ℝ E F}
    (hS : IsOpen S) (hT : IsOpen T) (hconvS : Convex ℝ S) (hconvT : Convex ℝ T)
    (hleft : HasFTaylorSeriesUpToOn k f J S) (hright : HasFTaylorSeriesUpToOn k f J T)
    (hzero : ∀ x ∈ closure S ∪ closure T, (J x 0).curry0 = f x)
    (htraceS : ∀ i : ℕ, i ≤ k → ∀ x ∈ closure S, ContinuousWithinAt (J · i) S x)
    (htraceT : ∀ i : ℕ, i ≤ k → ∀ x ∈ closure T, ContinuousWithinAt (J · i) T x) :
    HasFTaylorSeriesUpToOn k f J (closure S ∪ closure T) ∧
      ContDiffOn ℝ k f (closure S ∪ closure T) := by
  have hcontS := fun i hi => continuousOn_closure_of_traces (htraceS i hi)
  have hcontT := fun i hi => continuousOn_closure_of_traces (htraceT i hi)
  have hl := taylorOn_closure_of_continuousJets hS hconvS hleft
    (fun x hx => hzero x (Or.inl hx)) hcontS
  have hr := taylorOn_closure_of_continuousJets hT hconvT hright
    (fun x hx => hzero x (Or.inr hx)) hcontT
  have hcont (i : ℕ) (hi : i ≤ k) : ContinuousOn (J · i) (closure S ∪ closure T) :=
    (hcontS i hi).union_of_isClosed (hcontT i hi) isClosed_closure isClosed_closure
  have hTaylor : HasFTaylorSeriesUpToOn k f J (closure S ∪ closure T) := by
    refine ⟨hzero, ?_, fun i hi => hcont i (by exact_mod_cast hi)⟩
    intro i hi x hx
    by_cases hxS : x ∈ closure S
    · apply (hl.fderivWithin i hi x hxS).union
      by_cases hxT : x ∈ closure T
      · exact hr.fderivWithin i hi x hxT
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [closure_closure])
    · exact (HasFDerivWithinAt.of_notMem_closure (by rwa [closure_closure])).union
        (hr.fderivWithin i hi x (hx.resolve_left hxS))
  exact ⟨hTaylor, hTaylor.contDiffOn⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.2, mixed traces). Convergence
of the derivative on all tuples of coordinate basis vectors is equivalent
to convergence of the full derivative in the multilinear operator norm. -/
theorem seamC3S1_multilinearTrace_iff
    {ι κ E F α : Type*} [Finite ι] [Finite κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (basis : Module.Basis κ ℝ E) {l : Filter α}
    {J : α → ContinuousMultilinearMap ℝ (fun _ : ι => E) F}
    {JStar : ContinuousMultilinearMap ℝ (fun _ : ι => E) F} :
    Tendsto J l (𝓝 JStar) ↔ ∀ v : ι → κ,
      Tendsto (fun x => J x (basis ∘ v)) l (𝓝 (JStar (basis ∘ v))) := by
  let evaluate : ContinuousMultilinearMap ℝ (fun _ : ι => E) F →ₗ[ℝ] ((ι → κ) → F) :=
    { toFun := fun M v => M (basis ∘ v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective evaluate := by
    intro P Q h
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    exact Module.Basis.ext_multilinear (fun _ => basis) (congrFun h)
  let : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : ι => E) F) :=
    FiniteDimensional.of_injective evaluate hinj
  have hemb := evaluate.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  exact hemb.tendsto_nhds_iff.trans tendsto_pi_nhds

end CriticalCollapse.NonColl
