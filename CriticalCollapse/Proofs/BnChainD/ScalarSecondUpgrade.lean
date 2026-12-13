module

public import CriticalCollapse.Proofs.BnChainA.PuncturedLimit
public import CriticalCollapse.Proofs.BnChainD.QuadrantCompactness
public import CriticalCollapse.Proofs.GGGou2.FormalRelations
public import CriticalCollapse.Proofs.Bnc04d.ClosedJets

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology GtCt14

/-- Graph node BNC09-06: uniform Cauchy
control of UU,UV,VV and an already identified C1 limit reconstruct
an ACTUAL classical C2 limit on the closed carrier. The other mixed
order follows from within-domain commutation, not an extra input. -/
theorem bnc0906_c2_of_second_cauchy {D : Set (ℝ × ℝ)}
    (hv : Convex ℝ D) (hu : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) D) (hl : UniformJetLimit 1 D fn f)
    (hUU : UniformCauchySeqOn (fun n => partialU D (partialU D (fn n))) atTop D)
    (hUV : UniformCauchySeqOn (fun n => partialU D (partialV D (fn n))) atTop D)
    (hVV : UniformCauchySeqOn (fun n => partialV D (partialV D (fn n))) atTop D) :
    ContDiffOn ℝ 2 f D ∧ UniformJetLimit 2 D fn f := by
  have hVU : UniformCauchySeqOn (fun n => partialV D (partialU D (fn n))) atTop D := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hUV ε hε
    refine ⟨N,?_⟩
    intro n hn m hm p hp
    rw [Calc.partialV_partialU_comm hu hcl (hfn n) hp,
      Calc.partialV_partialU_comm hu hcl (hfn m) hp]
    exact hN n hn m hm p hp
  have hc : UniformJetCauchy 2 D fn :=
    ⟨hl.1.uniformCauchySeqOn,⟨hl.2.1.uniformCauchySeqOn,hUU,hVU⟩,
      ⟨hl.2.2.uniformCauchySeqOn,hUV,hVV⟩⟩
  obtain ⟨g,hg,lg⟩ := exists_contDiffOn_uniformJetLimit hv hu hcl 2 fn hfn hc
  have he : EqOn g f D := fun p hp => tendsto_nhds_unique
    (lg.1.tendsto_at hp) (hl.1.tendsto_at hp)
  exact ⟨hg.congr he.symm,lg.congr he⟩

/-- Graph node BNC09-06: Banach control
of the actual second jets off the corner suffices on the entire
closed quadrant. Continuity of each C2 approximant fills in the
corner, without an assumed common modulus or limiting second jet. -/
theorem bnc0906_scalar_c2_including_corner {c η : ℝ} (hη : 0 < η)
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (Bnc04b.bncQuadrant c η))
    (hl : UniformJetLimit 1 (Bnc04b.bncQuadrant c η) fn f)
    (hUU : UniformCauchySeqOn (fun n => partialU (Bnc04b.bncQuadrant c η)
      (partialU (Bnc04b.bncQuadrant c η) (fn n))) atTop (Bnc04b.bncPuncturedQuadrant c η))
    (hUV : UniformCauchySeqOn (fun n => partialU (Bnc04b.bncQuadrant c η)
      (partialV (Bnc04b.bncQuadrant c η) (fn n))) atTop (Bnc04b.bncPuncturedQuadrant c η))
    (hVV : UniformCauchySeqOn (fun n => partialV (Bnc04b.bncQuadrant c η)
      (partialV (Bnc04b.bncQuadrant c η) (fn n))) atTop (Bnc04b.bncPuncturedQuadrant c η)) :
    ContDiffOn ℝ 2 f (Bnc04b.bncQuadrant c η) ∧
      UniformJetLimit 2 (Bnc04b.bncQuadrant c η) fn f := by
  have hu := (Bnc04d.bnc0904_closed_calculus c hη).1
  have hd := BnChainA.bnc09RpLoc_punctured_quadrant_dense (c := c) hη
  have cU := fun n => Calc.contDiffOn_partialU hu (hfn n)
  have cV := fun n => Calc.contDiffOn_partialV hu (hfn n)
  have hcl : Bnc04b.bncQuadrant c η ⊆ closure (interior (Bnc04b.bncQuadrant c η)) :=
    by
      have hv : Convex ℝ (Bnc04b.bncQuadrant c η) := (convex_Icc _ _).prod (convex_Icc _ _)
      have hi : (interior (Bnc04b.bncQuadrant c η)).Nonempty := by
        refine ⟨(c-η/2,c+η/2),?_⟩
        change (c-η/2,c+η/2) ∈ interior (Icc (c-η) c ×ˢ Icc c (c+η))
        rw [interior_prod_eq,interior_Icc,interior_Icc]
        exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
      rw [hv.closure_interior_eq_closure_of_nonempty_interior hi]
      exact subset_closure
  exact bnc0906_c2_of_second_cauchy ((convex_Icc _ _).prod (convex_Icc _ _)) hu hcl hfn hl
    (BnChainA.bnc09RpLoc_uniformCauchy_on_closure hd
      (fun n => (Calc.contDiffOn_partialU hu (cU n)).continuousOn) hUU)
    (BnChainA.bnc09RpLoc_uniformCauchy_on_closure hd
      (fun n => (Calc.contDiffOn_partialU hu (cV n)).continuousOn) hUV)
    (BnChainA.bnc09RpLoc_uniformCauchy_on_closure hd
      (fun n => (Calc.contDiffOn_partialV hu (cV n)).continuousOn) hVV)

end CriticalCollapse.BnChainD
