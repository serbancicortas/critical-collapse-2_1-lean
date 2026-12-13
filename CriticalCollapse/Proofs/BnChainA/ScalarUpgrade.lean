module

public import CriticalCollapse.Proofs.Loc4Thm171.Compactness
public import CriticalCollapse.Proofs.GGGou2.FormalRelations

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 GGGou2 Loc4Thm171

/-- Graph node BNC09-Rp-LOC#limit-c3, scalar derivative identification
: uniform Cauchy control of the four canonical
third derivatives, together with the extracted C2 convergence, gives
classical C3 on the full closed convex domain. Schwarz supplies all
eight ordered third derivatives; no third derivative of the limit is assumed. -/
theorem bnc09RpLoc_scalar_C3_of_third_cauchy {D : Set (ℝ × ℝ)}
    (hv : Convex ℝ D) (hu : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ 3 (fn n) D) (hl : UniformJetLimit 2 D fn f)
    (h0 : UniformCauchySeqOn (fun n => partialU D (partialU D (partialU D (fn n)))) atTop D)
    (h1 : UniformCauchySeqOn (fun n => partialU D (partialU D (partialV D (fn n)))) atTop D)
    (h2 : UniformCauchySeqOn (fun n => partialU D (partialV D (partialV D (fn n)))) atTop D)
    (h3 : UniformCauchySeqOn (fun n => partialV D (partialV D (partialV D (fn n)))) atTop D) :
    ContDiffOn ℝ 3 f D ∧ UniformJetLimit 3 D fn f := by
  have hcongr {an bn : ℕ → ℝ × ℝ → ℝ}
      (ha : UniformCauchySeqOn an atTop D) (he : ∀ n, EqOn (an n) (bn n) D) :
      UniformCauchySeqOn bn atTop D := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro δ hδ
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp ha δ hδ
    refine ⟨N,?_⟩
    intro m hm n hn p hp
    rw [← he m hp,← he n hp]
    exact hN m hm n hn p hp
  have hword (a b d : Bool) :
      UniformCauchySeqOn (fun n => wordPartial D [a,b,d] (fn n)) atTop D := by
    have he (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ D) :=
      wordPartial_eq_canonical hu hcl [a,b,d] (hfn n) (by simp) hp
    cases a <;> cases b <;> cases d
    all_goals first
      | exact hcongr h0 (fun n p hp => by simpa [Function.iterate_succ_apply'] using (he n p hp).symm)
      | exact hcongr h1 (fun n p hp => by simpa [Function.iterate_succ_apply'] using (he n p hp).symm)
      | exact hcongr h2 (fun n p hp => by simpa [Function.iterate_succ_apply'] using (he n p hp).symm)
      | exact hcongr h3 (fun n p hp => by simpa [Function.iterate_succ_apply'] using (he n p hp).symm)
  have hc := uniformJetLimit_cauchy hl
  have hc3 : UniformJetCauchy 3 D fn :=
    ⟨hc.1,
      ⟨hc.2.1.1,
        ⟨hc.2.1.2.1,hword true true true,hword false true true⟩,
        ⟨hc.2.1.2.2,hword true false true,hword false false true⟩⟩,
      ⟨hc.2.2.1,
        ⟨hc.2.2.2.1,hword true true false,hword false true false⟩,
        ⟨hc.2.2.2.2,hword true false false,hword false false false⟩⟩⟩
  obtain ⟨g,hg,hlg⟩ := exists_contDiffOn_uniformJetLimit hv hu hcl 3 fn hfn hc3
  have he : EqOn g f D := by
    intro p hp
    exact tendsto_nhds_unique (hlg.tendsto.tendsto_at hp) (hl.tendsto.tendsto_at hp)
  exact ⟨hg.congr he.symm,hlg.congr he⟩

end CriticalCollapse.BnChainA
