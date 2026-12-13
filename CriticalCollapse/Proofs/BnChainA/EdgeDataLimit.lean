module

public import CriticalCollapse.Proofs.BnChainA.NeighborhoodJets
public import CriticalCollapse.Proofs.BnChainA.ForcingLimit
public import CriticalCollapse.Proofs.Bnc293.CkLimits
public import CriticalCollapse.Proofs.Bnc293.ReferenceData

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology Bnc04b Bnc04c Bnc04d Bnc04e GGGou2

/-- Graph node BNC09-Rp-LOC#limit-c3, prescribed cone jets
: convergence in the literal one-dimensional
Ck norm gives uniform convergence of every frozen derivative. -/
theorem bnc09RpLoc_ckNorm_jet_limit {H : ℝ} (hH : 0 < H) {k j : ℕ}
    (hj : j ≤ k) {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) (Icc 0 H))
    (hf : ContDiffOn ℝ k f (Icc 0 H))
    (hl : Tendsto (fun n => YClass.ckNorm k H (fn n-f)) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n => iteratedDerivWithin j (fn n) (Icc 0 H))
      (iteratedDerivWithin j f (Icc 0 H)) atTop (Icc 0 H) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [(tendsto_order.1 hl).2 δ hδ] with n hn
  intro x hx
  have hb := YClass.abs_le_ckNorm ((hfn n).sub hf) hj hx
  change |iteratedDerivWithin j (fn n-f) (Icc 0 H) x| ≤ _ at hb
  rw [iteratedDerivWithin_sub (n := j) hx (uniqueDiffOn_Icc hH)
    (((hfn n).of_le (by exact_mod_cast hj)) x hx)
    ((hf.of_le (by exact_mod_cast hj)) x hx)] at hb
  rw [Real.dist_eq,abs_sub_comm]
  exact hb.trans_lt hn

/-- Graph node BNC09-Rp-LOC#limit-c3, actual prescribed edge
convergence. Positive-width agreement
with the same reference gives the three transverse bottom jets; the
outgoing C3 data norm gives the fourth. No edge-jet limit is assumed. -/
theorem bnc09RpLoc_actual_edges_of_data {c η η₀ : ℝ}
    (hη : 0 < η) (hηη₀ : η ≤ η₀)
    {φn : ℕ → ℝ × ℝ → ℝ} {φS : ℝ × ℝ → ℝ} {φC : ℝ → ℝ}
    (hφn : ∀ n, ContDiffOn ℝ 3 (φn n) (bncQuadrant c η))
    (hφS : ContDiffOn ℝ 3 φS (CentreExt.centreTriangle (c-η₀) (c+η₀)))
    (hφC : ContDiffOn ℝ 3 φC (Icc 0 η))
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρη : ∀ n, ρ n ≤ η)
    (hbase : ∀ n, EqOn (φn n) φS (Icc (c-η) c ×ˢ Icc c (c+ρ n)))
    (hcone : Tendsto (fun n => YClass.ckNorm 3 η
      ((fun y => φn n (c,c+y))-φC)) atTop (𝓝 0)) :
    ∃ e, Tendsto (fun n => actualBorelEdges hη (hφn n)) atTop (𝓝 e) := by
  let Q := bncQuadrant c η
  have hQ := (bnc0904_closed_calculus c hη).1
  have hm : MapsTo (fun y : ℝ => (c,c+y)) (Icc 0 η) Q := by
    intro y hy
    exact ⟨⟨by linarith,le_rfl⟩,by linarith [hy.1],by linarith [hy.2]⟩
  have htr (n : ℕ) : ContDiffOn ℝ 3 (fun y => φn n (c,c+y)) (Icc 0 η) :=
    (hφn n).comp (by fun_prop) hm
  have hl := bnc09RpLoc_ckNorm_jet_limit hη (le_refl 3) htr hφC hcone
  have hedge (n : ℕ) (u : ℝ) (hu : u ∈ Icc (c-η) c) (w : List Bool)
      (hw : w.length ≤ 3) :
      wordPartial Q w (φn n) (u,c) = wordPartial Q w (φn 0) (u,c) := by
    have hn := bnc09RpLoc_E1_jets_of_base hη (hρ n) hηη₀ (hρη n)
      (hφn n) hφS (hbase n) u hu w hw
    have hz := bnc09RpLoc_E1_jets_of_base hη (hρ 0) hηη₀ (hρη 0)
      (hφn 0) hφS (hbase 0) u hu w hw
    exact hn.trans hz.symm
  have hbottom (n : ℕ) :
      (actualBorelEdges hη (hφn n)).1.1 = (actualBorelEdges hη (hφn 0)).1.1 ∧
      (actualBorelEdges hη (hφn n)).2.1 = (actualBorelEdges hη (hφn 0)).2.1 ∧
      (actualBorelEdges hη (hφn n)).2.2 = (actualBorelEdges hη (hφn 0)).2.2 := by
    refine ⟨?_,?_,?_⟩
    · apply bnc0904_borel_ext
      intro p
      simpa [actualBorelEdges,closedBorelEdgeField,closedEdgeField,characteristicPoint,
        wordPartial,transportJets] using
        hedge n p.1.1 p.property.1.1 [false,true,false] (by decide)
    · apply bnc0904_borel_ext
      intro p
      simpa [actualBorelEdges,closedBorelEdgeField,closedEdgeField,characteristicPoint,
        wordPartial,transportJets] using
        hedge n p.1.1 p.property.1.1 [true,true,false] (by decide)
    · apply bnc0904_borel_ext
      intro p
      simpa [actualBorelEdges,closedBorelEdgeField,closedEdgeField,characteristicPoint,
        wordPartial,transportJets] using
        hedge n p.1.1 p.property.1.1 [true,true,true] (by decide)
  let F := fun p : ℝ × ℝ => iteratedDerivWithin 3 φC (Icc 0 η) (p.2-c)
  have hF : ContinuousOn F Q :=
    (hφC.continuousOn_iteratedDerivWithin (le_refl 3) (uniqueDiffOn_Icc hη)).comp
      (by fun_prop) (by intro p hp; exact ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩)
  have hright : Tendsto (fun n => (actualBorelEdges hη (hφn n)).1.2) atTop
      (𝓝 (closedBorelField hF)) := by
    apply (tendsto_iff_norm_sub_tendsto_zero
      (f := fun n => (actualBorelEdges hη (hφn n)).1.2) (b := closedBorelField hF)).mpr
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl (δ/2) (by positivity)] with n hn
    have hb : ‖(actualBorelEdges hη (hφn n)).1.2-closedBorelField hF‖ ≤ δ/2 := by
      apply lp.norm_le_of_forall_le (by positivity)
      intro p
      have hy : p.1.2-c ∈ Icc 0 η := ⟨by linarith [p.property.1.2.1],
        by linarith [p.property.1.2.2]⟩
      have hd := Bnc293.bnc09RpLoc_trace_v hQ hη hm 3 (hφn n) (p.1.2-c) hy
      have hh := hn (p.1.2-c) hy
      rw [Real.dist_eq,abs_sub_comm] at hh
      change |(transportJets Q (φn n)).2.1 (characteristicPoint c false p 0)-F p| ≤ δ/2
      simp only [transportJets,characteristicPoint,Bool.false_eq_true,ite_false,sub_zero]
      rw [hd] at hh
      simpa [F,Function.iterate_succ_apply',Function.iterate_zero_apply] using hh.le
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg
      ((actualBorelEdges hη (hφn n)).1.2-closedBorelField hF))]
    linarith
  have h2 : Tendsto (fun n => (actualBorelEdges hη (hφn n)).1.1) atTop
      (𝓝 ((actualBorelEdges hη (hφn 0)).1.1)) := by
    simpa only [(hbottom _).1] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (actualBorelEdges hη (hφn 0)).1.1) _ _)
  have h1 : Tendsto (fun n => (actualBorelEdges hη (hφn n)).2.1) atTop
      (𝓝 ((actualBorelEdges hη (hφn 0)).2.1)) := by
    simpa only [(hbottom _).2.1] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (actualBorelEdges hη (hφn 0)).2.1) _ _)
  have h0 : Tendsto (fun n => (actualBorelEdges hη (hφn n)).2.2) atTop
      (𝓝 ((actualBorelEdges hη (hφn 0)).2.2)) := by
    simpa only [(hbottom _).2.2] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (actualBorelEdges hη (hφn 0)).2.2) _ _)
  exact ⟨_,(h2.prodMk_nhds hright).prodMk_nhds (h1.prodMk_nhds h0)⟩

end CriticalCollapse.BnChainA
