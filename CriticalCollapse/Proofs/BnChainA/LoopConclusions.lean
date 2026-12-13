module

public import CriticalCollapse.Proofs.BnChainA.ActualLoop
public import CriticalCollapse.Proofs.BnChainA.WaveJetLimit

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4Thm171 Bnc04b Bnc04c Bnc04d Bnc04e

/-- Graph node BNC09-Rp-LOC#limit-c3, closed characteristic restriction
: uniform convergence of an actual continuous field
also gives convergence of its prescribed characteristic edge field in
the pointwise Borel supremum norm. The corner is included. -/
theorem bnc09RpLoc_closedBorel_edge_limit {c η : ℝ}
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContinuousOn (fn n) (bncQuadrant c η))
    (hf : ContinuousOn f (bncQuadrant c η))
    (hl : TendstoUniformlyOn fn f atTop (bncQuadrant c η)) (vertical : Bool) :
    Tendsto (fun n => closedBorelEdgeField (hfn n) vertical) atTop
      (𝓝 (closedBorelEdgeField hf vertical)) := by
  apply (tendsto_iff_norm_sub_tendsto_zero
    (f := fun n => closedBorelEdgeField (hfn n) vertical)
    (b := closedBorelEdgeField hf vertical)).mpr
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl (δ/2) (by positivity)] with n hn
  have hb : ‖closedBorelEdgeField (hfn n) vertical-closedBorelEdgeField hf vertical‖ ≤ δ/2 := by
    apply lp.norm_le_of_forall_le (by positivity)
    intro p
    have hm := bnc0904_characteristicPoint_mem vertical p.property.1
      (show (0:ℝ) ∈ Icc 0 (characteristicLength c vertical p) from
        ⟨le_rfl,bnc0904_characteristicLength_nonneg vertical p.property.1⟩)
    have hh := hn _ hm
    rw [Real.dist_eq,abs_sub_comm] at hh
    exact hh.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  linarith

/-- Graph node BNC09-Rp-LOC#limit-c3, literal third-jet and edge limits
: complete frozen C3 jet convergence
identifies the limit of the actual four-vector Z and all four edge
profiles with those of the constructed classical scalar. -/
theorem bnc09RpLoc_actual_jet_and_edges_limit {c η : ℝ} (hη : 0 < η)
    {φn : ℕ → ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hφn : ∀ n, ContDiffOn ℝ 3 (φn n) (bncQuadrant c η))
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant c η))
    (lp : UniformJetLimit 3 (bncQuadrant c η) φn φ) :
    Tendsto (fun n => actualBorelJet hη (hφn n)) atTop (𝓝 (actualBorelJet hη hφ)) ∧
    Tendsto (fun n => actualBorelEdges hη (hφn n)) atTop (𝓝 (actualBorelEdges hη hφ)) := by
  have cn (n : ℕ) := bnc0904_transportJets_continuous
    (bnc0904_closed_calculus c hη).1 (hφn n)
  have cf := bnc0904_transportJets_continuous (bnc0904_closed_calculus c hη).1 hφ
  have l2 := bnc09RpLoc_word_limit [false,true,false] lp
  have l3 := bnc09RpLoc_word_limit [false,false,false] lp
  have l1 := bnc09RpLoc_word_limit [true,true,false] lp
  have l0 := bnc09RpLoc_word_limit [true,true,true] lp
  constructor
  · exact ((bnc09RpLoc_closedBorel_field_limit (fun n => (cn n).1) cf.1 l2).prodMk_nhds
      (bnc09RpLoc_closedBorel_field_limit (fun n => (cn n).2.1) cf.2.1 l3)).prodMk_nhds
      ((bnc09RpLoc_closedBorel_field_limit (fun n => (cn n).2.2.1) cf.2.2.1 l1).prodMk_nhds
        (bnc09RpLoc_closedBorel_field_limit (fun n => (cn n).2.2.2) cf.2.2.2 l0))
  · exact ((bnc09RpLoc_closedBorel_edge_limit (fun n => (cn n).1) cf.1 l2 true).prodMk_nhds
      (bnc09RpLoc_closedBorel_edge_limit (fun n => (cn n).2.1) cf.2.1 l3 false)).prodMk_nhds
      ((bnc09RpLoc_closedBorel_edge_limit (fun n => (cn n).2.2.1) cf.2.2.1 l1 true).prodMk_nhds
        (bnc09RpLoc_closedBorel_edge_limit (fun n => (cn n).2.2.2) cf.2.2.2 l0 true))

/-- Graph node BNC09-Rp-LOC#limit-c3, all intermediate limit clauses
. The operators A_n, every source integral
row, all L_ij fields, the full forcing b_n, the actual Z_n and the
singular radius ratios converge to their literal constructed counterparts.
No operator, forcing, edge or radius-ratio limit is a premise. -/
theorem bnc09RpLoc_literal_loop_limits {c η M : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} {rn φn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r (1/4) M)
    (gn : ∀ n, CornerGeometry c η (rn n) (1/4) M)
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant c η))
    (hφn : ∀ n, ContDiffOn ℝ 3 (φn n) (bncQuadrant c η))
    (lr : UniformJetLimit 3 (bncQuadrant c η) rn r)
    (lp : UniformJetLimit 3 (bncQuadrant c η) φn φ) :
    Tendsto (fun n => borelCornerOperator hη (gn n)) atTop (𝓝 (borelCornerOperator hη gr)) ∧
    (∀ (vertical : Bool) (q : ℝ) (hq : 0 < q),
      Tendsto (fun n => borelSourceRow hη (gn n) vertical hq) atTop
        (𝓝 (borelSourceRow hη gr vertical hq))) ∧
    TendstoUniformlyOn (fun n => thirdSource02 (bncQuadrant c η) (rn n) (φn n))
      (thirdSource02 (bncQuadrant c η) r φ) atTop (bncQuadrant c η) ∧
    TendstoUniformlyOn (fun n => thirdSource11 (bncQuadrant c η) (rn n) (φn n))
      (thirdSource11 (bncQuadrant c η) r φ) atTop (bncQuadrant c η) ∧
    TendstoUniformlyOn (fun n => thirdSource20 (bncQuadrant c η) (rn n) (φn n))
      (thirdSource20 (bncQuadrant c η) r φ) atTop (bncQuadrant c η) ∧
    Tendsto (fun n => actualBorelCornerForcing hη (gn n) (hφn n)) atTop
      (𝓝 (actualBorelCornerForcing hη gr hφ)) ∧
    Tendsto (fun n => actualBorelJet hη (hφn n)) atTop (𝓝 (actualBorelJet hη hφ)) ∧
    Tendsto (fun n => actualBorelEdges hη (hφn n)) atTop (𝓝 (actualBorelEdges hη hφ)) ∧
    TendstoUniformlyOn (fun n p => rn n p/r p) (fun _ => 1) atTop
      (bncPuncturedQuadrant c η) := by
  have hgrad := bnc09RpLoc_gradient_of_coordinate_limit
    (uniformJetLimit_mono (by norm_num : 1 ≤ 3) lr)
  have hA := bnc09RpLoc_actual_corner_operator_limit hη gr gn hgrad
  have hL := bnc09RpLoc_sources_uniform_limit (isCompact_Icc.prod isCompact_Icc)
    (bnc0904_closed_calculus c hη).1 (fun n => (gn n).regular)
    (fun n => (hφn n).of_le (by norm_num)) gr.regular (hφ.of_le (by norm_num)) lr
    (uniformJetLimit_mono (by norm_num : 2 ≤ 3) lp)
  have cn (n : ℕ) := bnc0904_sources_continuous
    (bnc0904_closed_calculus c hη).1 (gn n).regular (hφn n)
  have cf := bnc0904_sources_continuous (bnc0904_closed_calculus c hη).1 gr.regular hφ
  have hZ := bnc09RpLoc_actual_jet_and_edges_limit hη hφn hφ lp
  have hb := bnc09RpLoc_actual_forcing_limit hη gr gn hgrad hZ.2
    (bnc09RpLoc_closedBorel_field_limit (fun n => (cn n).1) cf.1 hL.1)
    (bnc09RpLoc_closedBorel_field_limit (fun n => (cn n).2.1) cf.2.1 hL.2.1)
    (bnc09RpLoc_closedBorel_field_limit (fun n => (cn n).2.2) cf.2.2 hL.2.2)
  refine ⟨hA,fun vertical q hq => bnc09RpLoc_actual_source_row_limit hη gr gn hgrad vertical hq,
    hL.1,hL.2.1,hL.2.2,hb,hZ.1,hZ.2,?_⟩
  exact bnc09RpLoc_radius_ratio_uniform_limit hη (gr.regular.of_le (by norm_num))
    (fun n => (gn n).regular.of_le (by norm_num)) gr.corner (fun n => (gn n).corner)
    (fun p hp => by have hh := (bnc0904_radius_comparison gr hp).1; linarith) hgrad

end CriticalCollapse.BnChainA
