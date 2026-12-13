module

public import CriticalCollapse.Proofs.BnChainA.EdgeLimit
public import CriticalCollapse.Proofs.BnChainA.SourceLimit

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology Bnc04b Bnc04c Bnc04d Bnc04e

/-- Graph node BNC09-Rp-LOC#limit-c3, source norm passage
: uniform convergence of the actual
continuous forcing fields gives convergence of their pointwise
Borel representatives in the Banach supremum norm. -/
theorem bnc09RpLoc_closedBorel_field_limit {c η : ℝ}
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContinuousOn (fn n) (bncQuadrant c η))
    (hf : ContinuousOn f (bncQuadrant c η))
    (hl : TendstoUniformlyOn fn f atTop (bncQuadrant c η)) :
    Tendsto (fun n => closedBorelField (hfn n)) atTop (𝓝 (closedBorelField hf)) := by
  apply (tendsto_iff_norm_sub_tendsto_zero
    (f := fun n => closedBorelField (hfn n)) (b := closedBorelField hf)).mpr
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl (δ/2) (by positivity)] with n hn
  have hb : ‖closedBorelField (hfn n)-closedBorelField hf‖ ≤ δ/2 := by
    apply lp.norm_le_of_forall_le (by positivity)
    intro p
    change |fn n p-f p| ≤ δ/2
    have hh := hn p p.property.1
    rw [Real.dist_eq,abs_sub_comm] at hh
    exact hh.le
  rw [Real.dist_eq,sub_zero,
    abs_of_nonneg (norm_nonneg (closedBorelField (hfn n)-closedBorelField hf))]
  linarith

/-- Graph node BNC09-Rp-LOC#limit-c3, full affine forcing
: the actual edge and source operators
carry the four convergent prescribed edge terms and the three Lij
terms to convergence of the exact source forcing vector b_n. -/
theorem bnc09RpLoc_actual_forcing_limit {c η M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} {rn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r (1/4) M)
    (gn : ∀ n, CornerGeometry c η (rn n) (1/4) M)
    (hgrad : TendstoUniformlyOn
      (fun n => fderivWithin ℝ (rn n) (bncQuadrant c η))
      (fderivWithin ℝ r (bncQuadrant c η)) atTop (bncQuadrant c η))
    {en : ℕ → (QuadrantBorel c η × QuadrantBorel c η) × (QuadrantBorel c η × QuadrantBorel c η)}
    {e : (QuadrantBorel c η × QuadrantBorel c η) × (QuadrantBorel c η × QuadrantBorel c η)}
    {L02n L11n L20n : ℕ → QuadrantBorel c η} {L02 L11 L20 : QuadrantBorel c η}
    (he : Tendsto en atTop (𝓝 e)) (h02 : Tendsto L02n atTop (𝓝 L02))
    (h11 : Tendsto L11n atTop (𝓝 L11)) (h20 : Tendsto L20n atTop (𝓝 L20)) :
    Tendsto (fun n => borelCornerForcing hη (gn n) (en n) (L02n n) (L11n n) (L20n n)) atTop
      (𝓝 (borelCornerForcing hη gr e L02 L11 L20)) := by
  let E := QuadrantBorel c η
  have happ {An : ℕ → E →L[ℝ] E} {A : E →L[ℝ] E} {fn : ℕ → E} {f : E}
      (hA : Tendsto An atTop (𝓝 A)) (hf : Tendsto fn atTop (𝓝 f)) :
      Tendsto (fun n => An n (fn n)) atTop (𝓝 (A f)) := by
    have hc : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (hc.tendsto (A,f)).comp (hA.prodMk_nhds hf)
  have he2 := happ (bnc09RpLoc_actual_edge_row_limit hη gr gn hgrad true
    (by norm_num : (0:ℝ)<5)) he.fst_nhds.fst_nhds
  have he3 := happ (bnc09RpLoc_actual_edge_row_limit hη gr gn hgrad false
    (by norm_num : (0:ℝ)<1)) he.fst_nhds.snd_nhds
  have he1 := happ (bnc09RpLoc_actual_edge_row_limit hη gr gn hgrad true
    (by norm_num : (0:ℝ)<3)) he.snd_nhds.fst_nhds
  have he0 := happ (bnc09RpLoc_actual_edge_row_limit hη gr gn hgrad true
    (by norm_num : (0:ℝ)<1)) he.snd_nhds.snd_nhds
  have hS2 := happ (bnc09RpLoc_actual_source_row_limit hη gr gn hgrad true
    (by norm_num : (0:ℝ)<5)) h02
  have hS3 := happ (bnc09RpLoc_actual_source_row_limit hη gr gn hgrad false
    (by norm_num : (0:ℝ)<1)) h02
  have hS1 := happ (bnc09RpLoc_actual_source_row_limit hη gr gn hgrad true
    (by norm_num : (0:ℝ)<3)) h11
  have hS0 := happ (bnc09RpLoc_actual_source_row_limit hη gr gn hgrad true
    (by norm_num : (0:ℝ)<1)) h20
  exact ((he2.add hS2).prodMk_nhds (he3.sub hS3)).prodMk_nhds
    ((he1.add hS1).prodMk_nhds (he0.add hS0))

end CriticalCollapse.BnChainA
