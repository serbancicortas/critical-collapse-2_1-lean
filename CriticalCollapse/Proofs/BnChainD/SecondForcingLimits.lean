module

public import CriticalCollapse.Proofs.BnChainA.ForcingLimit
public import CriticalCollapse.Proofs.BnChainD.SecondOperator

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc04b Bnc04c Bnc04d Bnc04e

/-- Graph node BNC09-06: C1 radius
convergence and convergence of the actual prescribed edges/lower
sources imply convergence of the FULL second-order affine forcing,
with the negative horizontal source sign, and of the P1 forcing.
The singular row operators converge internally; forcing convergence
is a conclusion. -/
theorem bnc0906_second_forcing_limit {c η M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} {rn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r (1/4) M) (gn : ∀ n, CornerGeometry c η (rn n) (1/4) M)
    (hgrad : TendstoUniformlyOn (fun n => fderivWithin ℝ (rn n) (bncQuadrant c η))
      (fderivWithin ℝ r (bncQuadrant c η)) atTop (bncQuadrant c η))
    {eMn eQn ePn L1n L2n : ℕ → QuadrantBorel c η}
    {eM eQ eP L1 L2 : QuadrantBorel c η}
    (hM : Tendsto eMn atTop (𝓝 eM)) (hQ : Tendsto eQn atTop (𝓝 eQ))
    (hP : Tendsto ePn atTop (𝓝 eP)) (h1 : Tendsto L1n atTop (𝓝 L1))
    (h2 : Tendsto L2n atTop (𝓝 L2)) :
    Tendsto (fun n =>
      (borelEdgeRow hη (gn n) true (show (0:ℝ)<3 by norm_num) (eMn n)+
        borelSourceRow hη (gn n) true (show (0:ℝ)<3 by norm_num) (L2n n),
       borelEdgeRow hη (gn n) false (show (0:ℝ)<1 by norm_num) (eQn n)-
        borelSourceRow hη (gn n) false (show (0:ℝ)<1 by norm_num) (L2n n))) atTop
      (𝓝 (borelEdgeRow hη gr true (show (0:ℝ)<3 by norm_num) eM+
        borelSourceRow hη gr true (show (0:ℝ)<3 by norm_num) L2,
       borelEdgeRow hη gr false (show (0:ℝ)<1 by norm_num) eQ-
        borelSourceRow hη gr false (show (0:ℝ)<1 by norm_num) L2)) ∧
    Tendsto (fun n => borelEdgeRow hη (gn n) true (show (0:ℝ)<1 by norm_num) (ePn n)+
      borelSourceRow hη (gn n) true (show (0:ℝ)<1 by norm_num) (L1n n)) atTop
      (𝓝 (borelEdgeRow hη gr true (show (0:ℝ)<1 by norm_num) eP+
        borelSourceRow hη gr true (show (0:ℝ)<1 by norm_num) L1)) := by
  have app {An : ℕ → QuadrantBorel c η →L[ℝ] QuadrantBorel c η}
      {A : QuadrantBorel c η →L[ℝ] QuadrantBorel c η}
      {fn : ℕ → QuadrantBorel c η} {f : QuadrantBorel c η}
      (hA : Tendsto An atTop (𝓝 A)) (hf : Tendsto fn atTop (𝓝 f)) :
      Tendsto (fun n => An n (fn n)) atTop (𝓝 (A f)) :=
    (Continuous.clm_apply continuous_fst continuous_snd).tendsto (A,f) |>.comp (hA.prodMk_nhds hf)
  have eMlim := app (BnChainA.bnc09RpLoc_actual_edge_row_limit (q := 3) hη gr gn hgrad true (by norm_num)) hM
  have eQlim := app (BnChainA.bnc09RpLoc_actual_edge_row_limit (q := 1) hη gr gn hgrad false (by norm_num)) hQ
  have ePlim := app (BnChainA.bnc09RpLoc_actual_edge_row_limit (q := 1) hη gr gn hgrad true (by norm_num)) hP
  have sMlim := app (BnChainA.bnc09RpLoc_actual_source_row_limit (q := 3) hη gr gn hgrad true (by norm_num)) h2
  have sQlim := app (BnChainA.bnc09RpLoc_actual_source_row_limit (q := 1) hη gr gn hgrad false (by norm_num)) h2
  have sPlim := app (BnChainA.bnc09RpLoc_actual_source_row_limit (q := 1) hη gr gn hgrad true (by norm_num)) h1
  exact ⟨(eMlim.add sMlim).prodMk_nhds (eQlim.sub sQlim),ePlim.add sPlim⟩

end CriticalCollapse.BnChainD
