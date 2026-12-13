module

public import CriticalCollapse.Proofs.BnChainD.SecondCompositionBounds
public import CriticalCollapse.Proofs.BnChainD.SecondElimination

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc04b Bnc04c Bnc04d Bnc04e

/-- Graph node BNC09-06: convergence of
ALL three second scalar jets in the actual pointwise Banach carrier.
The rows are the literal equations supplied by
bnc0906_actual_second_borel_system. Operator and affine-forcing
convergence, the norm bound and elimination of Q1 are internal.
The uniform geometry smallness is the landed AXC2b composition
certificate, fixed before the sequence. No separate full-block
two-step norm or affine-forcing convergence premise is required. -/
theorem bnc0906_second_rows_convergence {c η m B : ℝ} (hη : 0 < η) (hm : (1:ℝ)/4 ≤ m)
    {r : ℝ × ℝ → ℝ} {rn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r m B) (gn : ∀ n, CornerGeometry c η (rn n) m B)
    (hsmall : Ready141.gtCtAxc2bFlatFactor*(B/m)^3 ≤ 1/2)
    (hgrad : TendstoUniformlyOn (fun n => fderivWithin ℝ (rn n) (bncQuadrant c η))
      (fderivWithin ℝ r (bncQuadrant c η)) atTop (bncQuadrant c η))
    {eMn eQn ePn L1n L2n Mn Qn Pn : ℕ → QuadrantBorel c η}
    {eM eQ eP L1 L2 M Q P : QuadrantBorel c η}
    (hEM : Tendsto eMn atTop (𝓝 eM)) (hEQ : Tendsto eQn atTop (𝓝 eQ))
    (hEP : Tendsto ePn atTop (𝓝 eP)) (h1 : Tendsto L1n atTop (𝓝 L1)) (h2 : Tendsto L2n atTop (𝓝 L2))
    (hMn : ∀ n, Mn n=borelRow hη (gn n) true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num) (Qn n)+
      (borelEdgeRow hη (gn n) true (show (0:ℝ)<3 by norm_num) (eMn n)+
       borelSourceRow hη (gn n) true (show (0:ℝ)<3 by norm_num) (L2n n)))
    (hQn : ∀ n, Qn n=borelRow hη (gn n) false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) (Mn n)+
      (borelEdgeRow hη (gn n) false (show (0:ℝ)<1 by norm_num) (eQn n)-
       borelSourceRow hη (gn n) false (show (0:ℝ)<1 by norm_num) (L2n n)))
    (hPn : ∀ n, Pn n=borelRow hη (gn n) true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) (Mn n)+
      (borelEdgeRow hη (gn n) true (show (0:ℝ)<1 by norm_num) (ePn n)+
       borelSourceRow hη (gn n) true (show (0:ℝ)<1 by norm_num) (L1n n)))
    (hM : M=borelRow hη gr true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num) Q+
      (borelEdgeRow hη gr true (show (0:ℝ)<3 by norm_num) eM+
       borelSourceRow hη gr true (show (0:ℝ)<3 by norm_num) L2))
    (hQ : Q=borelRow hη gr false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) M+
      (borelEdgeRow hη gr false (show (0:ℝ)<1 by norm_num) eQ-
       borelSourceRow hη gr false (show (0:ℝ)<1 by norm_num) L2))
    (hP : P=borelRow hη gr true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) M+
      (borelEdgeRow hη gr true (show (0:ℝ)<1 by norm_num) eP+
       borelSourceRow hη gr true (show (0:ℝ)<1 by norm_num) L1)) :
    Tendsto (fun n => (Mn n,Qn n,Pn n)) atTop (𝓝 (M,Q,P)) := by
  have lower {f : ℝ × ℝ → ℝ} (g : CornerGeometry c η f m B) : CornerGeometry c η f (1/4) B := by
    refine ⟨g.regular,g.corner,by norm_num,?_⟩
    intro p hp
    obtain ⟨h1,h2,h3,h4⟩ := g.slopes p hp
    exact ⟨hm.trans h1,h2,hm.trans h3,h4⟩
  have lM := BnChainA.bnc09RpLoc_actual_borel_row_limit (q := 3) (lam := 1)
    hη (lower gr) (fun n => lower (gn n)) hgrad true (by norm_num) (by norm_num)
  have lQ := BnChainA.bnc09RpLoc_actual_borel_row_limit (q := 1) (lam := 3)
    hη (lower gr) (fun n => lower (gn n)) hgrad false (by norm_num) (by norm_num)
  have lP := BnChainA.bnc09RpLoc_actual_borel_row_limit (q := 1) (lam := 3)
    hη (lower gr) (fun n => lower (gn n)) hgrad true (by norm_num) (by norm_num)
  obtain ⟨lforce,lPure⟩ := bnc0906_second_forcing_limit hη (lower gr) (fun n => lower (gn n))
    hgrad hEM hEQ hEP h1 h2
  obtain ⟨lm,lq⟩ := bnc0906_second_elimination_limit lM lQ lforce.fst_nhds lforce.snd_nhds
    (fun n => (bnc0906_second_composition_bound hη (gn n)).trans hsmall) hMn hQn hM hQ
  have appCont : Continuous (fun z : (QuadrantBorel c η →L[ℝ] QuadrantBorel c η) × QuadrantBorel c η => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have lp : Tendsto (fun n =>
      borelRow hη (gn n) true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) (Mn n)+
        (borelEdgeRow hη (gn n) true (show (0:ℝ)<1 by norm_num) (ePn n)+
         borelSourceRow hη (gn n) true (show (0:ℝ)<1 by norm_num) (L1n n))) atTop
      (𝓝 (borelRow hη gr true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) M+
        (borelEdgeRow hη gr true (show (0:ℝ)<1 by norm_num) eP+
         borelSourceRow hη gr true (show (0:ℝ)<1 by norm_num) L1))) :=
    ((appCont.tendsto _).comp (lP.prodMk_nhds lm)).add lPure
  rw [← hP] at lp
  have lp' := lp.congr' (Eventually.of_forall (fun n => (hPn n).symm))
  exact lm.prodMk_nhds (lq.prodMk_nhds lp')

end CriticalCollapse.BnChainD
