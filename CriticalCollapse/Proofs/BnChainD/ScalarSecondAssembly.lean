module

public import CriticalCollapse.Proofs.BnChainD.SecondConstructedLimit
public import CriticalCollapse.Proofs.BnChainD.SecondActualSystem
public import CriticalCollapse.Proofs.BnChainD.SecondRowsConvergence
public import CriticalCollapse.Proofs.BnChainD.SecondJetReconstruction

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainD
open Set Filter Topology GtCt14 Bnc04b Bnc04c Bnc04d Bnc04e Defs146

/-- Graph node BNC09-06: derive the actual
affine equations, construct the limiting second jets and reconstruct
classical C2 of the SAME previously identified C1 scalar limit.
The pure jets and their affine equations are conclusions. Neither
second derivatives nor an affine system of the limit are assumed.
The prescribed edge and lower-source inputs are analytic data to
be instantiated from the complete source producers. -/
theorem bnc0906_scalar_c2_from_actual_rows {c η m B : ℝ}
    (hη : 0 < η) (hm : (1:ℝ)/4 ≤ m)
    {r : ℝ × ℝ → ℝ} {rn fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r m B) (gn : ∀ n, CornerGeometry c η (rn n) m B)
    (hsmall : Ready141.gtCtAxc2bFlatFactor*(B/m)^3 ≤ 1/2)
    (hgrad : TendstoUniformlyOn (fun n => fderivWithin ℝ (rn n) (bncQuadrant c η))
      (fderivWithin ℝ r (bncQuadrant c η)) atTop (bncQuadrant c η))
    (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (bncQuadrant c η))
    (lφ : UniformJetLimit 1 (bncQuadrant c η) fn f)
    (hWave : ∀ n, ∀ p ∈ bncPuncturedQuadrant c η,
      2*rn n p*partialU (bncPuncturedQuadrant c η) (partialV (bncPuncturedQuadrant c η) (fn n)) p+
      partialU (bncPuncturedQuadrant c η) (rn n) p*partialV (bncPuncturedQuadrant c η) (fn n) p+
      partialV (bncPuncturedQuadrant c η) (rn n) p*partialU (bncPuncturedQuadrant c η) (fn n) p=0)
    {Mn eMn eQn ePn L1n L2n : ℕ → QuadrantBorel c η}
    {eM eQ eP L1 L2 : QuadrantBorel c η}
    (hMcont : ∀ n, Continuous (fun p => Mn n p))
    (hEQcont : ∀ n, Continuous (fun p => eQn n p))
    (hEPcont : ∀ n, Continuous (fun p => ePn n p))
    (hL1cont : ∀ n, Continuous (fun p => L1n n p))
    (hL2cont : ∀ n, Continuous (fun p => L2n n p))
    (hMval : ∀ n, ∀ p : bncPuncturedQuadrant c η,
      Mn n p=partialU (bncPuncturedQuadrant c η) (partialV (bncPuncturedQuadrant c η) (fn n)) p)
    (hL1val : ∀ n, ∀ p : bncPuncturedQuadrant c η,
      L1n n p=axc2bL1 (bncPuncturedQuadrant c η) (rn n) (fn n) p)
    (hL2val : ∀ n, ∀ p : bncPuncturedQuadrant c η,
      L2n n p=axc2bL2 (bncPuncturedQuadrant c η) (rn n) (fn n) p)
    (hEMval : ∀ n, ∀ p : bncPuncturedQuadrant c η,
      ∀ hp : characteristicPoint c true p 0 ∈ bncPuncturedQuadrant c η,
        eMn n p=Mn n ⟨characteristicPoint c true p 0,hp⟩)
    (hEQval : ∀ n, ∀ p : bncPuncturedQuadrant c η, c < p.val.2 →
      eQn n p=partialV (bncPuncturedQuadrant c η)
        (partialV (bncPuncturedQuadrant c η) (fn n)) (c,p.val.2))
    (hEPval : ∀ n, ∀ p : bncPuncturedQuadrant c η, p.val.1 < c →
      ePn n p=partialU (bncPuncturedQuadrant c η)
        (partialU (bncPuncturedQuadrant c η) (fn n)) (p.val.1,c))
    (hEM : Tendsto eMn atTop (𝓝 eM)) (hEQ : Tendsto eQn atTop (𝓝 eQ))
    (hEP : Tendsto ePn atTop (𝓝 eP)) (h1 : Tendsto L1n atTop (𝓝 L1))
    (h2 : Tendsto L2n atTop (𝓝 L2)) :
    ContDiffOn ℝ 2 f (bncQuadrant c η) ∧ UniformJetLimit 2 (bncQuadrant c η) fn f := by
  classical
  have rows (n : ℕ) := bnc0906_actual_second_borel_system hη (gn n)
    ((hfn n).mono sdiff_subset) (hWave n) (Mn n) (eMn n) (eQn n) (ePn n) (L1n n) (L2n n)
    (hMcont n) (hEQcont n) (hEPcont n) (hL1cont n) (hL2cont n)
    (hMval n) (hL1val n) (hL2val n) (hEMval n) (hEQval n) (hEPval n)
  choose Qn Pn _ _ hQval hPval hsystem hProw using rows
  have lower {R : ℝ × ℝ → ℝ} (g : CornerGeometry c η R m B) :
      CornerGeometry c η R (1/4) B := by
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
  have rowM (n : ℕ) : Mn n =
      borelRow hη (gn n) true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num) (Qn n)+
      (borelEdgeRow hη (gn n) true (show (0:ℝ)<3 by norm_num) (eMn n)+
        borelSourceRow hη (gn n) true (show (0:ℝ)<3 by norm_num) (L2n n)) :=
    congrArg Prod.fst (hsystem n)
  have rowQ (n : ℕ) : Qn n =
      borelRow hη (gn n) false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) (Mn n)+
      (borelEdgeRow hη (gn n) false (show (0:ℝ)<1 by norm_num) (eQn n)-
        borelSourceRow hη (gn n) false (show (0:ℝ)<1 by norm_num) (L2n n)) :=
    congrArg Prod.snd (hsystem n)
  obtain ⟨M,Q,_,_,lm,lq⟩ := bnc0906_construct_second_limit lM lQ
    lforce.fst_nhds lforce.snd_nhds
    (fun n => (bnc0906_second_composition_bound hη (gn n)).trans hsmall) rowM rowQ
  have appCont : Continuous
      (fun z : (QuadrantBorel c η →L[ℝ] QuadrantBorel c η) × QuadrantBorel c η => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have limP : Tendsto (fun n =>
      borelRow hη (gn n) true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) (Mn n)+
        (borelEdgeRow hη (gn n) true (show (0:ℝ)<1 by norm_num) (ePn n)+
         borelSourceRow hη (gn n) true (show (0:ℝ)<1 by norm_num) (L1n n))) atTop
      (𝓝 (borelRow hη gr true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) M+
        (borelEdgeRow hη gr true (show (0:ℝ)<1 by norm_num) eP+
         borelSourceRow hη gr true (show (0:ℝ)<1 by norm_num) L1))) :=
    ((appCont.tendsto _).comp (lP.prodMk_nhds lm)).add lPure
  have hPn' (n : ℕ) :
      borelRow hη (gn n) true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) (Mn n)+
        (borelEdgeRow hη (gn n) true (show (0:ℝ)<1 by norm_num) (ePn n)+
         borelSourceRow hη (gn n) true (show (0:ℝ)<1 by norm_num) (L1n n))=Pn n := by
    simpa only [add_assoc] using (hProw n).symm
  have lp' := limP.congr' (Eventually.of_forall hPn')
  have hU := (bnc0904_closed_calculus c hη).1
  have hS := (bnc0904_punctured_calculus c hη).1
  have second (n : ℕ) := bnc0904_second_subset (S := bncPuncturedQuadrant c η)
    sdiff_subset hS hU (hfn n)
  apply bnc0906_scalar_c2_of_borel_limit hη hfn lφ (lm.prodMk_nhds (lq.prodMk_nhds lp'))
  · intro n p
    exact (hMval n p).trans (second n (1,0) (0,1) p.property)
  · intro n p
    exact (hQval n p).trans (second n (0,1) (0,1) p.property)
  · intro n p
    exact (hPval n p).trans (second n (1,0) (1,0) p.property)

end CriticalCollapse.BnChainD
