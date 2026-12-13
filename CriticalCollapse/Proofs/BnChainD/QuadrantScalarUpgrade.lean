module

public import CriticalCollapse.Proofs.BnChainD.ScalarSecondAssembly
public import CriticalCollapse.Proofs.BnChainD.LowerBorelSources
public import CriticalCollapse.Proofs.BnChainA.CompactLimit

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainD
open Set Filter Topology GtCt14 Bnc04b Bnc04c Bnc04d Bnc04e

/-- Graph node BNC09-06: upgrade the SAME
identified C1 scalar limit to classical C2 on the entire closed
quadrant from the actual frozen solutions, radius C2 convergence
and the three prescribed second-edge jet limits. All actual Borel
fields, lower sources, source-norm limits, affine equations, limiting
fixed points and corner reconstruction are constructed internally.
The common geometry certificate is supplied by the proved uniform
radius cutoff. No limiting scalar second derivative is assumed. -/
theorem bnc0906_quadrant_scalar_upgrade {c η m B Λ : ℝ}
    (hη : 0 < η) (hm : (1:ℝ)/4 ≤ m)
    {r f : ℝ × ℝ → ℝ} {rn fn Ωn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r m B) (gn : ∀ n, CornerGeometry c η (rn n) m B)
    (hsmall : Ready141.gtCtAxc2bFlatFactor*(B/m)^3 ≤ 1/2)
    (hs : ∀ n, IsDoubleNullSolution 2 Λ (bncQuadrant c η) (Ωn n) (rn n) (fn n))
    (hf : ContDiffOn ℝ 1 f (bncQuadrant c η))
    (lr : UniformJetLimit 2 (bncQuadrant c η) rn r)
    (lf : UniformJetLimit 1 (bncQuadrant c η) fn f)
    {EM EQ EP : ℝ × ℝ → ℝ}
    (lM : TendstoUniformlyOn
      (fun n p => partialU (bncQuadrant c η) (partialV (bncQuadrant c η) (fn n)) (p.1,c))
      EM atTop (bncQuadrant c η))
    (lQ : TendstoUniformlyOn
      (fun n p => partialV (bncQuadrant c η) (partialV (bncQuadrant c η) (fn n)) (c,p.2))
      EQ atTop (bncQuadrant c η))
    (lP : TendstoUniformlyOn
      (fun n p => partialU (bncQuadrant c η) (partialU (bncQuadrant c η) (fn n)) (p.1,c))
      EP atTop (bncQuadrant c η)) :
    ContDiffOn ℝ 2 f (bncQuadrant c η) ∧ UniformJetLimit 2 (bncQuadrant c η) fn f := by
  let D := bncQuadrant c η
  let S := bncPuncturedQuadrant c η
  have hD := (bnc0904_closed_calculus c hη).1
  have hS := (bnc0904_punctured_calculus c hη).1
  have cfn (n : ℕ) : ContDiffOn ℝ 2 (fn n) D := (hs n).2.2.2.2.1
  have cM (n : ℕ) := (Calc.contDiffOn_partialU hD (Calc.contDiffOn_partialV hD (cfn n))).continuousOn
  have cQ (n : ℕ) := (Calc.contDiffOn_partialV hD (Calc.contDiffOn_partialV hD (cfn n))).continuousOn
  have cP (n : ℕ) := (Calc.contDiffOn_partialU hD (Calc.contDiffOn_partialU hD (cfn n))).continuousOn
  have hleft : MapsTo (fun p : ℝ × ℝ => (p.1,c)) D D := by
    intro p hp
    exact ⟨hp.1,⟨le_rfl,by linarith⟩⟩
  have hright : MapsTo (fun p : ℝ × ℝ => (c,p.2)) D D := by
    intro p hp
    exact ⟨⟨by linarith,le_rfl⟩,hp.2⟩
  have ceM (n : ℕ) : ContinuousOn
      (fun p => partialU D (partialV D (fn n)) (p.1,c)) D :=
    (cM n).comp (by fun_prop) hleft
  have ceQ (n : ℕ) : ContinuousOn
      (fun p => partialV D (partialV D (fn n)) (c,p.2)) D :=
    (cQ n).comp (by fun_prop) hright
  have ceP (n : ℕ) : ContinuousOn
      (fun p => partialU D (partialU D (fn n)) (p.1,c)) D :=
    (cP n).comp (by fun_prop) hleft
  have cEM := lM.continuousOn (Frequently.of_forall ceM)
  have cEQ := lQ.continuousOn (Frequently.of_forall ceQ)
  have cEP := lP.continuousOn (Frequently.of_forall ceP)
  let Mn := fun n => closedBorelField (cM n)
  let eMn := fun n => closedBorelField (ceM n)
  let eQn := fun n => closedBorelField (ceQ n)
  let ePn := fun n => closedBorelField (ceP n)
  obtain ⟨L1n,L2n,L1,L2,cL,vL,_,l1,l2⟩ := bnc0906_lower_borel_sources hη
    (fun n => (gn n).regular.of_le (by norm_num))
    (fun n => (cfn n).of_le (by norm_num)) (gr.regular.of_le (by norm_num)) hf lr lf
  have lr1 : UniformJetLimit 1 D rn r := ⟨lr.1,lr.2.1.1,lr.2.2.1⟩
  have hgrad := BnChainA.bnc09RpLoc_gradient_of_coordinate_limit lr1
  have second (n : ℕ) := bnc0904_second_subset (S := S) sdiff_subset hS hD (cfn n)
  apply bnc0906_scalar_c2_from_actual_rows hη hm gr gn hsmall hgrad cfn lf
      (Mn := Mn) (eMn := eMn) (eQn := eQn) (ePn := ePn)
      (L1n := L1n) (L2n := L2n)
      (eM := closedBorelField cEM) (eQ := closedBorelField cEQ) (eP := closedBorelField cEP)
      (L1 := L1) (L2 := L2)
  · intro n p hp
    have hsS := Model2.isDoubleNullSolution_mono (hs n) (show S ⊆ D from sdiff_subset) hS
    linarith [(hsS.2.2.2.2.2.2 p hp).1]
  · exact fun n => ((cM n).mono sdiff_subset).domRestrict
  · exact fun n => ((ceQ n).mono sdiff_subset).domRestrict
  · exact fun n => ((ceP n).mono sdiff_subset).domRestrict
  · exact fun n => (cL n).1
  · exact fun n => (cL n).2
  · intro n p
    exact (second n (1,0) (0,1) p.property).symm
  · exact fun n p => (vL n p).1
  · exact fun n p => (vL n p).2
  · intro n p hp
    change partialU D (partialV D (fn n)) (p.val.1,c)=
      partialU D (partialV D (fn n)) (characteristicPoint c true p 0)
    simp only [characteristicPoint,ite_true,add_zero]
  · intro n p ht
    have hp : (c,p.val.2) ∈ S := by
      refine ⟨hright p.property.1,?_⟩
      intro he
      have hh := congrArg Prod.snd he
      dsimp at hh
      linarith
    exact (second n (0,1) (0,1) hp).symm
  · intro n p ht
    have hp : (p.val.1,c) ∈ S := by
      refine ⟨hleft p.property.1,?_⟩
      intro he
      have hh := congrArg Prod.fst he
      dsimp at hh
      linarith
    exact (second n (1,0) (1,0) hp).symm
  · exact BnChainA.bnc09RpLoc_closedBorel_field_limit ceM cEM lM
  · exact BnChainA.bnc09RpLoc_closedBorel_field_limit ceQ cEQ lQ
  · exact BnChainA.bnc09RpLoc_closedBorel_field_limit ceP cEP lP
  · exact l1
  · exact l2

end CriticalCollapse.BnChainD
