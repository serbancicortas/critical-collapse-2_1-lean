module

public import CriticalCollapse.Proofs.BnChainD.ScalarSecondUpgrade
public import CriticalCollapse.Proofs.BnChainA.ResolventLimit

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology GtCt14 Bnc04b Bnc04c Bnc04d Bnc04e

/-- Graph node BNC09-06: the norm limit
of the ACTUAL (M,Q1,P1) fields reconstructs classical C2 of the
already identified C1 scalar limit on the entire closed quadrant.
The missing corner, both mixed orders and the actual limiting
second derivatives are all derived internally. -/
theorem bnc0906_scalar_c2_of_borel_limit {c η : ℝ} (hη : 0 < η)
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (bncQuadrant c η))
    (hl : UniformJetLimit 1 (bncQuadrant c η) fn f)
    {Zn : ℕ → QuadrantBorel c η × QuadrantBorel c η × QuadrantBorel c η}
    {Z : QuadrantBorel c η × QuadrantBorel c η × QuadrantBorel c η}
    (hZ : Tendsto Zn atTop (𝓝 Z))
    (hM : ∀ n, ∀ p : bncPuncturedQuadrant c η,
      (Zn n).1 p=partialU (bncQuadrant c η) (partialV (bncQuadrant c η) (fn n)) p)
    (hQ : ∀ n, ∀ p : bncPuncturedQuadrant c η,
      (Zn n).2.1 p=partialV (bncQuadrant c η) (partialV (bncQuadrant c η) (fn n)) p)
    (hP : ∀ n, ∀ p : bncPuncturedQuadrant c η,
      (Zn n).2.2 p=partialU (bncQuadrant c η) (partialU (bncQuadrant c η) (fn n)) p) :
    ContDiffOn ℝ 2 f (bncQuadrant c η) ∧ UniformJetLimit 2 (bncQuadrant c η) fn f := by
  have hu := (bnc0904_closed_calculus c hη).1
  have cU := fun n => Calc.contDiffOn_partialU hu (hfn n)
  have cV := fun n => Calc.contDiffOn_partialV hu (hfn n)
  obtain ⟨gM,lM,_,_⟩ := BnChainA.bnc09RpLoc_borel_closed_limit hη
    (fun n => (Calc.contDiffOn_partialU hu (cV n)).continuousOn)
    (fun n p => (hM n p).symm) hZ.fst_nhds
  obtain ⟨gQ,lQ,_,_⟩ := BnChainA.bnc09RpLoc_borel_closed_limit hη
    (fun n => (Calc.contDiffOn_partialV hu (cV n)).continuousOn)
    (fun n p => (hQ n p).symm) hZ.snd_nhds.fst_nhds
  obtain ⟨gP,lP,_,_⟩ := BnChainA.bnc09RpLoc_borel_closed_limit hη
    (fun n => (Calc.contDiffOn_partialU hu (cU n)).continuousOn)
    (fun n p => (hP n p).symm) hZ.snd_nhds.snd_nhds
  have sub : bncPuncturedQuadrant c η ⊆ bncQuadrant c η := sdiff_subset
  exact bnc0906_scalar_c2_including_corner hη hfn hl
    (lP.mono sub).uniformCauchySeqOn (lM.mono sub).uniformCauchySeqOn (lQ.mono sub).uniformCauchySeqOn

end CriticalCollapse.BnChainD
