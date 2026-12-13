module

public import CriticalCollapse.Proofs.RiiEps.EdgeErrors
public import CriticalCollapse.Proofs.RrChainD.GChartSolution
public import CriticalCollapse.Proofs.RrChainD.GIncomingTrace

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set DoubleNull GammaCe Rrx294 RrChainC RrChainD

/-- RIIE2-M and STRIP2-G (L.2686 and L.2723–2728). Rechart the
physical solution itself, using the outgoing cone to fix the chart.
The incoming partials of radius and scalar are preserved along each
horizontal characteristic, including its endpoints. -/
theorem strip_physical_solution_chart {uIn uEnd eps L vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps L}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hu : uIn < uEnd) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    {O r phi : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 L (strip uIn uEnd VC) O r phi) :
    let Q := strip uIn uEnd VC
    let gamma := fun V => E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)
    let J := fun V => (2*|uEnd|^a/gamma V)^(eps*(2-eps))
    let w := tildeV eps a |uEnd| gamma
    let wi := Function.invFunOn w (Icc VC 0)
    let P := strip uIn uEnd (w VC)
    let Onew := fun p : ℝ × ℝ => O (p.1,wi p.2) * Real.exp (-coneLogJacobian E a (wi p.2))
    let rnew := fun p : ℝ × ℝ => r (p.1,wi p.2)
    let phinew := fun p : ℝ × ℝ => phi (p.1,wi p.2)
    IsDoubleNullSolution 3 L P Onew rnew phinew ∧
    (∀ p ∈ Q, Onew (p.1,w p.2) = O p/J p.2 ∧
      rnew (p.1,w p.2) = r p ∧ phinew (p.1,w p.2) = phi p ∧
      partialU P rnew (p.1,w p.2) = partialU Q r p ∧
      partialU P phinew (p.1,w p.2) = partialU Q phi p) := by
  intro Q gamma J w wi P Onew rnew phinew
  have hstrip (b : ℝ) : strip uIn uEnd b = strip2 uIn uEnd b := by
    ext p
    exact ⟨fun hp => ⟨hp.1.1,hp.1.2,hp.2⟩,fun hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩⟩
  have hsol' : IsDoubleNullSolution 3 L (strip2 uIn uEnd VC) O r phi :=
    hstrip VC ▸ hsol
  have hnew : IsDoubleNullSolution 3 L P Onew rnew phinew := by
    change IsDoubleNullSolution 3 L (strip uIn uEnd (w VC)) Onew rnew phinew
    rw [hstrip]
    exact (strip2G_sourceChartSolution (a := a) E hu hVC hV0 hsol').1
  have hd : IsIncrDiffeoOn 4 w wi (Icc VC 0) (Icc (w VC) 0) :=
    strip2G_actualChartC4 (a := a) E hVC hV0
  have hJ (V : ℝ) (hV : V ∈ Icc VC 0) : 0 < J V := by
    have hV' : V ∈ Icc VC V0 := ⟨hV.1,hV.2.trans hV0⟩
    exact Real.rpow_pos_of_pos
      (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _))
        (div_pos (E.solution.2.2.2.2.2.1 _ (E.cone V hV')) (E.dRadius_pos V hV'))) _
  refine ⟨hnew,?_⟩
  intro p hp
  have hO : Onew (p.1,w p.2) = O p/J p.2 := by
    dsimp only [Onew]
    rw [hd.leftInvOn hp.2,Real.exp_neg]
    change O p * (Real.exp (Real.log (J p.2)))⁻¹ = O p/J p.2
    rw [Real.exp_log (hJ _ hp.2),div_eq_mul_inv]
  have transfer (f : ℝ × ℝ → ℝ) (hf : DifferentiableOn ℝ f Q)
      (hfnew : DifferentiableOn ℝ (fun q : ℝ × ℝ => f (q.1,wi q.2)) P) :
      partialU P (fun q => f (q.1,wi q.2)) (p.1,w p.2) = partialU Q f p := by
    have hmem (u : ℝ) (hu' : u ∈ Icc uIn uEnd) : (u,w p.2) ∈ P :=
      ⟨hu',hd.mapsTo hp.2⟩
    have hmemQ (u : ℝ) (hu' : u ∈ Icc uIn uEnd) : (u,p.2) ∈ Q :=
      ⟨hu',hp.2⟩
    rcases p with ⟨u,V⟩
    exact strip2G_horizontalTracePartialU (uniqueDiffOn_Icc hu) hp.1 hmem hmemQ
      (hfnew _ (hmem _ hp.1)) (hf _ hp)
      (fun x _ => congrArg (fun z => f (x,z)) (hd.leftInvOn hp.2))
  exact ⟨hO,congrArg (fun V => r (p.1,V)) (hd.leftInvOn hp.2),
    congrArg (fun V => phi (p.1,V)) (hd.leftInvOn hp.2),
    transfer r (hsol.2.2.2.1.differentiableOn (by norm_num))
      (hnew.2.2.2.1.differentiableOn (by norm_num)),
    transfer phi (hsol.2.2.2.2.1.differentiableOn (by norm_num))
      (hnew.2.2.2.2.1.differentiableOn (by norm_num))⟩

end CriticalCollapse.RiiEps
