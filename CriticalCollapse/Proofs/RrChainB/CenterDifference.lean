module

public import CriticalCollapse.Proofs.RrChainB.ThirdCentreJets
public import CriticalCollapse.Proofs.Rrx294.CenterDifference

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set J0c RiEps

/-- Graph node RR-63-DC2-J (RR-63D-C2 §2.2 and Remark 2.2):
the actual scalar difference is C3 on the common domain, and its source
jets cancel through order three. Background and epsilon derivatives keep
their own within-domain conventions. The full general Lemma J is the landed
`J0c.rr63Dc2J0`; the source epsilon trace supplies the scaling here. -/
theorem rr63Dc2J_centreDifference (C E : RegularCentre) {c eps : ℝ}
    (hEa : E.a = C.a) (hEb : E.b = C.b)
    (hrC : ContDiffOn ℝ 3 C.radius C.D) (hfC : ContDiffOn ℝ 3 C.scalar C.D)
    (hrE : ContDiffOn ℝ 3 E.radius E.D) (hfE : ContDiffOn ℝ 3 E.scalar E.D)
    (hC : ∀ s ∈ Icc C.a C.b, C.trace s = -c*Real.log (-s))
    (hE : ∀ s ∈ Icc C.a C.b, E.trace s = -((1-eps)*c)*Real.log (-s)) :
    ContDiffOn ℝ 3 (scalarDifference C.scalar E.scalar eps) (C.D ∩ E.D) ∧
    ∀ s ∈ Icc C.a C.b,
      E.scalar (s,s)-(1-eps)*C.scalar (s,s) = 0 ∧
      partialU E.D E.scalar (s,s)-(1-eps)*partialU C.D C.scalar (s,s) = 0 ∧
      partialV E.D E.scalar (s,s)-(1-eps)*partialV C.D C.scalar (s,s) = 0 ∧
      partialU E.D (partialV E.D E.scalar) (s,s)-
        (1-eps)*partialU C.D (partialV C.D C.scalar) (s,s) = 0 ∧
      partialV E.D (partialV E.D E.scalar) (s,s)-
        (1-eps)*partialV C.D (partialV C.D C.scalar) (s,s) = 0 ∧
      partialU E.D (partialU E.D E.scalar) (s,s)-
        (1-eps)*partialU C.D (partialU C.D C.scalar) (s,s) = 0 ∧
      partialV E.D (partialV E.D (partialV E.D E.scalar)) (s,s)-
        (1-eps)*partialV C.D (partialV C.D (partialV C.D C.scalar)) (s,s) = 0 ∧
      partialU E.D (partialV E.D (partialV E.D E.scalar)) (s,s)-
        (1-eps)*partialU C.D (partialV C.D (partialV C.D C.scalar)) (s,s) = 0 ∧
      partialU E.D (partialU E.D (partialV E.D E.scalar)) (s,s)-
        (1-eps)*partialU C.D (partialU C.D (partialV C.D C.scalar)) (s,s) = 0 ∧
      partialU E.D (partialU E.D (partialU E.D E.scalar)) (s,s)-
        (1-eps)*partialU C.D (partialU C.D (partialU C.D C.scalar)) (s,s) = 0 := by
  constructor
  · exact (hfE.mono inter_subset_right).sub (contDiffOn_const.mul (hfC.mono inter_subset_left))
  intro s hs
  have hsE : s ∈ Icc E.a E.b := by simpa only [hEa,hEb] using hs
  obtain ⟨h0,hU,hV,hUV,hVV,hUU⟩ := Rrx294.rr63Dc2J_centerDifference2 C E hEa hEb hC hE s hs
  have htrace : EqOn E.trace (fun s => (1-eps)*C.trace s) (Icc C.a C.b) := by
    intro s hs
    change E.trace s = (1-eps)*C.trace s
    rw [hE s hs,hC s hs]
    ring
  have h3 : iteratedDerivWithin 3 E.trace (Icc E.a E.b) s =
      (1-eps)*iteratedDerivWithin 3 C.trace (Icc C.a C.b) s := by
    rw [hEa,hEb]
    have H := iteratedDerivWithin_congr (n := 3) htrace hs
    rwa [iteratedDerivWithin_const_mul_field] at H
  obtain ⟨cVVV,cUVV,cUUV,cUUU⟩ := centreThird_jet C hrC hfC hs
  obtain ⟨eVVV,eUVV,eUUV,eUUU⟩ := centreThird_jet E hrE hfE hsE
  refine ⟨h0,hU,hV,hUV,hVV,hUU,?_,?_,?_,?_⟩
  · rw [eVVV,cVVV,h3]; ring
  · rw [eUVV,cUVV,h3]; ring
  · rw [eUUV,cUUV,h3]; ring
  · rw [eUUU,cUUU,h3]; ring

end CriticalCollapse.RrChainB
