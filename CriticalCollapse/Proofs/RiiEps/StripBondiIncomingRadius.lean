module

public import CriticalCollapse.Proofs.RiiEps.StripBondiPrescribedRadius
public import CriticalCollapse.Proofs.RiiEps.StripRadiusFromEdges

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2 GammaCe Elem Rrx294

/-- RIIE2-M (L.2686–2689, L.2723–2728), transport reduction on the
source strip. The incoming radius row and prescribed terminal trace
give the positive radius and Bondi Jacobian as part of the proof.
A is fixed before the cone. The characteristic jet and dispersion
rows are the inputs of this analytic reduction. -/
theorem strip_bondi_from_positive_incoming_data (n : ℕ) (hn : 4 ≤ n)
    (L eta : ℝ) (hL : L < 0) (heta : 0 < eta) (A Mdisp : ℝ) (hA : 0 ≤ A) (hEtaSmall : eta < 2-alphaC (b0c n)) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ M > 0,
    ∀ uIn ∈ Ico (-U0) 0,
    ∃ epsStar > 0, epsStar ≤ 1/16 ∧
    ∀ eps V0 : ℝ,
    ∀ (D : NonCollapsingInteriorData (sourceConeCutoff eps) eps L)
      (Edata : NonCollapsingExteriorData D (epsilonSeam (b0c n) L eps)
        (epsilonVSeam n (b0c n) L eps) V0),
    ∀ Omega2 r phi : ℝ × ℝ → ℝ,
    0 < eps → eps ≤ epsStar → 0 ≤ V0 →
    let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    IsDoubleNullSolution 2 L S D.OmegaSq D.radius D.phi →
    HasCenterData S (phiCenterLog (b0c n)) D.OmegaSq D.radius D.phi →
    (∀ V ∈ Icc (epsilonVSeam n (b0c n) L eps) 0, V < 0 →
      Edata.radius (sourceConeCutoff eps,V) = D.radius (Eiib299.chartW n (sourceConeCutoff eps,V))) →
    (∀ V ∈ Icc (epsilonVSeam n (b0c n) L eps) 0, V < 0 →
      Edata.OmegaSq (sourceConeCutoff eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
        D.OmegaSq (Eiib299.chartW n (sourceConeCutoff eps,V))) →
    let gammaB := fun V => Edata.OmegaSq (sourceConeCutoff eps,V)/
      partialV Edata.domain Edata.radius (sourceConeCutoff eps,V)
    let uEnd := sourceConeCutoff eps
    let wEnd := sourceRenormalizedCoordinate n eps gammaB (sourceStripEndpoint n L eps)
    let aE := ((1-eps)*b0c n)^2
    let a := 1-1/(2*(n : ℝ))
    let T := -uEnd
    let Umax := -uIn
    let W := -wEnd
    let VEnd := sourceStripEndpoint n L eps
    let w := sourceRenormalizedCoordinate n eps gammaB
    let J := fun V => (2*|uEnd|^((b0c n)^2)/gammaB V)^(eps*(2-eps))
    let Q := strip uIn uEnd VEnd
    ∀ Oold rold : ℝ × ℝ → ℝ,
    DifferentiableOn ℝ rold Q →
    (∀ V ∈ Icc VEnd 0, rold (uEnd,V) = Edata.radius (uEnd,V)) →
    (∀ V ∈ Icc VEnd 0, Oold (uEnd,V) = Edata.OmegaEpsSq (uEnd,V)) →
    (∀ p ∈ Q, r (p.1,w p.2) = rold p) →
    (∀ p ∈ Q, Omega2 (p.1,w p.2) = Oold p/J p.2) →
    IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) Omega2 r phi →
    let P := strip uIn uEnd wEnd
    (∀ p ∈ Q,
      let d := |p.1|^(aE+2)+|p.2|^((2*(n : ℝ)-1)*(1-eps)^2)
      let g := bondiGamma Q Oold rold
      let R := partialV Q rold
      |(|p.1|^aE/g p)-(|p.1|^aE/gammaApprox L aE uEnd g p)| ≤
        Mdisp*d*|p.1|^(2-alphaC (b0c n)-eta) ∧
      |R p-radiusVApprox L aE uEnd g R p| ≤ Mdisp*d*|p.1|^(2-alphaC (b0c n)-eta)) →
    (∀ u ∈ Icc uIn uEnd,
      |r (u,wEnd)-|u|/2| ≤ A*|u|^(a+2) ∧
      |partialU P r (u,wEnd)+1/2| ≤ A*|u|^(a+1)) →
    (∀ t ∈ Icc 0 W,
      |Real.sqrt (r (uEnd,-t))*partialV (strip uIn uEnd wEnd) phi (uEnd,-t)| ≤
        A*(T^(a+3/2)+t^((n : ℝ)-1))) →
    (∀ U ∈ Icc T Umax,
      |Real.sqrt (r (-U,wEnd))*partialU (strip uIn uEnd wEnd) phi (-U,wEnd)| ≤
        A*U^(-(1/2) : ℝ)) →
    (∀ t ∈ Icc 0 W,
      |partialV (strip uIn uEnd wEnd) (fun p => Real.log (Omega2 p)) (uEnd,-t)| ≤
        A*(T^(a+1)+t^((n : ℝ)-1-n/(a+2)))) →
    (∀ t ∈ Icc 0 W,
      |partialV (strip uIn uEnd wEnd) (partialV (strip uIn uEnd wEnd) phi) (uEnd,-t)| ≤
        A*(T^(2*a+2)+t^((n : ℝ)-2)*T^(-(1/2) : ℝ))) →
    (∀ t ∈ Icc 0 W,
      let D := strip uIn uEnd wEnd
      |partialV D (partialV D (fun q => Real.log (Omega2 q))) (uEnd,-t)| ≤
        A*(T^(2*a+2)+t^((n : ℝ)-2-n/(a+2)))) →
    (∀ t ∈ Icc 0 W,
      let D := strip uIn uEnd wEnd
      |partialV D (partialV D (partialV D phi)) (uEnd,-t)| ≤
        A*(T^(3*a+3)+t^((n : ℝ)-3)*T^(-(1/2):ℝ)+t^((n : ℝ)-2-n/(a+2))*T^(a+1))) →
    let D := strip uIn uEnd wEnd
    let inv := Function.invFunOn (bondiMap r) D
    let Phi := phi ∘ inv
    let gamma := bondiGamma D Omega2 r ∘ inv
    let bar := bondiGammabar D r ∘ inv
    let N := partialU D phi ∘ inv
    ∀ p ∈ D, let J := fixedUSlice (bondiMap r '' D) p.1
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDerivWithin j (fun rho => gamma (p.1,rho)) J (r p)| ≤
          M*(|p.1|^(-2-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDerivWithin j (fun rho => bar (p.1,rho)) J (r p)| ≤
          M*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
      |bar (p.1,r p)| ≤ M ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDerivWithin j (fun rho => Phi (p.1,rho)) J (r p)| ≤
          M*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDerivWithin j (fun rho => N (p.1,rho)) J (r p)| ≤
          M*(|p.1|^(-1-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
      |N (p.1,r p)| ≤ M*|p.1|^(-(1 : ℝ)) := by
  obtain ⟨UR,hUR,hUR1,hpositive⟩ := strip_radius_lower_from_incoming_estimate A hA
  obtain ⟨UB,hUB,hUB1,M,hM,HB⟩ :=
    strip_bondi_from_prescribed_radius n hn L eta hL heta A Mdisp hA hEtaSmall
  let U0 := min UR UB
  refine ⟨U0,lt_min hUR hUB,(min_le_left _ _).trans hUR1,M,hM,?_⟩
  intro uIn huIn
  have huB : uIn ∈ Ico (-UB) 0 :=
    ⟨(neg_le_neg (min_le_right UR UB)).trans huIn.1, huIn.2⟩
  have huR : |uIn| ≤ UR := by
    rw [abs_of_neg huIn.2]
    exact (neg_le_neg huIn.1).trans ((neg_neg U0).le.trans (min_le_left _ _))
  obtain ⟨Ebase,hEbase,hE16,H⟩ := HB uIn huB
  let Ecut := Real.log 2/(|Real.log (-uIn)|+1)
  obtain ⟨hEcut,hcut⟩ := source_cutoff_after_cone huIn.2
  refine ⟨min Ebase Ecut,lt_min hEbase hEcut,(min_le_left _ _).trans hE16,?_⟩
  intro eps V0 D E O r phi he heStar hV0 S hsol hcenter hdR hdO
    gammaB uEnd wEnd aE a T Umax W VEnd w J Q Oold rold hrold hR0 hO0 hR hO hnew P hdisp hN
  have heBase := heStar.trans (min_le_left Ebase Ecut)
  have huEnd : uIn ≤ uEnd := (hcut eps he (heStar.trans (min_le_right Ebase Ecut))).1.le
  have htrace (V : ℝ) (hV : V ∈ Icc VEnd 0) :
      r (uEnd,w V) = E.radius (uEnd,V) :=
    (hR (uEnd,V) ⟨⟨huEnd,le_rfl⟩,hV⟩).trans (hR0 V hV)
  have hedge := strip_prescribed_outgoing_radius_pos n he huEnd hV0 D E r
    (hnew.2.2.2.1.differentiableOn (by norm_num)) htrace
  have ha : 0 ≤ a := by
    change 0 ≤ 1-1/(2*(n : ℝ))
    rw [← b0Par_c_sq n hn]
    positivity
  have hr (p : ℝ × ℝ) (hp : p ∈ P) : 0 ≤ r p :=
    (by positivity : 0 ≤ |p.1|/4).trans
      (hpositive ha huR (uEps_neg he) hL hnew (fun u hu => (hN u hu).1) hedge p hp).1
  exact H eps V0 D E O r phi he heBase hV0 hsol hcenter hdR hdO Oold rold
    hrold hR0 hO0 hR hO hnew hr hdisp hN

end CriticalCollapse.RiiEps
