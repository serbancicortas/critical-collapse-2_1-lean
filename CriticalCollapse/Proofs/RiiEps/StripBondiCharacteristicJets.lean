module

public import CriticalCollapse.Proofs.RiiEps.StripBondiIncomingRadius
public import CriticalCollapse.Proofs.RiiEps.StripOutgoingWeightedTransfer

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2 GammaCe Elem Rrx294

/-- RIIE2-M (L.2686–2689, L.2723–2728), local transport assembly.
Use the weighted jets of the prescribed outgoing scalar and lapse on
the source interval. The closed-strip terminal derivatives are derived
from the matching traces, including at the seam and the corner.
`A` is fixed before the cone and its epsilon cutoff. -/
theorem strip_bondi_from_prescribed_characteristic_jets (n : ℕ) (hn : 4 ≤ n)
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
    (∀ U ∈ Icc T Umax,
      |Real.sqrt (r (-U,wEnd))*partialU (strip uIn uEnd wEnd) phi (-U,wEnd)| ≤
        A*U^(-(1/2) : ℝ)) →
    let I := Icc (epsilonVSeam n (b0c n) L eps) V0
    let out := RrChainC.outgoingDerivative eps ((b0c n)^2) |uEnd| gammaB I
    let F := fun V => Edata.phiEps (uEnd,V)
    let G := fun V => Real.log (Edata.OmegaEpsSq (uEnd,V)/J V)
    (∀ V ∈ Icc VEnd 0, phi (uEnd,w V) = F V) →
    (∀ V ∈ Icc VEnd 0, let t := |w V|
      |Real.sqrt (Edata.radiusEps (uEnd,V))*out F V| ≤ A*(T^(a+3/2)+t^((n : ℝ)-1)) ∧
      |out G V| ≤ A*(T^(a+1)+t^((n : ℝ)-1-(n : ℝ)/(a+2))) ∧
      |(out^[2] F) V| ≤ A*(T^(2*a+2)+t^((n : ℝ)-2)*T^(-(1/2):ℝ)) ∧
      |(out^[2] G) V| ≤ A*(T^(2*a+2)+t^((n : ℝ)-2-(n : ℝ)/(a+2))) ∧
      |(out^[3] F) V| ≤ A*(T^(3*a+3)+t^((n : ℝ)-3)*T^(-(1/2):ℝ)+
        t^((n : ℝ)-2-(n : ℝ)/(a+2))*T^(a+1))) →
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
  obtain ⟨U0,hU0,hU01,M,hM,H⟩ :=
    strip_bondi_from_positive_incoming_data n hn L eta hL heta A Mdisp hA hEtaSmall
  refine ⟨U0,hU0,hU01,M,hM,?_⟩
  intro uIn huIn
  obtain ⟨Ebase,hEbase,hE16,hestimate⟩ := H uIn huIn
  let Ecut := Real.log 2/(|Real.log (-uIn)|+1)
  obtain ⟨hEcut,hcut⟩ := source_cutoff_after_cone huIn.2
  refine ⟨min Ebase Ecut,lt_min hEbase hEcut,(min_le_left _ _).trans hE16,?_⟩
  intro eps V0 D E O r phi he heStar hV0 S hsol hcenter hdR hdO
    gammaB uEnd wEnd aE a T Umax VEnd w J Q Oold rold hrold hR0 hO0 hR hO
    hnew P hdisp hN hNu I out F G hPhi hData
  have heBase := heStar.trans (min_le_left Ebase Ecut)
  have huEnd : uIn ≤ uEnd := (hcut eps he (heStar.trans (min_le_right Ebase Ecut))).1.le
  have hEnd : epsilonVSeam n (b0c n) L eps = VEnd := by
    simp only [VEnd,epsilonVSeam,epsilonSeam,Eps290.vCurveEps_eq_vCurve,
      NCData.cEps,sourceStripEndpoint,sourceConeCutoff,uEps]
  have hVC := (RrChainA.rrP_actualVSeamUnit D E he).1
  have ha : (b0c n)^2 = a := b0Par_c_sq n hn
  have hT : |uEnd| = T := abs_of_neg (uEps_neg he)
  have hrTrace (V : ℝ) (hV : V ∈ Icc VEnd 0) :
      r (uEnd,w V) = E.radiusEps (uEnd,V) := by
    rw [hR (uEnd,V) ⟨⟨huEnd,le_rfl⟩,hV⟩, hR0 V hV]
    exact (E.radius_data V ⟨hEnd.trans_le hV.1,hV.2.trans hV0⟩).symm
  have hOTrace (V : ℝ) (hV : V ∈ Icc VEnd 0) :
      O (uEnd,w V) = E.OmegaEpsSq (uEnd,V)/J V := by
    rw [hO (uEnd,V) ⟨⟨huEnd,le_rfl⟩,hV⟩,hO0 V hV]
  have hwEq (V : ℝ) :
      tildeV eps ((b0c n)^2) |uEnd|
        (fun V => E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)) V = w V := rfl
  have hterminal :=
    strip_weighted_terminal_bounds (a := (b0c n)^2) (m := (n : ℝ)) (A := A)
      huEnd hVC hV0 E
  have hterminal' :=
    hterminal O r phi (by simpa only [hEnd, hwEq] using hnew)
      (by simpa only [hEnd, hwEq] using hrTrace)
      (by simpa only [hEnd, hwEq] using hPhi)
      (by simpa only [hEnd, hwEq] using hOTrace)
      (by simpa only [out, I, hEnd, hwEq, ← ha, ← hT] using hData)
  simp only [hEnd, hwEq] at hterminal'
  have hcoord (t : ℝ) (ht : t ∈ Icc 0 (-wEnd)) : -t ∈ Icc wEnd 0 :=
    ⟨by simpa only [neg_neg] using neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩
  have hjets (t : ℝ) (ht : t ∈ Icc 0 (-wEnd)) := hterminal' (-t) (hcoord t ht)
  have hAbs (t : ℝ) (ht : t ∈ Icc 0 (-wEnd)) : |-t| = t :=
    (abs_neg t).trans (abs_of_nonneg ht.1)
  exact hestimate eps V0 D E O r phi he heBase hV0 hsol hcenter hdR hdO Oold rold
    hrold hR0 hO0 hR hO hnew hdisp hN
    (fun t ht => by simpa only [ha, hT, (hAbs t ht)] using (hjets t ht).1)
    hNu
    (fun t ht => by simpa only [ha, hT, (hAbs t ht)] using (hjets t ht).2.1)
    (fun t ht => by simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,
      ha, hT, (hAbs t ht)] using (hjets t ht).2.2.1)
    (fun t ht => by simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,
      ha, hT, (hAbs t ht)] using (hjets t ht).2.2.2.1)
    (fun t ht => by simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,
      ha, hT, (hAbs t ht)] using (hjets t ht).2.2.2.2)

end CriticalCollapse.RiiEps
