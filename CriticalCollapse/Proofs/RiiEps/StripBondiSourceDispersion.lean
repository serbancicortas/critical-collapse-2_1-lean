module

public import CriticalCollapse.Proofs.RiiEps.StripBondiLogBootstrap
public import CriticalCollapse.Proofs.RiiEps.StripSourceDispersion

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2 GammaCe Elem Rrx294

/-- Graph node RIIE2-M (STRIP2-CLOSE §§2.3–4): compose the
source-coordinate dispersion transfer with the Bondi transport.
The approximate comparisons and both log bounds are derived from
the characteristic traces and the original dispersion inequalities.
The incoming and outgoing trace estimates remain local inputs. -/
theorem strip_bondi_from_source_dispersion (n : ℕ) (hn : 4 ≤ n)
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
    (∀ p ∈ P, 0 < partialV P r p) →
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
  obtain ⟨UA,hUA,hUA1,B,hB,happrox⟩ := strip_source_approximate_weights n hn L hL
  obtain ⟨UL,hUL,_,hlog⟩ :=
    strip_source_log_bounds_from_dispersion n hn L eta Mdisp hL hEtaSmall
  obtain ⟨UB,hUB,hUB1,M,hM,hbondi⟩ :=
    strip_bondi_from_log_bootstrap n hn L eta hL heta A B hA hB
  let U0 := min UB (min UA UL)
  have hUB' : U0 ≤ UB := min_le_left _ _
  have hUA' : U0 ≤ UA := (min_le_right _ _).trans (min_le_left _ _)
  have hUL' : U0 ≤ UL := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨U0,lt_min hUB (lt_min hUA hUL),hUB'.trans hUB1,M,hM,?_⟩
  intro uIn huIn
  have carrier (U : ℝ) (hU : U0 ≤ U) : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg hU).trans huIn.1,huIn.2⟩
  obtain ⟨epsBase,hBase,hBase16,hestimate⟩ := hbondi uIn (carrier UB hUB')
  let Ecut := Real.log 2/(|Real.log (-uIn)|+1)
  obtain ⟨hEcut,hcut⟩ := source_cutoff_after_cone huIn.2
  refine ⟨min epsBase Ecut,lt_min hBase hEcut,(min_le_left _ _).trans hBase16,?_⟩
  intro eps V0 D E O r phi he heStar hV0 S hsol hcenter hdR hdO
    gammaB uEnd wEnd aE a T Umax W VEnd w J Q Oold rold hrold hR0 hO0 hR hO hnew
    P hRv hdisp hN0 hDT hN hDTL hDTP hDTL2 hDT3
  have heBase : eps ≤ epsBase := heStar.trans (min_le_left _ _)
  have he16 := heBase.trans hBase16
  have huEnd : uIn ≤ uEnd := (hcut eps he (heStar.trans (min_le_right _ _))).1.le
  have hrnew : DifferentiableOn ℝ r P :=
    hnew.2.2.2.1.differentiableOn (by norm_num)
  have hredge (V : ℝ) (hV : V ∈ Icc VEnd 0) :
      r (uEnd,w V) = E.radius (uEnd,V) :=
    (hR (uEnd,V) ⟨⟨huEnd,le_rfl⟩,hV⟩).trans (hR0 V hV)
  have hoedge (V : ℝ) (hV : V ∈ Icc VEnd 0) :
      O (uEnd,w V) = E.OmegaEpsSq (uEnd,V)/J V := by
    rw [hO (uEnd,V) ⟨⟨huEnd,le_rfl⟩,hV⟩,hO0 V hV]
  have hApprox :=
    happrox uIn (carrier UA hUA') eps V0 he he16 huEnd hV0 D E
      hsol hcenter hdR hdO O r hrnew hredge hoedge
  have hLog :=
    hlog uIn (carrier UL hUL') eps V0 he he16 huEnd hV0 D E
      hsol hcenter hdR hdO Oold rold O r hrold hrnew hR0 hO0 hR hO hdisp
  exact hestimate eps V0 D E O r phi he heBase hV0 hsol hcenter hdR hdO hnew hRv
    hApprox (fun p hp => (hLog p hp).1) (fun p hp => (hLog p hp).2)
    hN0 hDT hN hDTL hDTP hDTL2 hDT3

end CriticalCollapse.RiiEps
