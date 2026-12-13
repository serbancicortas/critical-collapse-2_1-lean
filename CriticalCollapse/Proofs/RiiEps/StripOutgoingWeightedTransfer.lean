module

public import CriticalCollapse.Proofs.RiiEps.StripOutgoingJets

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set GammaCe

/-- Graph node RIIE2-M (STRIP2-CLOSE §3–4): the five prescribed
scalar and lapse estimates in the weighted outgoing derivative
transfer to the frozen strip partials at every terminal-cone
point, including both endpoints. The standing data coefficient
is preserved. -/
theorem strip_weighted_terminal_bounds {L uIn uEnd eps vC VC V0 a m A : ℝ}
    (hu : uIn ≤ uEnd) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    {D : NonCollapsingInteriorData uEnd eps L}
    (E : NonCollapsingExteriorData D vC VC V0) :
    let I := Icc VC V0
    let gamma := fun V => E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)
    let jac := fun V => (2*|uEnd|^a/gamma V)^(eps*(2-eps))
    let w := Rrx294.tildeV eps a |uEnd| gamma
    let Q := strip uIn uEnd (w VC)
    let out := RrChainC.outgoingDerivative eps a |uEnd| gamma I
    let T := |uEnd|
    let F := fun V => E.phiEps (uEnd,V)
    let G := fun V => Real.log (E.OmegaEpsSq (uEnd,V)/jac V)
    ∀ O r phi : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 L Q O r phi →
    (∀ V ∈ Icc VC 0, r (uEnd,w V) = E.radiusEps (uEnd,V)) →
    (∀ V ∈ Icc VC 0, phi (uEnd,w V) = F V) →
    (∀ V ∈ Icc VC 0, O (uEnd,w V) = E.OmegaEpsSq (uEnd,V)/jac V) →
    (∀ V ∈ Icc VC 0, let t := |w V|
      |Real.sqrt (E.radiusEps (uEnd,V))*out F V| ≤ A*(T^(a+3/2)+t^(m-1)) ∧
      |out G V| ≤ A*(T^(a+1)+t^(m-1-m/(a+2))) ∧
      |(out^[2] F) V| ≤ A*(T^(2*a+2)+t^(m-2)*T^(-(1/2):ℝ)) ∧
      |(out^[2] G) V| ≤ A*(T^(2*a+2)+t^(m-2-m/(a+2))) ∧
      |(out^[3] F) V| ≤ A*(T^(3*a+3)+t^(m-3)*T^(-(1/2):ℝ)+
        t^(m-2-m/(a+2))*T^(a+1))) →
    ∀ z ∈ Icc (w VC) 0, let t := |z|
      let logO := fun p => Real.log (O p)
      |Real.sqrt (r (uEnd,z))*partialV Q phi (uEnd,z)| ≤ A*(T^(a+3/2)+t^(m-1)) ∧
      |partialV Q logO (uEnd,z)| ≤ A*(T^(a+1)+t^(m-1-m/(a+2))) ∧
      |((partialV Q)^[2] phi) (uEnd,z)| ≤ A*(T^(2*a+2)+t^(m-2)*T^(-(1/2):ℝ)) ∧
      |((partialV Q)^[2] logO) (uEnd,z)| ≤ A*(T^(2*a+2)+t^(m-2-m/(a+2))) ∧
      |((partialV Q)^[3] phi) (uEnd,z)| ≤ A*(T^(3*a+3)+t^(m-3)*T^(-(1/2):ℝ)+
        t^(m-2-m/(a+2))*T^(a+1)) := by
  intro I gamma jac w Q out T F G O r phi hsol hR hP hO hData z hz
  have hsub : Icc VC 0 ⊆ I := Icc_subset_Icc le_rfl hV0
  obtain ⟨hmono,_⟩ := RrChainC.renormalizedCoordinate_strictMono (a := a) E hVC.le hV0
  have hcont : ContinuousOn w (Icc VC 0) := by
    intro x hx
    exact ((RrChainC.renormalizedCoordinate (a := a) E hVC.le hV0
      (hsub hx)).2.2.2.2.continuousWithinAt).mono hsub
  have hzero : w 0 = 0 := by simp [w,Rrx294.tildeV]
  have hImage : w '' Icc VC 0 = Icc (w VC) 0 := by
    calc
      w '' Icc VC 0 = Icc (w VC) (w 0) :=
        hcont.image_Icc_of_monotoneOn hVC.le (hmono.monotoneOn.mono hsub)
      _ = Icc (w VC) 0 := congrArg (Icc (w VC)) hzero
  obtain ⟨V,hV,rfl⟩ : z ∈ w '' Icc VC 0 := by rwa [hImage]
  obtain ⟨hphi,hlog⟩ := strip_prescribed_outgoing_jets (a := a) hu hVC hV0
    E O r phi hsol hR hP hO V hV
  have hphi1 := (hphi 1 (by decide)).2
  have hlog1 := hlog 1 (by decide)
  change partialV Q phi (uEnd,w V) = out F V at hphi1
  change partialV Q (fun p => Real.log (O p)) (uEnd,w V) = out G V at hlog1
  dsimp only
  rw [hR V hV,hphi1,hlog1,(hphi 2 (by decide)).2,hlog 2 (by decide),(hphi 3 (by decide)).2]
  exact hData V hV

end CriticalCollapse.RiiEps
