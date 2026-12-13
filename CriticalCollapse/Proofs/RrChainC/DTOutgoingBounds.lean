module

public import CriticalCollapse.Proofs.RrChainC.DTActualBounds
public import CriticalCollapse.Proofs.RrChainC.DTWeightTransfer

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe DoubleNull RrChainB

/-- Graph node STRIP2-DT (STRIP2-CLOSE §§3.1–3.3, §4.4): quantitative
bounds for all eight actual jets in the literal w coordinate and w weights,
with one constant chosen before epsilon and the cone. The numerical
background inputs are analytic-helper inputs, rather than fragments named
after full predecessor nodes. No isolated logarithmic-gamma bound is used. -/
theorem strip2Dt_actualOutgoingBounds {A B K m : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hK : 1 ≤ K) (hm : 4 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {uEnd eps Λ vC VC V0 a V : ℝ}
      {D : NonCollapsingInteriorData uEnd eps Λ}
      (E : NonCollapsingExteriorData D vC VC V0),
      V ∈ Icc VC V0 → |uEnd| ≤ 1 → |V| ≤ 1 →
      (3/4 : ℝ) ≤ a → 0 ≤ eps → eps ≤ 1 →
      |V|^(m/(a+2)) ≤ K*|uEnd|^((1 : ℝ)/2) →
      Real.exp (-coneLogJacobian E a V) ≤ B →
      |V| ≤ B*|Rrx294.tildeV eps a |uEnd|
        (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)) V| →
      let S := Icc VC V0
      let T := |uEnd|
      let W := |V|
      let R := fun x => E.radius (uEnd,x)
      let P := fun x => E.phi (uEnd,x)
      let L := fun x => Real.log (E.OmegaSq (uEnd,x))
      let D0 := T^(a+2)+W^(2*m-1)
      let P1 := T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)
      let R2 := T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)
      let P2 := T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)
      let R3 := T^(3*a+4)+T^(a+2)*W^(m-2-m/(a+2))+W^(2*m-3)
      let P3 := T^(3*a+3)+W^(m-3)*T^(-(1 : ℝ)/2)+W^(m-2-m/(a+2))*T^(a+1)
      let L1 := T^(a+1)+W^(m-1-m/(a+2))
      let L2 := T^(2*a+2)+W^(m-2-m/(a+2))
      (|R V| ≤ A*T ∧
        D0/A ≤ derivWithin R S V ∧ derivWithin R S V ≤ A*D0 ∧
        |derivWithin (derivWithin R S) S V| ≤ A*R2 ∧
        |derivWithin (derivWithin (derivWithin R S) S) S V| ≤ A*R3 ∧
        |derivWithin P S V| ≤ A*P1 ∧
        |derivWithin (derivWithin P S) S V| ≤ A*P2 ∧
        |derivWithin (derivWithin (derivWithin P S) S) S V| ≤ A*P3 ∧
        |derivWithin L S V| ≤ A*L1 ∧
        |derivWithin (derivWithin L S) S V| ≤ A*L2) →
      let delta := outgoingDerivative eps a T
        (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)) S
      let Ww := |Rrx294.tildeV eps a T
        (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)) V|
      let RE := fun x => E.radiusEps (uEnd,x)
      let PE := fun x => E.phiEps (uEnd,x)
      let LE := fun x => Real.log (E.OmegaEpsSq (uEnd,x)/
        (2*T^a/(E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)))
      |(delta^[1] RE) V| ≤ C*(T^(a+2)+Ww^(2*m-1)) ∧
      |(delta^[2] RE) V| ≤ C*(T^(2*a+3)+T^(a+2)*Ww^(m-1-m/(a+2))+Ww^(2*m-2)) ∧
      |(delta^[3] RE) V| ≤ C*(T^(3*a+4)+T^(a+2)*Ww^(m-2-m/(a+2))+Ww^(2*m-3)) ∧
      |(delta^[1] PE) V| ≤ C*(T^(a+1)+Ww^(m-1)*T^(-(1 : ℝ)/2)) ∧
      |(delta^[2] PE) V| ≤ C*(T^(2*a+2)+Ww^(m-2)*T^(-(1 : ℝ)/2)) ∧
      |(delta^[3] PE) V| ≤ C*(T^(3*a+3)+Ww^(m-3)*T^(-(1 : ℝ)/2)+Ww^(m-2-m/(a+2))*T^(a+1)) ∧
      |(delta^[1] LE) V| ≤ C*(T^(a+1)+Ww^(m-1-m/(a+2))) ∧
      |(delta^[2] LE) V| ≤ C*(T^(2*a+2)+Ww^(m-2-m/(a+2))) := by
  obtain ⟨C,hC,hcore⟩ := strip2Dt_actualConeBounds hA hB hK
  have hB0 : 0 < B := by linarith only [hB]
  refine ⟨C*B^(2*m),by positivity,?_⟩
  intro uEnd eps Λ vC VC V0 a V D E hV hT1 hW1 ha heps heps1 hwidth hj hcoord
  dsimp only
  intro hbackground
  have bounds := hcore E hV hT1 hW1 ha hm heps heps1 hwidth hj hbackground
  have weights := strip2Dt_weightTransfer hB (abs_nonneg uEnd) (abs_nonneg V)
    (abs_nonneg (Rrx294.tildeV eps a |uEnd|
      (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)) V)) ha hm hcoord
  dsimp only at bounds weights
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩ := bounds
  obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8⟩ := weights
  have transfer {x y z : ℝ} (hx : |x| ≤ C*y) (hy : y ≤ B^(2*m)*z) :
      |x| ≤ C*B^(2*m)*z := by
    calc
      _ ≤ C*y := hx
      _ ≤ C*(B^(2*m)*z) := mul_le_mul_of_nonneg_left hy hC.le
      _ = _ := by ring
  exact ⟨transfer b1 w1,transfer b2 w3,transfer b3 w5,
    transfer b4 w2,transfer b5 w4,transfer b6 w6,transfer b7 w7,transfer b8 w8⟩

end CriticalCollapse.RrChainC
