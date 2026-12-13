module

public import CriticalCollapse.Proofs.RrChainC.DTJetBounds
public import CriticalCollapse.Proofs.RrChainC.DTUniform
public import CriticalCollapse.Proofs.RrChainC.DTActualJets
public import CriticalCollapse.Proofs.RrChainC.DTLapse
public import CriticalCollapse.Proofs.RrChainC.DTChart

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe DoubleNull RrChainB

/-- Graph node STRIP2-DT (STRIP2-CLOSE §§3.1–3.3, §4.4): all eight
actual data jets obey their quantitative source weights, with one constant
chosen before the cone, epsilon, exponent parameters and point. This
analytic implication takes numerical background bounds; it does not label
fragments of the seven background predecessor conclusions as full inputs.
The derivatives are those of the literal integral-defined outgoing chart. -/
theorem strip2Dt_actualConeBounds {A B K : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {uEnd eps Λ vC VC V0 a m V : ℝ}
      {D : NonCollapsingInteriorData uEnd eps Λ}
      (E : NonCollapsingExteriorData D vC VC V0),
      V ∈ Icc VC V0 → |uEnd| ≤ 1 → |V| ≤ 1 →
      (3/4 : ℝ) ≤ a → 4 ≤ m → 0 ≤ eps → eps ≤ 1 →
      |V|^(m/(a+2)) ≤ K*|uEnd|^((1 : ℝ)/2) →
      Real.exp (-coneLogJacobian E a V) ≤ B →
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
      let RE := fun x => E.radiusEps (uEnd,x)
      let PE := fun x => E.phiEps (uEnd,x)
      let LE := fun x => Real.log (E.OmegaEpsSq (uEnd,x)/
        (2*T^a/(E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)))
      |(delta^[1] RE) V| ≤ C*D0 ∧
      |(delta^[2] RE) V| ≤ C*R2 ∧
      |(delta^[3] RE) V| ≤ C*R3 ∧
      |(delta^[1] PE) V| ≤ C*P1 ∧
      |(delta^[2] PE) V| ≤ C*P2 ∧
      |(delta^[3] PE) V| ≤ C*P3 ∧
      |(delta^[1] LE) V| ≤ C*L1 ∧
      |(delta^[2] LE) V| ≤ C*L2 := by
  obtain ⟨M,hM,hproducts⟩ := strip2Dt_uniformPowerProducts hK
  let N := max 1 M
  have hN : 1 ≤ N := le_max_left _ _
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  refine ⟨10*B^3*N*A^9,by positivity,?_⟩
  intro uEnd eps Λ vC VC V0 a m V D E hV hT1 hW1 ha hm heps heps1 hwidth hj
  dsimp only
  intro hbackground
  obtain ⟨hr,hrv0,hrv1,hr2,hr3,hp,hp2,hp3,hl1,hl2⟩ := hbackground
  have hT : 0 < |uEnd| := abs_pos.mpr D.ha.ne
  have hprod := hproducts hT hT1 (abs_nonneg V) hW1 ha hm hwidth
  dsimp only at hprod
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11⟩ := hprod
  have enlarge {x Q : ℝ} (hQ : 0 ≤ Q) (hx : x ≤ M*Q) : x ≤ N*Q :=
    hx.trans (mul_le_mul_of_nonneg_right (le_max_right 1 M) hQ)
  have products := And.intro (enlarge (by positivity) q1) (And.intro (enlarge (by positivity) q2)
    (And.intro (enlarge (by positivity) q3) (And.intro (enlarge (by positivity) q4)
    (And.intro (enlarge (by positivity) q5) (And.intro (enlarge (by positivity) q6)
    (And.intro (enlarge (by positivity) q7) (And.intro (enlarge (by positivity) q8)
    (And.intro (enlarge (by positivity) q9) (And.intro (enlarge (by positivity) q10)
    (enlarge (by positivity) q11))))))))))
  have hk : |eps*(2-eps)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg heps (by linarith))]
    nlinarith only [sq_nonneg (1-eps)]
  have he : |1-eps| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have bounds := strip2Dt_assembleJetBounds (j := Real.exp (-coneLogJacobian E a V)) hA hN hB hT
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    hr hrv0 hrv1 hr2 hr3 hp hp2 hp3 hl1 hl2 hk
    (by simpa only [abs_of_pos (Real.exp_pos _)] using hj) he products
  obtain ⟨br1,br2,br3,bp1,bp2,bp3,bl1,bl2⟩ := bounds
  obtain ⟨r1,r2,r3,p1,p2,p3⟩ := strip2Dt_actualRadiusScalarJets (a := a) E hV
  obtain ⟨l1,l2⟩ := strip2Dt_actualLapseJets (a := a) E hV
  have hexp (k : ℕ) : Real.exp (-(k : ℝ)*coneLogJacobian E a V) =
      Real.exp (-coneLogJacobian E a V)^k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have htrace := strip2Dt_traceJets E.hVCV0 E.solution.2.1
    (E.solution.2.2.2.1.of_le (by norm_num)) E.cone
  have pTrace := strip2Dt_traceJets E.hVCV0 E.solution.2.1 E.solution.2.2.2.2.1 E.cone
  have hquot : coneRayQuotient E V = E.radius (uEnd,V)*
      (derivWithin (fun x => E.phi (uEnd,x)) (Icc VC V0) V)^2/
      derivWithin (fun x => E.radius (uEnd,x)) (Icc VC V0) V := by
    rw [pTrace.1 hV,htrace.1 hV]
    rfl
  dsimp only at r1 r2 r3 p1 p2 p3 l1 l2
  have he2 : Real.exp (-2*coneLogJacobian E a V) = Real.exp (-coneLogJacobian E a V)^2 := by
    simpa using hexp 2
  have he3 : Real.exp (-3*coneLogJacobian E a V) = Real.exp (-coneLogJacobian E a V)^3 := by
    simpa using hexp 3
  rw [he2] at r2 p2 l2
  rw [he3] at r3 p3
  rw [hquot] at l2
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [(strip2Dt_outgoingJets_eq_hat (a := a) E _ 1) hV]
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,r1] using br1
  · rw [(strip2Dt_outgoingJets_eq_hat (a := a) E _ 2) hV]
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,r2] using br2
  · rw [(strip2Dt_outgoingJets_eq_hat (a := a) E _ 3) hV]
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,r3] using br3
  · rw [(strip2Dt_outgoingJets_eq_hat (a := a) E _ 1) hV]
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,p1] using bp1
  · rw [(strip2Dt_outgoingJets_eq_hat (a := a) E _ 2) hV]
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,p2] using bp2
  · rw [(strip2Dt_outgoingJets_eq_hat (a := a) E _ 3) hV]
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,p3] using bp3
  · rw [(strip2Dt_outgoingJets_eq_hat (a := a) E _ 1) hV]
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,l1] using bl1
  · rw [(strip2Dt_outgoingJets_eq_hat (a := a) E _ 2) hV]
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,l2] using bl2

end CriticalCollapse.RrChainC
