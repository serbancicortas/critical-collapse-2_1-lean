module

public import CriticalCollapse.Proofs.RrChainD.JConeData
public import CriticalCollapse.Proofs.RrChainD.JDataUniform
public import CriticalCollapse.Proofs.RrChainD.JDataMonomials

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe RrChainB RrChainC Rrx294

/-- Analytic source-data estimate supporting STRIP2-J (STRIP2-CLOSE
section 5.2, L.2690): the actual Definition 6.1 lapse datum satisfies
the sharp-loss bound directly from the raw background rows and the
standing inverse-Jacobian comparison. All five quotient products are
proved internally. The cutoff and coefficient precede the cone,
epsilon, fields and point. This helper does not assert the remaining
whole-cone background estimates or the strip-chart identification. -/
theorem strip2J_actualThirdLapseBound {A B K a m : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hK : 1 ≤ K)
    (ha : (3/4 : ℝ) ≤ a) (hm : 4 ≤ m) :
    ∃ R > 0, R ≤ 1 ∧ ∀ {uEnd eps Λ vC VC V0 V : ℝ}
      {D : NonCollapsingInteriorData uEnd eps Λ}
      (E : NonCollapsingExteriorData D vC VC V0),
      V ∈ Icc VC V0 → |uEnd| ≤ R → |V| ≤ 1 →
      0 ≤ eps → eps ≤ 1 → |V| ≤ K*|uEnd|^((a+2)/(2*m)) →
      Real.exp (-coneLogJacobian E a V) ≤ B →
      let S := Icc VC V0
      let T := |uEnd|
      let W := |V|
      let L := fun x => Real.log (E.OmegaSq (uEnd,x))
      let D0 := T^(a+2)+W^(2*m-1)
      let P1 := T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)
      let P2 := T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)
      let R2 := T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)
      let L1 := T^(a+1)+W^(m-1-m/(a+2))
      let L2 := T^(2*a+2)+W^(m-2-m/(a+2))
      let L3 := T^(3*a+3)+W^(m-2-m/(a+2))+W^(m-3)*T^(-(1 : ℝ)/2)
      (|E.radius (uEnd,V)| ≤ A*T ∧
        D0/A ≤ partialV E.domain E.radius (uEnd,V) ∧
        |partialV E.domain (partialV E.domain E.radius) (uEnd,V)| ≤ A*R2 ∧
        |partialV E.domain E.phi (uEnd,V)| ≤ A*P1 ∧
        |partialV E.domain (partialV E.domain E.phi) (uEnd,V)| ≤ A*P2 ∧
        |derivWithin L S V| ≤ A*L1 ∧
        |derivWithin (derivWithin L S) S V| ≤ A*L2 ∧
        |derivWithin (derivWithin (derivWithin L S) S) S V| ≤ A*L3) →
      let H := coneLogJacobian E a
      let LE := fun x => Real.log (E.OmegaEpsSq (uEnd,x)/
        (2*T^a/(E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)))
      |hatDerivative H S (hatDerivative H S (hatDerivative H S LE)) V| ≤
        240*B^3*A^9*T^(-(1/(4*m-2)))*L3 := by
  obtain ⟨R,hR,hR1,HP⟩ := strip2J_uniformDataPowerProducts hK ha hm
  refine ⟨R,hR,hR1,?_⟩
  intro uEnd eps Λ vC VC V0 V D E hV hTR hW1 he0 he1 hwidth hJac
  dsimp only
  intro hbackground
  obtain ⟨hr,hrv,hr2,hp,hp2,hl1,hl2,hl3⟩ := hbackground
  have hT : 0 < |uEnd| := abs_pos.mpr D.ha.ne
  have hT1 : |uEnd| ≤ 1 := hTR.trans hR1
  have hproducts := HP |uEnd| |V| hT hTR (abs_nonneg V) hW1 hwidth
  have hD : 0 < |uEnd|^(a+2)+|V|^(2*m-1) := by positivity
  have products := strip2J_boundedDataProducts hA hT hD
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hr hrv hr2 hp hp2 hl1 hl2 hproducts
  have hloss : 1 ≤ |uEnd|^(-(1/(4*m-2))) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT1
      (neg_nonpos.mpr (le_of_lt (one_div_pos.mpr (by linarith only [hm]))))
  have hbase : 0 ≤ |uEnd|^(3*a+3)+|V|^(m-2-m/(a+2))+
      |V|^(m-3)*|uEnd|^(-(1 : ℝ)/2) := by positivity
  have hl3Q := hl3.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hbase hloss) (by linarith only [hA] : 0 ≤ A))
  have hk : |eps*(2-eps)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg he0 (by linarith only [he1]))]
    nlinarith only [sq_nonneg (eps-1)]
  have H := strip2J_assembleThirdDatum hA (by linarith only [hB] : 0 ≤ B)
    (by norm_num : (1 : ℝ) ≤ 24) (by positivity)
    (by rw [abs_of_pos (Real.exp_pos _)]; exact hJac) hk hl3Q products
  rw [strip2J_actualThirdLapseProducts E hV]
  have hexp := Real.exp_nat_mul (-coneLogJacobian E a V) 3
  norm_num only [Nat.cast_ofNat] at hexp
  rw [show (-3 : ℝ)*coneLogJacobian E a V = 3*(-coneLogJacobian E a V) by ring,hexp]
  convert H using 1
  ring

end CriticalCollapse.RrChainD
