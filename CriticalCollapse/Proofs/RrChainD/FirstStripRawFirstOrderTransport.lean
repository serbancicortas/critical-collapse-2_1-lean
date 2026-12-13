module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripPointwiseClosure
public import CriticalCollapse.Proofs.EpsChainB.FirstStripOutgoingLapse
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set Elem NCData EpsChainB

/-- RR64B-CLOSE §§4.3–4.5. The scalar and radius bounds and the three
matching rows give the first log-lapse estimates and second incoming
radius estimate on the literal raw power image. The outgoing estimate
retains the signed correction at both points and uses the exact
matching-curve endpoint of the outgoing coordinate. -/
theorem rr64b1_rawFirstOrderTransport
    (c Λ C P Q T : ℝ) (hΛ : Λ < 0) (hC : 0 ≤ C)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hT : 0 ≤ T) :
    ∃ B > 0, ∀ eps : ℝ,
      let a := (cEps c eps)^2
      let b := 1-a
      let m := 1/(2*b)
      3/4 ≤ a → a < 1 → ∀ uIn uEnd : ℝ, -1 ≤ uIn → uIn < uEnd → uEnd < 0 →
      ∀ O R Φ : ℝ × ℝ → ℝ, ∀ h₁ : ℝ → ℝ,
      let S := {p : ℝ × ℝ | p ∈ regionIIEps uIn uEnd c Λ eps ∧ p.2 ≤ vCurveEps c Λ eps uEnd}
      let E := (fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)) '' S
      let L := fun q => Real.log (O q)
      let VC := fun u => negativePowerChart b (vCurveEps c Λ eps u)
      IsDoubleNullSolution 2 Λ E O R Φ →
      (∀ q ∈ E, |O q| ≤ C*|q.1|^a ∧ |R q| ≤ |q.1| ∧ |partialU E R q| ≤ 1 ∧
        |partialU E Φ q-cEps c eps/(|q.1|)| ≤ P*|q.1|^(1-a*(a+1)) ∧
        |partialV E Φ q| ≤ Q*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ)+|q.1|^(a+1))) →
      (∀ u ∈ Icc uIn uEnd,
        |partialU E L (u,VC u)| ≤ T*|u|^(-1:ℝ) ∧
        |partialU E (partialU E R) (u,VC u)| ≤ T*|u| ∧
        |partialV E L (u,VC u)-h₁ (VC u)| ≤ T*|VC u|^(m-1)*|u|^(-(1/2):ℝ)) →
      ∀ q ∈ E,
        let uC := uCurve (cEps c eps) Λ (negativePowerChart b⁻¹ q.2)
        |partialU E L q| ≤ B*|q.1|^(-1:ℝ) ∧
        |partialU E (partialU E R) q| ≤ B*|q.1| ∧
        |partialV E L q-h₁ q.2| + |partialV E L (uC,q.2)-h₁ q.2| ≤
          B*(|q.1|^(a+1)+|q.2|^(m-1)*|uC|^(-(1/2):ℝ)) := by
  obtain ⟨BU,hBU,HU⟩ := firstStripPower_pointwiseClosure_uniform c Λ C 1 P Q T T hΛ
    hC zero_le_one hP hQ hT hT
  obtain ⟨BV,hBV,HV⟩ := firstStripPower_outgoingLapse_uniform c Λ C P Q T hΛ hC hP hQ hT
  let B := max BU BV
  refine ⟨B,hBU.trans_le (le_max_left _ _),?_⟩
  intro eps a b m ha ha₁ uIn uEnd hu₁ hIn hEnd O R Φ h₁ S E L VC hSol hRows hTrace q hq uC
  have ha₀ : 0 < (cEps c eps)^2 := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  have hd := sq_pos_iff.mp ha₀
  have hb : 0 < b := sub_pos.mpr ha₁
  obtain ⟨_,_,hLU,hUU⟩ :=
    HU eps ha ha₁ uIn uEnd hu₁ hIn hEnd O R Φ hSol hRows
      (fun u hu => ⟨(hTrace u hu).1,(hTrace u hu).2.1⟩) q hq
  obtain ⟨u,hu,hMatch,_,hLV,_,_⟩ :=
    HV eps ha ha₁ uIn uEnd hu₁ hEnd O R Φ h₁ hSol
      (fun p hp => ⟨(hRows p hp).1,(hRows p hp).2.2.2.1,(hRows p hp).2.2.2.2⟩)
      (fun u hu => (hTrace u hu).2.2) q hq
  have hu₀ := hu.2.trans_lt hEnd
  have hv₀ := vCurveEps_neg c Λ eps u hΛ hd hu₀
  have hEndpoint : uC = u := by
    change uCurve (cEps c eps) Λ (negativePowerChart b⁻¹ q.2) = u
    rw [← hMatch]
    change uCurve (cEps c eps) Λ
      (negativePowerChart b⁻¹ (negativePowerChart b (vCurveEps c Λ eps u))) = u
    rw [negativePowerChart_inverse hb.ne' hv₀,Eps290.vCurveEps_eq_vCurve]
    exact Riid288.uCurve_vCurve ha₀ hΛ hu₀
  rw [hEndpoint]
  exact ⟨hLU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hUU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
    hLV.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end CriticalCollapse.RrChainD
