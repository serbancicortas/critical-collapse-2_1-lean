module

public import CriticalCollapse.Proofs.CondRIIE1_E.BondiSide
public import CriticalCollapse.Proofs.CondRIIE1_E.BondiScalarCrude

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter RrChainB RrChainC DoubleNull EpsChainB FrontierW74
open scoped Topology

set_option autoImplicit false

/-- The corrected chart scalar bounds yield the three full-domain power
chart bounds, with two additional crude bounds for the transport products. -/
theorem riiE1E_scalarTransfer {κ C K : ℝ} (hκ : 0 < κ) (hC : 0 < C) (hK : 1 ≤ K) :
    ∃ M > 0, ∀ {D E A B : Set (ℝ × ℝ)} {R P rHat pHat : ℝ × ℝ → ℝ}
      {q p : ℝ × ℝ}, q ∈ D → p ∈ E →
      D =ᶠ[𝓝 q] A → E =ᶠ[𝓝 p] B →
      (∀ j : ℕ, j ≤ 3 →
        ((radialOperator A R)^[j]) P q = ((radialOperator B rHat)^[j]) pHat p) →
      UniqueDiffOn ℝ E → ContDiffOn ℝ 3 rHat E → ContDiffOn ℝ 3 pHat E →
      (∀ x ∈ E, 0 < partialV E rHat x) →
      ∀ {U W T a m : ℝ}, 0 < U → U ≤ 1 → 0 < W → W ≤ 1 → 0 < T →
      0 ≤ a → a ≤ 1 → (7/2:ℝ) ≤ m →
      W^(m-2)*T^(-(1/2):ℝ) ≤ K*W^(1/2:ℝ) →
      κ*U ≤ rHat p → κ*(U^(a+2)+W^(2*m-1)) ≤ partialV E rHat p →
      let V := partialV E
      let Dr := radialOperator D R
      |V pHat p| ≤ C*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)) →
      |V (V rHat) p| ≤ C*(U^(2*a+3)+U^(a+2)*W^(m-1)*T^(-(1/2):ℝ)+W^(2*m-2)) →
      |V (V (V rHat)) p| ≤ C*(U^(3*a+4)+U^(a+2)*W^(m-2)*T^(-(1/2):ℝ)+W^(2*m-3)) →
      |Real.sqrt (rHat p)*V (V pHat) p| ≤ C*(W^(m-2)+U^(2*a+5/2)) →
      |Real.sqrt (rHat p)*V (V (V pHat)) p| ≤
        C*(U^(3*a+7/2)+W^(m-3)+W^(m-2)*T^(-(1/2):ℝ)*U^(a+3/2)) →
      |Dr P q| ≤ M*(U^(-1:ℝ)+W^(1/2:ℝ)*U^(-4:ℝ)) ∧
      |Dr (Dr P) q| ≤ M*(U^(-2:ℝ)+W^(1/2:ℝ)*U^(-10:ℝ)) ∧
      |Dr (Dr (Dr P)) q| ≤ M*(U^(-3:ℝ)+W^(1/2:ℝ)*U^(-16:ℝ)) ∧
      |Dr P q| ≤ M*U^(-3:ℝ) ∧ |Dr (Dr P) q| ≤ M*U^(-9:ℝ) := by
  obtain ⟨M,hM,hRows⟩ := riiE1E_bondiScalarFromRows hκ hC hK
  refine ⟨M,hM,?_⟩
  intro D E A B R P rHat pHat q p hq hp hDA hEB hCov hUnique hR hP hPos
    U W T a m hU hU₁ hW hW₁ hT ha ha₁ hm hWeight hr hv V Dr h₁ hr₂ hr₃ h₂ h₃
  have hOp : radialOperator E rHat = BdBondi.radial E rHat := by
    funext f x
    simp only [radialOperator,BdBondi.radial,div_eq_mul_inv,mul_comm]
  have hJets (j : ℕ) (hj : j ≤ 3) :
      ((Dr^[j]) P) q = ((BdBondi.radial E rHat)^[j]) pHat p := by
    rw [← hOp]
    exact (riiE1E_radialGerm hDA hq R P j).trans
      ((hCov j hj).trans (riiE1E_radialGerm hEB hp rHat pHat j).symm)
  have e₁ : Dr P q = BdBondi.radial E rHat pHat p := hJets 1 (by decide)
  have e₂ : Dr (Dr P) q = BdBondi.radial E rHat (BdBondi.radial E rHat pHat) p :=
    hJets 2 (by decide)
  have e₃ : Dr (Dr (Dr P)) q =
      BdBondi.radial E rHat (BdBondi.radial E rHat (BdBondi.radial E rHat pHat)) p :=
    hJets 3 (by decide)
  rw [e₃,e₂,e₁]
  exact hRows hUnique hR hP hPos hp hU hU₁ hW hW₁ hT ha ha₁ hm hWeight hr hv h₁ hr₂ hr₃ h₂ h₃

end CriticalCollapse.Cond
