module

public import CriticalCollapse.Proofs.C3Fwd.ClosedP53
public import CriticalCollapse.Proofs.ExtOwnerC.DifferenceComplete

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set P51x289

/-- Graph nodes P53G-DPRE/DTOP/DHO (P52-GAPS L190–243): the complete
closed bootstrap and all four preliminary clauses on one actual family,
with the preliminary coefficient selected before all difference exponents.
This composition supplies the complete analytic input used below. -/
theorem p53g_closed_bootstrap_uniform
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C_PRE : ℝ, 1 ≤ C_PRE ∧ ∀ χ η₁ η₂ η₃ η₄ : ℝ,
    0 < χ → 0 < η₃ → η₃ < η₁ → η₁ < η₂ → η₂ < η₄ → η₄ < Elem.b0c n^2+1-χ →
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a δ ε T : ℝ, 0 < δ → δ < ε → ε < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := exteriorAux a ε T
    let w := Elem.b0c n^2+1
    let Φ := fun p => F.scalar δ p-F.scalar ε p
    let R := fun p => F.radius δ p-F.radius ε p
    let ℓ := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
    let L := fun p => F.lapse δ p-F.lapse ε p
    let FF := Cm232.differenceForcing D (F.radius δ) (F.radius ε) (F.scalar ε)
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ (1/2)*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ (1/2)*ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) ∧
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) ∧
      |((partialV D)^[i] R) (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C_PRE*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc a (-ε)) D i R (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] FF) (u,V)| ≤ C_PRE*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) ∧
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] Φ) (u,V)| ≤ ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄)) := by
  obtain ⟨Up,Vp,C_PRE,hUp,hVp,hPRE,hUp1,hVp1,hpre⟩ :=
    p53gDpre n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨C_PRE,hPRE,?_⟩
  intro χ η₁ η₂ η₃ η₄ hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨C_old,Cd,Ub,Vb,_hOld,_hCd,hUb,hUb1,hVb,hVb1,hboot⟩ :=
    ExtOwnerC.exteriorDifference_bootstrap n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  refine ⟨min Up Ub,min Vp Vb,lt_min hUp hUb,(min_le_left _ _).trans hUp1,
    lt_min hVp hVb,(min_le_left _ _).trans hVp1,?_⟩
  intro a δ ε T hδ hδε hεin haU hT hTV B F
  dsimp only
  have hb := hboot a δ ε T hδ hδε hεin (haU.trans (min_le_right _ _)) hT
    (hTV.trans (min_le_right _ _)) B F
  have ha : a < 0 := by linarith
  have hε : 0 < ε := hδ.trans hδε
  have hpp := hpre a T (haU.trans (min_le_left _ _)) ha hT
    (hTV.trans (min_le_left _ _)) B F δ ε hδ hδε hεin a
    (show a ∈ Icc a (-ε) from ⟨le_rfl,by linarith⟩) T ⟨hT.le,le_rfl⟩
    χ η₁ η₂ hη₁₂.le (by linarith)
    (by intro u hu V hV j hj; exact ⟨(hb.2.1 u hu V hV j (by omega)).1,
      (hb.2.1 u hu V hV j (by omega)).2.1⟩)
  refine ⟨hb.1,?_,hb.2.2⟩
  intro u hu V hV i hi
  have hb' := hb.2.1 u hu V hV i hi
  have hp := hpp u hu V hV i (by omega)
  exact ⟨hb'.1,hb'.2.1,hb'.2.2.1,hb'.2.2.2.1,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2⟩

end CriticalCollapse.C3Fwd
