module

public import CriticalCollapse.Proofs.ExtOwnerC.DifferenceClosureLanded
public import CriticalCollapse.Proofs.ExtOwnerB.FamilyDpre

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph nodes P:main-proposition-exterior-region#difference-bootstrap and #difference-pointwise-low
(P51-P52-IMPROVE L243–272; main-2026-12-04.tex L2256–2266):
instantiate the complete quantitative PSI predecessor internally. Only
complete DA1–DA4 conclusions remain open; DPRE and PSI are instantiated internally; all original
source clauses and the six-term SM51 threshold are retained. -/
theorem differenceBootstrap_and_pointwiseLow_from_da (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (δ₁ δ₂ : ℝ) (hδ₁ : 1 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < Elem.b0c n^2+1) :
    ∃ C_PRE U Vstar : ℝ, 1 ≤ C_PRE ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ K₃ K₄ C_d a δ ε T χ η₁ η₂ η₃ η₄ : ℝ,
    0 < δ → δ < ε → ε < -a → |a| ≤ U → 0 < T → T ≤ Vstar → η₁ ≤ η₂ → η₂ ≤ Elem.b0c n^2+1+η₁ →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let w := Elem.b0c n^2+1
    let D := exteriorAux a ε T
    let Φ := fun p => F.scalar δ p-F.scalar ε p
    let R := fun p => F.radius δ p-F.radius ε p
    let ℓ := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
    let L := fun p => F.lapse δ p-F.lapse ε p
    let FF := Cm232.differenceForcing D (F.radius δ) (F.radius ε) (F.scalar ε)
    (hP5IMPDA1 : C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2 →
      ∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ (1/2)*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁)) →
    (hP5IMPDA2 : C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2 →
      ∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i] ℓ) (u,V)| ≤ (1/2)*ε^χ*V*|u|^((i:ℝ)*w+η₂)) →
    (hP5IMPDA3 : (∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        incomingDifferenceEnergy D Φ a ε i u V ≤ K₃*ε^(2*χ)*V^(5/2:ℝ)*|u|^(2*(i:ℝ)*w+η₃)*(|u|^η₄+|u|^w)) ∧
      (C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2 →
      ∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        incomingDifferenceEnergy D Φ a ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃))) →
    (hP5IMPDA4 : (∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        outgoingDifferenceEnergy D Φ ε i u V ≤ K₄*ε^(2*χ)*V^2*|u|^(2*((i:ℝ)+1)*w-2*χ)) ∧
      (C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2 →
      ∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        outgoingDifferenceEnergy D Φ ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄))) →
    (C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2) →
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
  obtain ⟨Uc,Vc,hUc,hUc1,hVc,hVc1,hclosed⟩ :=
    differenceBootstrap_and_pointwiseLow_of_da n k hn hk Λ κ C_H hΛ hκ hCH δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
  obtain ⟨Ud,Vd,C_PRE,hUd,hVd,hPRE,hUd1,hVd1,hpre⟩ :=
    ExtOwnerB.exteriorAuxiliaryFamily_dpre n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨C_PRE,min Uc Ud,min Vc Vd,hPRE,lt_min hUc hUd,(min_le_left _ _).trans hUc1,
    lt_min hVc hVd,(min_le_left _ _).trans hVc1,?_⟩
  intro K₃ K₄ C_d a δ ε T χ η₁ η₂ η₃ η₄ hδ hδε hεin haU hT hTV hη₁₂ hη₂ B F
  dsimp only
  intro hDA1 hDA2 hDA3 hDA4 hSM
  have ha : a < 0 := by linarith
  have hPre := hpre a T (haU.trans (min_le_right _ _)) ha hT
    (hTV.trans (min_le_right _ _)) B F δ ε hδ hδε hεin
  refine hclosed K₃ K₄ C_d C_PRE a δ ε T χ η₁ η₂ η₃ η₄ hδ hδε hεin
    (haU.trans (min_le_left _ _)) hT (hTV.trans (min_le_left _ _)) B F ?_ hDA1 hDA2 hDA3 hDA4 hSM
  intro c hc t ht hboot u hu V hV i hi
  exact hPre c hc t ht χ η₁ η₂ hη₁₂ hη₂
    (fun u hu V hV j hj => hboot u hu V hV j (by omega)) u hu V hV i (by omega)

end CriticalCollapse.ExtOwnerC
