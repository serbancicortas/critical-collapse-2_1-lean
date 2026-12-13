module

public import CriticalCollapse.Proofs.ExtOwnerC.A4Landed
public import CriticalCollapse.Proofs.ExtOwnerC.DifferenceClosureFromDA
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceFamilyA1
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceFamilyA2
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceFamilyA3

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph nodes P5IMP-DCONT and exterior difference-bootstrap,
difference-pointwise-low (main-2026-12-04.tex L2256–2266):
all three complete source conclusions for the actual family, with every
predecessor instantiated. The six-term SM51 cutoff is fixed internally
before the domain and both auxiliary parameters. No predecessor is open. -/
theorem exteriorDifference_bootstrap
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H χ η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ) :
    ∃ C_PRE C_d U Vstar : ℝ,
    1 ≤ C_PRE ∧ 0 < C_d ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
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
  have hη₁ : 0 < η₁ := hη₃.trans hη₃₁
  have hη₃₄ : η₃ < η₄ := hη₃₁.trans (hη₁₂.trans hη₂₄)
  have hη₄p : 0 < η₄ := hη₃.trans hη₃₄
  obtain ⟨hδ₁,hδ₁₂,hδ₂⟩ := Bt233.bootstrap_exponents n hn
  let δ₁ := 1+Elem.b0c n^2/3
  let δ₂ := 1+2*Elem.b0c n^2/3
  obtain ⟨C_PRE,Ub,Vb,hPRE,hUb,hUb1,hVb,hVb1,hboot⟩ :=
    differenceBootstrap_and_pointwiseLow_from_da n k hn hk Λ κ C_H hΛ hκ hCH δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
  obtain ⟨Uc,Vc,hUc,hUc1,hVc,hVc1,hcont⟩ :=
    p5impDcont_of_da n k hn hk Λ κ C_H hΛ hκ hCH δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
  obtain ⟨K₁,U₁,V₁,hK₁,hU₁,hU₁1,hV₁,hV₁1,ha1⟩ :=
    ExtOwnerB.p5impDa1_and_differenceImproveA1 n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨K₂,U₂,V₂,hK₂,hU₂,hU₂1,hV₂,hV₂1,ha2⟩ :=
    ExtOwnerB.p5impDa2_and_differenceImproveA2 n k hn hk Λ κ C_H hΛ hκ hCH η₄ hη₄p
  obtain ⟨K₃,U₃,V₃,hK₃,hU₃,hU₃1,hV₃,hV₃1,ha3⟩ :=
    ExtOwnerB.p5impDa3_and_differenceImproveA3 n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨K₄,U₄,V₄,hK₄,hU₄,hU₄1,hV₄,hV₄1,ha4⟩ :=
    p5impDa4_actualFamily n k hn hk Λ κ C_H hΛ hκ hCH
  let C_d := K₁+K₂+K₃+K₄+1
  have hCd : 0 < C_d := by dsimp [C_d]; linarith
  have hKCd : K₁ ≤ C_d ∧ K₂ ≤ C_d ∧ K₃ ≤ C_d ∧ K₄ ≤ C_d := by
    dsimp [C_d]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨Us,hUs,hUs1,hsmall⟩ := ExtOwnerB.difference_smallness (Elem.b0c n^2+1) χ η₁ η₂ η₃ η₄ C_d
    hCd.le hχ hη₃ hη₃₄ hη₁₂ hη₂₄ hη₄
  let U := min Ub (min Uc (min U₁ (min U₂ (min U₃ (min U₄ Us)))))
  let Vstar := min Vb (min Vc (min V₁ (min V₂ (min V₃ V₄))))
  have hU : 0 < U := by simp only [U,lt_min_iff]; exact ⟨hUb,hUc,hU₁,hU₂,hU₃,hU₄,hUs⟩
  have hV : 0 < Vstar := by simp only [Vstar,lt_min_iff]; exact ⟨hVb,hVc,hV₁,hV₂,hV₃,hV₄⟩
  refine ⟨C_PRE,C_d,U,Vstar,hPRE,hCd,hU,(min_le_left _ _).trans hUb1,
    hV,(min_le_left _ _).trans hVb1,?_⟩
  intro a δ ε T hδ hδε hεin haU hT hTV B F
  dsimp only
  have huLimits : |a| ≤ Ub ∧ |a| ≤ Uc ∧ |a| ≤ U₁ ∧ |a| ≤ U₂ ∧ |a| ≤ U₃ ∧ |a| ≤ U₄ ∧ |a| ≤ Us := by
    simpa only [U,le_min_iff] using haU
  obtain ⟨haUb,haUc,haU₁,haU₂,haU₃,haU₄,haUs⟩ := huLimits
  have hvLimits : T ≤ Vb ∧ T ≤ Vc ∧ T ≤ V₁ ∧ T ≤ V₂ ∧ T ≤ V₃ ∧ T ≤ V₄ := by
    simpa only [Vstar,le_min_iff] using hTV
  obtain ⟨hTVb,hTVc,hTV₁,hTV₂,hTV₃,hTV₄⟩ := hvLimits
  have ha0 : a < 0 := by linarith
  have hSM := hsmall |a| (abs_pos.mpr ha0.ne) haUs
  let w := Elem.b0c n^2+1
  let D := exteriorAux a ε T
  let Φ := fun p => F.scalar δ p-F.scalar ε p
  let R := fun p => F.radius δ p-F.radius ε p
  let ℓ := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
  have sm (K : ℝ) (hK : K ≤ C_d) : K*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
      |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right hK (by positivity)).trans hSM
  have hDA1 : C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2 →
      ∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ (1/2)*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) := by
    intro _hSM c hc t ht hb u hu V hV i hi
    have hh := ha1 a c δ ε T t χ η₁ η₂ η₃ η₄ hδ hδε hεin haU₁ hT hTV₁ hc ht
      hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄ B F (fun u hu V hV j hj => hb u hu V hV j (by omega))
    exact hh.2.2 (sm K₁ hKCd.1) u hu V hV i (by omega)
  have hDA2 : C_d*(|a|^(2*(w-χ-η₄))+|a|^(η₄-η₃)+|a|^(w-χ-η₂)+
        |a|^(η₄-η₂)+|a|^(η₂-η₁)+|a|^w) ≤ 1/2 →
      ∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i] ℓ) (u,V)| ≤ (1/2)*ε^χ*V*|u|^((i:ℝ)*w+η₂) := by
    intro _hSM c hc t ht hb u hu V hV i hi
    have hh := ha2 a c δ ε T t χ η₁ η₂ η₃ hδ hδε hεin haU₂ hT hTV₂ hc ht
      hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄ B F (fun u hu V hV j hj => hb u hu V hV j (by omega))
    exact hh.2 (sm K₂ hKCd.2.1) u hu V hV i (by omega)
  have hDA3 : (∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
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
        incomingDifferenceEnergy D Φ a ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃)) := by
    constructor
    · intro c hc t ht hb u hu V hV i hi
      have hh := ha3 a c δ ε T t χ η₁ η₂ η₃ η₄ hδ hδε hεin haU₃ hT hTV₃ hc ht
        hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄ B F (fun u hu V hV j hj => hb u hu V hV j (by omega))
      exact hh.1 u hu V hV i (by omega)
    · intro _hSM c hc t ht hb u hu V hV i hi
      have hh := ha3 a c δ ε T t χ η₁ η₂ η₃ η₄ hδ hδε hεin haU₃ hT hTV₃ hc ht
        hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄ B F (fun u hu V hV j hj => hb u hu V hV j (by omega))
      exact hh.2 (sm K₃ hKCd.2.2.1) u hu V hV i (by omega)
  have hDA4 : (∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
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
        outgoingDifferenceEnergy D Φ ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) := by
    constructor
    · intro c hc t ht hb u hu V hV i hi
      have hh := ha4 a δ ε T χ η₁ η₂ η₃ η₄ hδ hδε hεin haU₄ hT hTV₄
        hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄ B F c hc t ht (fun u hu V hV j hj => hb u hu V hV j (by omega))
      exact hh.1 u hu V hV i (by omega)
    · intro _hSM c hc t ht hb u hu V hV i hi
      have hh := ha4 a δ ε T χ η₁ η₂ η₃ η₄ hδ hδε hεin haU₄ hT hTV₄
        hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄ B F c hc t ht (fun u hu V hV j hj => hb u hu V hV j (by omega))
      exact hh.2 (sm K₄ hKCd.2.2.2) u hu V hV i (by omega)
  have hb := hboot K₃ K₄ C_d a δ ε T χ η₁ η₂ η₃ η₄ hδ hδε hεin haUb hT hTVb
    hη₁₂.le (by linarith) B F hDA1 hDA2 hDA3 hDA4 hSM
  have hc := hcont K₃ K₄ C_d a δ ε T χ η₁ η₂ η₃ η₄ hδ hδε hεin haUc hT hTVc B F
    hDA1 hDA2 hDA3 hDA4 hSM
  exact ⟨hc,hb.1,hb.2⟩

end CriticalCollapse.ExtOwnerC
