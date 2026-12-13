module

public import CriticalCollapse.Proofs.ExtOwnerC.FamilyBounds
public import CriticalCollapse.Proofs.ExtOwnerC.BasePass

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289 P5a288

/-- Graph node P51E3-BASE (P51-E3-ROWS L120–140): all nine
limit row families from the complete auxiliary bootstrap closure and the
complete convergence conclusion. The preliminary, low/mixed/top scalar,
top lapse and top radius predecessors are all proved for the actual
selected family inside this argument. Both source coefficients and the
threshold precede every domain, family and chosen limit. -/
theorem p51e3Base_of_bootstrap_and_convergence
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C_P C_B U : ℝ, 1 ≤ C_P ∧ 1 ≤ C_B ∧ 0 < U ∧ U ≤ 1/2 ∧
    ∀ χ a T Cw δ₁ δ₂ : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ 1 →
    C_P*T ≤ Real.log 2/(2*C_H) →
    1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∀ ΩE rE φE : ℝ × ℝ → ℝ,
    let w := Elem.b0c n^2+1
    (hBootstrapClosure : ∀ ε : ℝ, 0 < ε → ε < -a →
      let D := exteriorAux a ε T
      let ψ := Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar ε)
      D ⊆ D ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius ε)) (u,V)-((partialV B.domain)^[i+1] B.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV D)^[i] (fun p => Real.log (F.lapse ε p))) (u,V)-
          ((partialV B.domain)^[i] (fun p => Real.log (B.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
        exteriorFluxU D ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV D ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius ε)) (u,V)-((partialV B.domain)^[i+1] B.radius) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+2)*w+1) ∧
        |((partialV D)^[i] (fun p => Real.log (F.lapse ε p))) (u,V)-
          ((partialV B.domain)^[i] (fun p => Real.log (B.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
        exteriorFluxU D ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV D ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing (Icc a (-ε)) D (F.radius ε) ψ i (u,V)| ≤
          Cw*V*|u|^(((i:ℝ)+2)*w-1))) →
    (hConvergenceAndLimitSolution :
      IsDoubleNullSolution k Λ (exterior a T) ΩE rE φE ∧
      localCkLimit k a T F.lapse ΩE ∧ localCkLimit (k+1) a T F.radius rE ∧
      localCkLimit k a T F.scalar φE ∧
      localCkLimit k a T (fun ε p => Real.log (F.lapse ε p)) (fun p => Real.log (ΩE p)) ∧
      (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -a → ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        let K := exteriorAux a ε₀ T
        ∀ j : ℕ, ∀ p ∈ K,
          (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.lapse ε) K p-iteratedFDerivWithin ℝ j ΩE K p‖ ≤ C₀*ε^χ) ∧
          (j ≤ k+1 → ‖iteratedFDerivWithin ℝ j (F.radius ε) K p-iteratedFDerivWithin ℝ j rE K p‖ ≤ C₀*ε^χ) ∧
          (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.scalar ε) K p-iteratedFDerivWithin ℝ j φE K p‖ ≤ C₀*ε^χ)) ∧
      (∀ u ∈ Ico a 0, ΩE (u,0) = B.lapse (u,0) ∧ rE (u,0) = B.radius (u,0) ∧ φE (u,0) = B.scalar (u,0))) →
    let D := exterior a T
    ∀ p ∈ D,
      (C_B⁻¹*|Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ C_B*|Real.log (-p.1)|) ∧
      (C_B⁻¹*|p.1|⁻¹ ≤ |partialU D φE p| ∧ |partialU D φE p| ≤ C_B*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φE) p| ≤ C_B*|p.1|^((j:ℝ)*w)) ∧
      |rE p+p.1/2| ≤ C_B*|p.1|^(w+1) ∧
      |partialU D rE p+1/2| ≤ C_B*|p.1|^w ∧
      |partialV D rE p-(κ/2)*|p.1|^(w+1)| ≤ C_B*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] rE) p| ≤ C_B*|p.1|^((i:ℝ)*w+1)) ∧
      (C_B⁻¹*|p.1|^(w-1) ≤ ΩE p ∧ ΩE p ≤ C_B*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (ΩE q))) p| ≤ C_B*|p.1|^((j:ℝ)*w)) := by
  obtain ⟨A,C,L,R,U,hA,hC,hL,hR,hU,hU1,hbounds⟩ :=
    exteriorAuxiliaryFamily_bounds_of_bootstrap n k hn hk Λ κ C_H hΛ hκ hCH
  let C_P := A+C+L+R+1
  have hCP : 1 ≤ C_P := by dsimp [C_P]; linarith
  have hAP : A ≤ C_P := by dsimp [C_P]; linarith
  have hCP' : C ≤ C_P := by dsimp [C_P]; linarith
  have hLP : L ≤ C_P := by dsimp [C_P]; linarith
  have hRP : R ≤ C_P := by dsimp [C_P]; linarith
  obtain ⟨C_B,hCB,hpass⟩ := p51e3Base_pass_auxiliary_bounds n k Λ κ C_H C_P hCH hCP
  refine ⟨C_P,C_B,U,hCP,hCB,hU,hU1,?_⟩
  intro χ a T Cw δ₁ δ₂ ha haU hT hT1 hsmall hδ₁ hδ₁₂ hδ₂ B F ΩE rE φE
  dsimp only
  intro hClosure hConv
  have hb := fun ε hε hεin => hbounds a ε T Cw δ₁ δ₂ hε hεin haU hT hT1 hδ₁ hδ₁₂ hδ₂ B F (hClosure ε hε hεin)
  apply hpass a T ha (haU.trans hU1) hT hsmall B F ΩE rE φE hConv.1
    hConv.2.1 hConv.2.2.1 hConv.2.2.2.1 hConv.2.2.2.2.1
  · intro ε hε hεin p hp j hj
    exact ((hb ε hε hεin).2.1 p hp j hj).1.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCP' hp.2.1) (by positivity))
  · intro ε hε hεin p hp j hj
    exact ((hb ε hε hεin).2.1 p hp j hj).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCP' hp.2.1) (by positivity))
  · intro ε hε hεin p hp
    exact ((hb ε hε hεin).2.2.1 p hp).2.trans (mul_le_mul_of_nonneg_right hCP' (by positivity))
  · intro ε hε hεin p hp
    exact ((hb ε hε hεin).2.2.2.1 p hp).trans (mul_le_mul_of_nonneg_right hLP (by positivity))
  · intro ε hε hεin p hp
    exact ((hb ε hε hεin).2.2.2.2 p hp).trans (mul_le_mul_of_nonneg_right hRP (by positivity))
  · intro ε hε hεin p hp
    obtain ⟨h7,h5,_hlo,_hhi,hjet,h10,hlog,h6,_hmix,_hf⟩ := (hb ε hε hεin).1 p hp
    refine ⟨h5.trans (mul_le_mul_of_nonneg_right hAP (by positivity)),
      h6.trans (mul_le_mul_of_nonneg_right hAP (by positivity)),
      h7.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAP (by positivity)) (by positivity)),?_,?_,?_⟩
    · intro i hi hik
      have hh := (hjet (i-1) (by omega)).1
      have he : i-1+1 = i := by omega
      have hc : ((i-1:ℕ):ℝ)+1 = (i:ℝ) := by exact_mod_cast he
      rw [he,hc] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right hAP (by positivity))
    · refine ⟨?_,h10.2.trans (mul_le_mul_of_nonneg_right hAP (by positivity))⟩
      exact (mul_le_mul_of_nonneg_right
        (inv_le_inv₀ (by linarith : 0 < C_P) hA |>.mpr hAP) (Real.rpow_nonneg (abs_nonneg p.1) _)).trans h10.1
    · intro j hj hjk
      exact (hlog j hj hjk).trans (mul_le_mul_of_nonneg_right hAP (by positivity))

end CriticalCollapse.ExtOwnerC
