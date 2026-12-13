module

public import CriticalCollapse.Proofs.ExtOwnerC.FullConvergence
public import CriticalCollapse.Proofs.ExtOwnerC.HigherFromConvergence

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph node P:main-proposition-exterior-region#difference-higher-order-pointwise
(main-2026-12-04 L2286): both pure top bounds and the full local joint
conclusions, with complete DHO and CONV instantiated internally. -/
theorem mainPropositionExteriorRegion_differenceHigherOrderPointwise_closed
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H χ η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ) :
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ uIn V₀ : ℝ, uIn < 0 → |uIn| ≤ U → 0 < V₀ → V₀ ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H uIn,
    ∀ F : ExteriorAuxiliaryFamily B V₀,
    let w := Elem.b0c n^2+1
    (∃ C : ℝ, 0 < C ∧ (∀ δ ε : ℝ, 0 < δ → δ < ε → ε < -uIn →
      let D := exteriorAux uIn ε V₀
      let I := Icc uIn (-ε)
      let Φ := fun p => F.scalar δ p-F.scalar ε p
      let L := fun p => F.lapse δ p-F.lapse ε p
      let Λℓ := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
      ∀ p ∈ D,
      |((partialV D)^[k] Λℓ) p| ≤ C*ε^χ*|p.1|^((k:ℝ)*w-χ) ∧
      |((partialV D)^[k+1] (fun q => F.radius δ q-F.radius ε q)) p| ≤
        C*ε^χ*|p.1|^(((k:ℝ)+1)*w+1-χ) ∧
      |(∑ j ∈ Finset.range k, (Nat.choose (k-1) j:ℝ)*
        (Cm232.mixedV I D j (F.scalar δ) p*((partialV D)^[k-j] Φ) p+
         Cm232.mixedV I D j Φ p*((partialV D)^[k-j] (F.scalar ε)) p))-
        (Λ/2)*((partialV D)^[k-1] L) p| ≤ C*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁-1))) ∧
    (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -uIn → ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ →
      let K := exteriorAux uIn ε₀ V₀
      ∀ j : ℕ, ∀ p ∈ K,
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.lapse δ) K p-iteratedFDerivWithin ℝ j (F.lapse ε) K p‖ ≤ C₀*ε^χ) ∧
        (j ≤ k+1 → ‖iteratedFDerivWithin ℝ j (F.radius δ) K p-iteratedFDerivWithin ℝ j (F.radius ε) K p‖ ≤ C₀*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.scalar δ) K p-iteratedFDerivWithin ℝ j (F.scalar ε) K p‖ ≤ C₀*ε^χ)) ∧
    (∀ δ ε : ℝ, 0 < δ → δ < ε → ε < -uIn →
      let D := exteriorAux uIn ε V₀
      ContDiffOn ℝ k (fun p => F.lapse δ p-F.lapse ε p) D ∧
      ContDiffOn ℝ (k+1:ℕ) (fun p => F.radius δ p-F.radius ε p) D ∧
      ContDiffOn ℝ k (fun p => F.scalar δ p-F.scalar ε p) D) := by
  obtain ⟨Uh,Vh,hUh,hUh1,hVh,hVh1,hhigher⟩ :=
    mainPropositionExteriorRegion_differenceHigherOrderPointwise_of_convergence
      n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄ hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨Uc,Vc,hUc,_hUc1,hVc,_hVc1,hconv⟩ :=
    p53gConv_complete n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  refine ⟨min Uh Uc,min Vh Vc,lt_min hUh hUc,(min_le_left _ _).trans hUh1,
    lt_min hVh hVc,(min_le_left _ _).trans hVh1,?_⟩
  intro a T ha haU hT hTV B F
  exact hhigher a T (haU.trans (min_le_left _ _)) hT (hTV.trans (min_le_left _ _)) B F
    (hconv a T ha (haU.trans (min_le_right _ _)) hT (hTV.trans (min_le_right _ _)) B F)

end CriticalCollapse.ExtOwnerC
