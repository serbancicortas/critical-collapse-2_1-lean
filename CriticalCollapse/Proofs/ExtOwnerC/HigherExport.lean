module

public import CriticalCollapse.Proofs.P51x289.Family
public import CriticalCollapse.Proofs.P51x289.Bootstrap

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph node P:main-proposition-exterior-region#difference-higher-order-pointwise
(main-2026-12-04.tex L2286): the complete D-HO
and CONV conclusions give the top pure-V bounds and the local joint Cauchy
bounds. No V factor is attached to the top lapse difference. Constants
for mixed orders are selected before the auxiliary parameters. All C1–C4
clauses are retained in the CONV hypothesis. -/
theorem mainPropositionExteriorRegion_differenceHigherOrderPointwise_of_inputs
    (n k : ℕ) (Λ κ C_H uIn V₀ χ η₁ η₄ : ℝ)
    (B : ExteriorBackground k n Λ κ C_H uIn) (F : ExteriorAuxiliaryFamily B V₀) :
    let w := Elem.b0c n^2+1
    (hP53GDHO : ∃ C : ℝ, 0 < C ∧ (∀ δ ε : ℝ, 0 < δ → δ < ε → ε < -uIn →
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
        (Λ/2)*((partialV D)^[k-1] L) p| ≤ C*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁-1))) →
    (hP53GConv :
    (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -uIn → ∃ M : ℝ, 0 < M ∧
      ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ →
      let K := exteriorAux uIn ε₀ V₀
      ∀ j : ℕ, ∀ p ∈ K,
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.lapse ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F.lapse δ) K p-iteratedFDerivWithin ℝ j (F.lapse ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k+1 → ‖iteratedFDerivWithin ℝ j (F.radius ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F.radius δ) K p-iteratedFDerivWithin ℝ j (F.radius ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.scalar ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F.scalar δ) K p-iteratedFDerivWithin ℝ j (F.scalar ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse ε q)) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse δ q)) K p-
            iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse ε q)) K p‖ ≤ M*ε^χ)) ∧
    (∃ ΩE rE φE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution k Λ (exterior uIn V₀) ΩE rE φE ∧
      localCkLimit k uIn V₀ F.lapse ΩE ∧
      localCkLimit (k+1) uIn V₀ F.radius rE ∧
      localCkLimit k uIn V₀ F.scalar φE ∧
      localCkLimit k uIn V₀ (fun ε p => Real.log (F.lapse ε p)) (fun p => Real.log (ΩE p)) ∧
      (∀ p ∈ exterior uIn V₀, |p.1|/4 ≤ rE p) ∧
      (∀ u ∈ Ico uIn 0,
        ΩE (u,0) = B.lapse (u,0) ∧ rE (u,0) = B.radius (u,0) ∧ φE (u,0) = B.scalar (u,0) ∧
        (∀ j ≤ k, ((partialV (exterior uIn V₀))^[j] φE) (u,0) = ((partialV B.domain)^[j] B.scalar) (u,0)) ∧
        (∀ j ≤ k, ((partialV (exterior uIn V₀))^[j] (fun p => Real.log (ΩE p))) (u,0) =
          ((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (u,0)) ∧
        (∀ i ≤ k+1, ((partialV (exterior uIn V₀))^[i] rE) (u,0) = ((partialV B.domain)^[i] B.radius) (u,0)))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < -uIn →
      let D := exteriorAux uIn ε V₀
      let Φ := fun p => F.scalar δ p-F.scalar ε p
      let L := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
      let R := fun p => F.radius δ p-F.radius ε p
      ∀ p ∈ D,
        (∀ j m : ℕ, j ≤ k → m ≤ k+1 →
          |((partialV D)^[j] Φ) p|+|((partialV D)^[j] L) p|+
            |((partialV D)^[m] R) p| ≤ C*ε^χ) ∧
        (∀ j : ℕ, j+1 ≤ k →
          |Cm232.mixedV (Icc uIn (-ε)) D j Φ p| ≤ C*ε^χ*|p.1|^(η₄-1)))) →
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
  dsimp only
  intro hP53GDHO hP53GConv
  refine ⟨hP53GDHO,?_,?_⟩
  · intro ε₀ hε₀ hε₀in
    obtain ⟨M,hM,hbound⟩ := hP53GConv.1 ε₀ hε₀ hε₀in
    refine ⟨M,hM,?_⟩
    intro δ ε hδ hδε hεle j p hp
    obtain ⟨hΩ,hr,hφ,_hl⟩ := hbound δ ε hδ hδε hεle j p hp
    exact ⟨fun hj => (hΩ hj).2,fun hj => (hr hj).2,fun hj => (hφ hj).2⟩
  · intro δ ε hδ hδε hεin
    have hε : 0 < ε := hδ.trans hδε
    have hsδ := F.solution δ hδ (hδε.trans hεin)
    have hsε := F.solution ε hε hεin
    have hsub : exteriorAux uIn ε V₀ ⊆ exteriorAux uIn δ V₀ := by
      intro p hp
      exact ⟨⟨hp.1.1,hp.1.2.trans (by linarith)⟩,hp.2⟩
    exact ⟨(hsδ.2.2.1.mono hsub).sub hsε.2.2.1,
      (hsδ.2.2.2.1.mono hsub).sub hsε.2.2.2.1,
      (hsδ.2.2.2.2.1.mono hsub).sub hsε.2.2.2.2.1⟩

end CriticalCollapse.ExtOwnerC
