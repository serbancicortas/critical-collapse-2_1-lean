module

public import CriticalCollapse.Proofs.P51x289.LocalLimit
public import CriticalCollapse.Proofs.P51x289.Bootstrap

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph node P:main-proposition-exterior-region#convergence-and-limit-solution
(main-2026-12-04.tex L2288): project the local
classical solution from the full CONV predecessor and pass its Cauchy rate
to the same limit. The predecessor includes C1 single-solution and
Cauchy bounds for all four fields, C2 radius positivity, C3 all normal
matching jets, and C4 uniform pure-V and first-mixed rates. -/
theorem mainPropositionExteriorRegion_convergenceAndLimitSolution_of_inputs
    (k : ℕ) (Λ uIn V₀ χ η₄ : ℝ)
    (Sminus : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ)
    (ΩAux rAux φAux : ℝ → ℝ × ℝ → ℝ)
    (hP53GConv :
    (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -uIn → ∃ M : ℝ, 0 < M ∧
      ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ →
      let K := exteriorAux uIn ε₀ V₀
      ∀ j : ℕ, ∀ p ∈ K,
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (ΩAux ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (ΩAux δ) K p-iteratedFDerivWithin ℝ j (ΩAux ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k+1 → ‖iteratedFDerivWithin ℝ j (rAux ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (rAux δ) K p-iteratedFDerivWithin ℝ j (rAux ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (φAux ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (φAux δ) K p-iteratedFDerivWithin ℝ j (φAux ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (fun q => Real.log (ΩAux ε q)) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (fun q => Real.log (ΩAux δ q)) K p-
            iteratedFDerivWithin ℝ j (fun q => Real.log (ΩAux ε q)) K p‖ ≤ M*ε^χ)) ∧
    (∃ ΩE rE φE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution k Λ (exterior uIn V₀) ΩE rE φE ∧
      localCkLimit k uIn V₀ ΩAux ΩE ∧
      localCkLimit (k+1) uIn V₀ rAux rE ∧
      localCkLimit k uIn V₀ φAux φE ∧
      localCkLimit k uIn V₀ (fun ε p => Real.log (ΩAux ε p)) (fun p => Real.log (ΩE p)) ∧
      (∀ p ∈ exterior uIn V₀, |p.1|/4 ≤ rE p) ∧
      (∀ u ∈ Ico uIn 0,
        ΩE (u,0) = Ω (u,0) ∧ rE (u,0) = r (u,0) ∧ φE (u,0) = φ (u,0) ∧
        (∀ j ≤ k, ((partialV (exterior uIn V₀))^[j] φE) (u,0) = ((partialV Sminus)^[j] φ) (u,0)) ∧
        (∀ j ≤ k, ((partialV (exterior uIn V₀))^[j] (fun p => Real.log (ΩE p))) (u,0) =
          ((partialV Sminus)^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
        (∀ i ≤ k+1, ((partialV (exterior uIn V₀))^[i] rE) (u,0) = ((partialV Sminus)^[i] r) (u,0)))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < -uIn →
      let D := exteriorAux uIn ε V₀
      let Φ := fun p => φAux δ p-φAux ε p
      let L := fun p => Real.log (ΩAux δ p)-Real.log (ΩAux ε p)
      let R := fun p => rAux δ p-rAux ε p
      ∀ p ∈ D,
        (∀ j m : ℕ, j ≤ k → m ≤ k+1 →
          |((partialV D)^[j] Φ) p|+|((partialV D)^[j] L) p|+
            |((partialV D)^[m] R) p| ≤ C*ε^χ) ∧
        (∀ j : ℕ, j+1 ≤ k →
          |Cm232.mixedV (Icc uIn (-ε)) D j Φ p| ≤ C*ε^χ*|p.1|^(η₄-1)))) :
    ∃ ΩE rE φE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution k Λ (exterior uIn V₀) ΩE rE φE ∧
      localCkLimit (k) uIn V₀ ΩAux ΩE ∧
      localCkLimit (k+1) uIn V₀ rAux rE ∧
      localCkLimit (k) uIn V₀ φAux φE ∧
      localCkLimit (k) uIn V₀ (fun ε p => Real.log (ΩAux ε p)) (fun p => Real.log (ΩE p)) ∧
      (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -uIn → ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let K := exteriorAux uIn ε₀ V₀
      ∀ j : ℕ, ∀ p ∈ K,
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (ΩAux ε) K p-iteratedFDerivWithin ℝ j ΩE K p‖ ≤ C₀*ε^χ) ∧
        (j ≤ k+1 → ‖iteratedFDerivWithin ℝ j (rAux ε) K p-iteratedFDerivWithin ℝ j rE K p‖ ≤ C₀*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (φAux ε) K p-iteratedFDerivWithin ℝ j φE K p‖ ≤ C₀*ε^χ)) ∧
      (∀ u ∈ Ico uIn 0, ΩE (u,0) = Ω (u,0) ∧ rE (u,0) = r (u,0) ∧ φE (u,0) = φ (u,0)) := by
  dsimp only at hP53GConv ⊢
  obtain ⟨hC1,hC23,_hC4⟩ := hP53GConv
  obtain ⟨ΩE,rE,φE,hs,hΩ,hr,hφ,hl,_hrpos,hjets⟩ := hC23
  refine ⟨ΩE,rE,φE,hs,hΩ,hr,hφ,hl,?_,?_⟩
  · intro ε₀ hε₀ hε₀in
    obtain ⟨C₀,hC₀,hc⟩ := hC1 ε₀ hε₀ hε₀in
    refine ⟨C₀,hC₀,?_⟩
    intro ε hε hεle j p hp
    refine ⟨?_,?_,?_⟩
    · intro hj
      apply localCkLimit_rate_at hΩ hε₀ hε₀in hj hp hε
      intro δ hδ hδε
      exact ((hc δ ε hδ hδε hεle j p hp).1 hj).2
    · intro hj
      apply localCkLimit_rate_at hr hε₀ hε₀in hj hp hε
      intro δ hδ hδε
      exact ((hc δ ε hδ hδε hεle j p hp).2.1 hj).2
    · intro hj
      apply localCkLimit_rate_at hφ hε₀ hε₀in hj hp hε
      intro δ hδ hδε
      exact ((hc δ ε hδ hδε hεle j p hp).2.2.1 hj).2
  · intro u hu
    exact ⟨(hjets u hu).1,(hjets u hu).2.1,(hjets u hu).2.2.1⟩

end CriticalCollapse.ExtOwnerC
