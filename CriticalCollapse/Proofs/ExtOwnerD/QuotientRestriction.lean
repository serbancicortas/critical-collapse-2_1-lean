module

public import CriticalCollapse.Proofs.P5a288.Normalized

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set MeasureTheory

/-- Graph node P52P-N: the source
Q1–Q4 agree under restriction to a full-past rectangle whenever their
actual derivative fields agree there. All integration points stay in the
same rectangle, including boundary and corner points. -/
theorem normalized_quotients_restrict {k : ℕ} {a b T β δ₁ δ₂ : ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r ψD ψQ : ℝ × ℝ → ℝ}
    (hR : ∀ j ≤ k+1, EqOn ((partialV (Icc a b ×ˢ Icc 0 T))^[j] r)
      ((partialV D)^[j] r) (Icc a b ×ˢ Icc 0 T))
    (hO : ∀ j ≤ k, EqOn ((partialV (Icc a b ×ˢ Icc 0 T))^[j] (fun p => Real.log (Ω2 p)))
      ((partialV D)^[j] (fun p => Real.log (Ω2 p))) (Icc a b ×ˢ Icc 0 T))
    (hψ : ∀ j ≤ k, EqOn ((partialV (Icc a b ×ˢ Icc 0 T))^[j] ψQ)
      ((partialV D)^[j] ψD) (Icc a b ×ˢ Icc 0 T))
    (hU : ∀ j : ℕ, j+1 ≤ k → EqOn
      (partialU (Icc a b ×ˢ Icc 0 T) ((partialV (Icc a b ×ˢ Icc 0 T))^[j] ψQ))
      (partialU D ((partialV D)^[j] ψD)) (Icc a b ×ˢ Icc 0 T)) :
    ∀ i : ℕ, i+1 ≤ k →
    let Q := Icc a b ×ˢ Icc 0 T
    EqOn (P5a288.exteriorQ1 Q Q r r β δ₁ i) (P5a288.exteriorQ1 D D r r β δ₁ i) Q ∧
    EqOn (P5a288.exteriorQ2 Q Q Ω2 Ω2 β δ₂ i) (P5a288.exteriorQ2 D D Ω2 Ω2 β δ₂ i) Q ∧
    EqOn (P5a288.exteriorQ3 Q ψQ b β i) (P5a288.exteriorQ3 D ψD b β i) Q ∧
    EqOn (P5a288.exteriorQ4 Q ψQ b β i) (P5a288.exteriorQ4 D ψD b β i) Q := by
  intro i hi
  let Q := Icc a b ×ˢ Icc 0 T
  have hbottom {p : ℝ × ℝ} (hp : p ∈ Q) : (p.1,0) ∈ Q :=
    ⟨hp.1,⟨le_rfl,hp.2.1.trans hp.2.2⟩⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    unfold P5a288.exteriorQ1
    split_ifs
    · rw [hR (i+2) (by omega) (hbottom hp)]
    · rw [hR (i+1) (by omega) hp,hR (i+1) (by omega) (hbottom hp)]
  · intro p hp
    unfold P5a288.exteriorQ2
    split_ifs
    · rw [hO (i+1) hi (hbottom hp)]
    · rw [hO i (by omega) hp,hO i (by omega) (hbottom hp)]
  · intro p hp
    unfold P5a288.exteriorQ3
    split_ifs
    · rfl
    · congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hp.1.2] at hs
      dsimp only [P5a288.exteriorFluxU]
      rw [hU i hi (show (s,p.2) ∈ Q from ⟨⟨hp.1.1.trans hs.1,hs.2⟩,hp.2⟩)]
  · intro p hp
    unfold P5a288.exteriorQ4
    split_ifs
    · rfl
    · congr 1
      unfold P5a288.exteriorEnergyV
      apply congrArg₂ (fun x y : ℝ => x+y)
      · apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hp.2.1] at ht
        dsimp only
        rw [hψ (i+1) hi (show (p.1,t) ∈ Q from ⟨hp.1,⟨ht.1,ht.2.trans hp.2.2⟩⟩)]
      · apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hp.1.2] at hs
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hp.2.1] at ht
        dsimp only
        rw [hψ (i+1) hi (show (s,t) ∈ Q from ⟨⟨hp.1.1.trans hs.1,hs.2⟩,⟨ht.1,ht.2.trans hp.2.2⟩⟩)]

end CriticalCollapse.ExtOwnerD
