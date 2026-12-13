module

public import CriticalCollapse.Proofs.Bt233.Edges

@[expose] public section
namespace CriticalCollapse.Bt233
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#bootstrap-setup
(source L2049–2055): both scalar energies vanish on either initial edge.
The premises are precisely the renormalized-field predecessor's vanishing
clauses, together with inclusion of the data edges in the solution domain. -/
theorem bootstrap_energies_zero_of_inputs {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {D : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ} {k : ℕ}
    (hbottom : ∀ u ∈ Icc a b, (u,0) ∈ D)
    (hleft : ∀ V ∈ Icc 0 T, (b,V) ∈ D)
    (hψleft : ∀ V ∈ Icc 0 T, ψ (b,V) = 0)
    (hψbottom : ∀ u ∈ Icc a b, ∀ j ≤ k, ((partialV D)^[j] ψ) (u,0) = 0)
    {i : ℕ} (hi : i ≤ k-1) {u V : ℝ} (hu : u ∈ Icc a b) (hV : V ∈ Icc 0 T)
    (hedge : V = 0 ∨ u = b) :
    (∫ u' in u..b, |u'| * (partialU D ((partialV D)^[i] ψ) (u',V))^2) = 0 ∧
    (∫ V' in 0..V, (((partialV D)^[i+1] ψ) (u,V'))^2) +
      (∫ u' in u..b, ∫ V' in 0..V,
        |u'|⁻¹ * (((partialV D)^[i+1] ψ) (u',V'))^2) = 0 := by
  rcases hedge with rfl | rfl
  · constructor
    · calc
        _ = ∫ _ in u..b, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          have ht' : t ∈ Icc a b := by
            rw [uIcc_of_le hu.2] at ht
            exact ⟨hu.1.trans ht.1,ht.2⟩
          dsimp only
          rw [partialU_zero_on_trace (uniqueDiffOn_Icc hab) hbottom
            (fun s hs => hψbottom s hs i (hi.trans (Nat.sub_le k 1))) ht']
          simp
        _ = 0 := by simp
    · simp
  · constructor
    · simp
    · have hz := iterate_partialV_zero_on_trace (uniqueDiffOn_Icc hT)
        hleft hψleft (i+1)
      simp only [intervalIntegral.integral_same, add_zero]
      calc
        _ = ∫ _ in 0..V, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hV.1] at ht
          dsimp only
          rw [hz t ⟨ht.1,ht.2.trans hV.2⟩]
          simp
        _ = 0 := by simp

end CriticalCollapse.Bt233
