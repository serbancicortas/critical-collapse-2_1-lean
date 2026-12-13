module

public import CriticalCollapse.Proofs.P5a288.Normalized

@[expose] public section
namespace CriticalCollapse.P5a288
open Set

/--: the finite family consisting of Q1_i,Q2_i,
Q3_i,Q4_i, in this order for each 0 ≤ i < k. This is the source family
used in the finite-functional version of GT-CONT-BOOT. -/
noncomputable def exteriorQuotients (k : ℕ) (B D : Set (ℝ × ℝ))
    (r ra Ω Ωa ψ : ℝ × ℝ → ℝ) (b w δ₁ δ₂ : ℝ)
    (j : Fin (4*k)) (p : ℝ × ℝ) : ℝ :=
  if j.val % 4 = 0 then exteriorQ1 B D r ra w δ₁ (j.val/4) p
  else if j.val % 4 = 1 then exteriorQ2 B D Ω Ωa w δ₂ (j.val/4) p
  else if j.val % 4 = 2 then exteriorQ3 D ψ b w (j.val/4) p
  else exteriorQ4 D ψ b w (j.val/4) p

/-- Graph node P52G-CONT: a uniform bound on
the finite source family is precisely a bound on all four quotients at
each commuted order. -/
theorem exteriorQuotients_le_iff (k : ℕ) (B D : Set (ℝ × ℝ))
    (r ra Ω Ωa ψ : ℝ × ℝ → ℝ) (b w δ₁ δ₂ C : ℝ) (p : ℝ × ℝ) :
    (∀ j, exteriorQuotients k B D r ra Ω Ωa ψ b w δ₁ δ₂ j p ≤ C) ↔
    (∀ i < k, exteriorQ1 B D r ra w δ₁ i p ≤ C ∧
      exteriorQ2 B D Ω Ωa w δ₂ i p ≤ C ∧
      exteriorQ3 D ψ b w i p ≤ C ∧ exteriorQ4 D ψ b w i p ≤ C) := by
  constructor
  · intro h i hi
    have h0 := h ⟨4*i,by omega⟩
    have h1 := h ⟨4*i+1,by omega⟩
    have h2 := h ⟨4*i+2,by omega⟩
    have h3 := h ⟨4*i+3,by omega⟩
    have he0 : 4*i/4 = i := by omega
    have he1 : (4*i+1)/4 = i := by omega
    have he2 : (4*i+2)/4 = i := by omega
    have he3 : (4*i+3)/4 = i := by omega
    simpa [exteriorQuotients,Nat.add_mod,Nat.mul_mod,he0,he1,he2,he3] using
      And.intro h0 (And.intro h1 (And.intro h2 h3))
  · intro h j
    have hi : j.val/4 < k := by have := j.isLt; omega
    obtain ⟨h1,h2,h3,h4⟩ := h (j.val/4) hi
    unfold exteriorQuotients
    split_ifs <;> assumption

/-- Graph node P52G-CONT: the exact
continuity conclusion of the open N52 predecessor supplies continuity of
the source finite family, without assuming mixed derivatives separately. -/
theorem exteriorQuotients_continuousOn {k : ℕ} {B D E : Set (ℝ × ℝ)}
    {r ra Ω Ωa ψ : ℝ × ℝ → ℝ} {b w δ₁ δ₂ : ℝ}
    (gtContN52 : ∀ i < k,
      ContinuousOn (exteriorQ1 B D r ra w δ₁ i) E ∧
      ContinuousOn (exteriorQ2 B D Ω Ωa w δ₂ i) E ∧
      ContinuousOn (exteriorQ3 D ψ b w i) E ∧
      ContinuousOn (exteriorQ4 D ψ b w i) E) :
    ∀ j, ContinuousOn (exteriorQuotients k B D r ra Ω Ωa ψ b w δ₁ δ₂ j) E := by
  intro j
  have hi : j.val/4 < k := by have := j.isLt; omega
  obtain ⟨h1,h2,h3,h4⟩ := gtContN52 (j.val/4) hi
  unfold exteriorQuotients
  split_ifs <;> assumption

end CriticalCollapse.P5a288
