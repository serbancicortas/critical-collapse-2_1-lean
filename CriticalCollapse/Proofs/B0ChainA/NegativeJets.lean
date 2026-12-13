module

public import CriticalCollapse.Proofs.B0ChainA.TraceRows

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0

/-- Graph node B0-SOL (BRANCH-ZERO L.400-401): the constant V word
is precisely the iterate of the frozen within-domain V derivative. -/
theorem negative_pureV_word (R : Set (ℝ × ℝ)) (j : ℕ) (f : ℝ × ℝ → ℝ) :
    reg41Word R j (fun _ => false) f = (partialV R)^[j] f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change partialV R (reg41Word R j (fun _ => false) f) = _
    rw [ih,Function.iterate_succ_apply']

/-- Graph node B0-SOL (BRANCH-ZERO L.400-401): the selected REG41
jets and the closed-negative-domain jets agree for the SAME fields. The
finite C3/C4 regularity and source-domain agreement suffice, including the
initial endpoint and top radius order. No jet identity is a premise. -/
theorem negative_pureV_transfer {B D : Set (ℝ × ℝ)} {N : ℕ}
    (hBD : B ⊆ D) (hB : UniqueDiffOn ℝ B) (hD : UniqueDiffOn ℝ D)
    {fb fm : ℝ × ℝ → ℝ} (hfb : ContDiffOn ℝ N fb B)
    (hfm : ContDiffOn ℝ N fm D) (he : EqOn fm fb B) :
    ∀ j : ℕ, j ≤ N → ∀ p ∈ B,
      (partialV D)^[j] fm p = (partialV B)^[j] fb p := by
  intro j hj p hp
  have hh := hyp51_word_restrict hB hD hBD hfb hfm he.symm hj (fun _ => false) hp
  rw [negative_pureV_word,negative_pureV_word] at hh
  exact hh.symm

end CriticalCollapse.B0ChainA
