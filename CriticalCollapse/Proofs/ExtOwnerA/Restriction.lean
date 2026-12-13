module

public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph nodes P5IMP-A1/A2 (on-Q calculus): normal jets restrict from the
actual auxiliary domain to a nondegenerate bootstrap rectangle. -/
theorem normal_jet_subset {D Q : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (n : ℕ)
    (hQD : Q ⊆ D) (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q)
    (hf : ContDiffOn ℝ n f D) : EqOn ((partialV Q)^[n] f) ((partialV D)^[n] f) Q := by
  induction n with
  | zero => intro p hp; rfl
  | succ n ih =>
    have hn : ContDiffOn ℝ n f D := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have he := ih hn
    intro p hp
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      CriticalCollapse.DoubleNull.partialV_congr he hp]
    exact Model2.partialV_subset hQD hQ hp
      ((Calc.contDiffOn_iterate_partialV hD n 1
        (hf.of_le (by exact_mod_cast (show 1+n ≤ n+1 by omega)))).differentiableOn one_ne_zero p (hQD hp))

/-- Graph nodes P5IMP-A1/A2 (on-Q calculus): lower mixed jets restrict to
bootstrap rectangles in the frozen within-domain convention. -/
theorem mixed_jet_subset {D Q : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (n : ℕ)
    (hQD : Q ⊆ D) (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q)
    (hf : ContDiffOn ℝ (n+1:ℕ) f D) {p : ℝ × ℝ} (hp : p ∈ Q) :
    partialU Q ((partialV Q)^[n] f) p = partialU D ((partialV D)^[n] f) p := by
  have he := normal_jet_subset n hQD hD hQ (hf.of_le (by exact_mod_cast Nat.le_succ n))
  rw [CriticalCollapse.DoubleNull.partialU_congr he hp]
  exact Model2.partialU_subset hQD hQ hp
    ((Calc.contDiffOn_iterate_partialV hD n 1
      (hf.of_le (by exact_mod_cast (show 1+n ≤ n+1 by omega)))).differentiableOn one_ne_zero p (hQD hp))

end CriticalCollapse.ExtOwnerA
