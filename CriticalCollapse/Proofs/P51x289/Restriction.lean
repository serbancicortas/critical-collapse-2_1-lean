module

public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Cm232.Calculus

@[expose] public section
namespace CriticalCollapse.P51x289
open Set

/-- Graph nodes P:main-proposition-exterior-region#difference-pointwise-du
and #difference-pointwise-dvk, domain intermediate (L2168–2172): normal
jets of the delta solution agree with their restrictions to the epsilon
rectangle. Only within-domain Cn regularity and unique derivatives are used. -/
theorem normal_subset {D Q : Set (ℝ × ℝ)} (hsub : Q ⊆ D)
    (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) :
    EqOn ((partialV Q)^[n] f) ((partialV D)^[n] f) Q := by
  induction n generalizing f with
  | zero => intro p hp; rfl
  | succ n ih =>
    have he : EqOn (partialV Q f) (partialV D f) Q := fun p hp =>
      Model2.partialV_subset hsub hQ hp (hf.differentiableOn (by simp) p (hsub hp))
    intro p hp
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact (Calc.iterate_partialV_congr n he hp).trans
      (ih (Calc.contDiffOn_partialV hD hf) hp)

/-- Graph nodes P:main-proposition-exterior-region#difference-pointwise-du
and #difference-pointwise-dvk, domain intermediate (L2168–2172): mixed
jets below the top order also agree on the common auxiliary rectangle. -/
theorem mixed_subset {D Q : Set (ℝ × ℝ)} (hsub : Q ⊆ D)
    (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (n+1:ℕ) f D) :
    EqOn (partialU Q ((partialV Q)^[n] f)) (partialU D ((partialV D)^[n] f)) Q := by
  have he := normal_subset hsub hQ hD n (hf.of_le (by exact_mod_cast (Nat.le_succ n)))
  intro p hp
  rw [Calc.partialU_congr he hp]
  exact Model2.partialU_subset hsub hQ hp
    ((Calc.contDiffOn_iterate_partialV hD n 1
      (by simpa only [Nat.add_comm] using hf)).differentiableOn one_ne_zero p (hsub hp))

/-- Graph nodes P:main-proposition-exterior-region#difference-pointwise-du
and #difference-pointwise-dvk, background trace intermediate
(STATEMENTS-S5-S6 H0; P52-GAPS LR1): the classical u-slice derivative of
a normal jet agrees with the frozen partial whenever that jet is C1.
The background domain may be a varying-width past collar. -/
theorem mixedV_eq_partialU_on_trace {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hD : UniqueDiffOn ℝ D) (hI : UniqueDiffOn ℝ I) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (n+1:ℕ) f D)
    {u V : ℝ} (hu : u ∈ I) (htrace : ∀ s ∈ I, (s,V) ∈ D) :
    Cm232.mixedV I D n f (u,V) = partialU D ((partialV D)^[n] f) (u,V) := by
  have hjet : ContDiffOn ℝ 1 ((partialV D)^[n] f) D :=
    Calc.contDiffOn_iterate_partialV hD n 1 (by simpa only [Nat.add_comm] using hf)
  have hline : HasDerivWithinAt (fun s : ℝ => (s,V)) (1,0) I u :=
    (hasDerivWithinAt_id u I).prodMk (hasDerivWithinAt_const u I V)
  have hh := (hjet.differentiableOn one_ne_zero (u,V) (htrace u hu)).hasFDerivWithinAt.comp_hasDerivWithinAt
    u hline htrace
  exact hh.derivWithin (hI u hu)

end CriticalCollapse.P51x289
