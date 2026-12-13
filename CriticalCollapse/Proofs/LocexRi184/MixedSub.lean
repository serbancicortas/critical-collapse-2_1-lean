module

public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.LocexRi184

open Set DoubleNull

/-- Graph node RIA-JET (RI-GAPS-A L145): iterated incoming derivatives preserve
within-domain equality. This is the congruence rule for the source mixed jets. -/
theorem iterateU_congr {D : Set (ℝ × ℝ)} (i : ℕ) {f g : ℝ × ℝ → ℝ}
    (he : EqOn f g D) : EqOn ((partialU D)^[i] f) ((partialU D)^[i] g) D := by
  induction i generalizing f g with
  | zero => exact he
  | succ i ih =>
    intro p hp
    simp only [Function.iterate_succ_apply]
    exact ih (fun q hq => partialU_congr he hq) hp

/-- Graph node RIA-JET (RI-GAPS-A L145): incoming derivatives of a difference
are differences of incoming derivatives, up to the available domain regularity. -/
theorem iterateU_sub {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) (i : ℕ)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ i f D) (hg : ContDiffOn ℝ i g D) :
    EqOn ((partialU D)^[i] (fun q => f q - g q))
      (fun q => (partialU D)^[i] f q - (partialU D)^[i] g q) D := by
  induction i generalizing f g with
  | zero => intro p _; rfl
  | succ i ih =>
    have hf' := Calc.contDiffOn_partialU hD hf
    have hg' := Calc.contDiffOn_partialU hD hg
    have he : EqOn (partialU D (fun q => f q - g q))
        (fun q => partialU D f q - partialU D g q) D := by
      intro q hq
      exact partialU_sub (hD q hq)
        ((hf q hq).differentiableWithinAt (by exact_mod_cast Nat.succ_ne_zero i))
        ((hg q hq).differentiableWithinAt (by exact_mod_cast Nat.succ_ne_zero i))
    intro p hp
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      iterateU_congr i he hp]
    exact ih hf' hg' hp

/-- Graph node RIA-JET (RI-GAPS-A L145): outgoing derivatives of a difference
are differences of outgoing derivatives, up to the available domain regularity. -/
theorem iterateV_sub {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) (j : ℕ)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f D) (hg : ContDiffOn ℝ j g D) :
    EqOn ((partialV D)^[j] (fun q => f q - g q))
      (fun q => (partialV D)^[j] f q - (partialV D)^[j] g q) D := by
  induction j generalizing f g with
  | zero => intro p _; rfl
  | succ j ih =>
    have hf' := Calc.contDiffOn_partialV hD hf
    have hg' := Calc.contDiffOn_partialV hD hg
    have he : EqOn (partialV D (fun q => f q - g q))
        (fun q => partialV D f q - partialV D g q) D := by
      intro q hq
      exact partialV_sub (hD q hq)
        ((hf q hq).differentiableWithinAt (by exact_mod_cast Nat.succ_ne_zero j))
        ((hg q hq).differentiableWithinAt (by exact_mod_cast Nat.succ_ne_zero j))
    intro p hp
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      Calc.iterate_partialV_congr j he hp]
    exact ih hf' hg' hp

/-- Graph node RIA-JET (RI-GAPS-A L145): the source mixed derivative of a
difference, with every derivative taken within one common solution domain. -/
theorem mixedPartial_sub {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) (i j : ℕ)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (i+j : ℕ) f D)
    (hg : ContDiffOn ℝ (i+j : ℕ) g D) :
    EqOn ((partialU D)^[i] ((partialV D)^[j] (fun q => f q - g q)))
      (fun q => (partialU D)^[i] ((partialV D)^[j] f) q -
        (partialU D)^[i] ((partialV D)^[j] g) q) D := by
  have hv := iterateV_sub hD j (hf.of_le (by exact_mod_cast Nat.le_add_left j i))
    (hg.of_le (by exact_mod_cast Nat.le_add_left j i))
  intro p hp
  rw [iterateU_congr i hv hp]
  exact iterateU_sub hD i (Calc.contDiffOn_iterate_partialV hD j i hf)
    (Calc.contDiffOn_iterate_partialV hD j i hg) hp

end CriticalCollapse.LocexRi184
