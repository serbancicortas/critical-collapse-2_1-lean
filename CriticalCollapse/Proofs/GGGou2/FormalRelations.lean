module

public import CriticalCollapse.Proofs.GGGou2.Identities

@[expose] public section

namespace CriticalCollapse.GGGou2

open Set

/-- Graph node GG-GOU (GTCONT-GAPS L.70): commuting a pure `u` block with one
`v` derivative on a closed set, under the exact available order of regularity. -/
theorem iterate_partialU_partialV_comm {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hint : S ⊆ closure (interior S)) (j : ℕ) :
    ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ (j + 1 : ℕ) f S →
      EqOn ((partialU S)^[j] (partialV S f)) (partialV S ((partialU S)^[j] f)) S := by
  induction j with
  | zero => intro f _ p _; rfl
  | succ j ih =>
    intro f hf p hp
    simp only [Function.iterate_succ_apply]
    have h2 : ContDiffOn ℝ 2 f S := hf.of_le (by norm_cast; omega)
    have hcomm : EqOn (partialU S (partialV S f)) (partialV S (partialU S f)) S :=
      fun q hq => (Calc.partialV_partialU_comm hS hint h2 hq).symm
    rw [iterate_partialU_congr j hcomm hp]
    exact ih (Calc.contDiffOn_partialU hS (n := j + 1) (by simpa [Nat.add_assoc] using hf)) hp

/-- An iterated frozen partial along a word, applied right to left, with `true`
for `u` and `false` for `v` (GTCONT-GAPS L.70). -/
noncomputable def wordPartial (S : Set (ℝ × ℝ)) : List Bool → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ
  | [], f => f
  | true :: w, f => partialU S (wordPartial S w f)
  | false :: w, f => partialV S (wordPartial S w f)

/-- Graph node GG-GOU (GTCONT-GAPS L.70): every letter of a derivative word
is exactly one of the two characteristic directions. -/
theorem word_counts (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp only [List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false),
      List.count_cons_of_ne (by decide : false ≠ true), List.length_cons] <;> omega

/-- Graph node GG-GOU (GTCONT-GAPS L.70; Step B): every derivative word up to
the regularity order equals its canonical `u`-then-`v` derivative. This makes the
"any order of the letters" clause explicit for the frozen within-domain operators. -/
theorem wordPartial_eq_canonical {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hint : S ⊆ closure (interior S)) (w : List Bool) {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f S) (hw : w.length ≤ k) :
    EqOn (wordPartial S w f)
      ((partialU S)^[w.count true] ((partialV S)^[w.count false] f)) S := by
  induction w with
  | nil => intro p _; rfl
  | cons b w ih =>
    have hw' : w.length ≤ k := by simpa using Nat.le_trans (Nat.le_succ w.length) hw
    have hnorm := ih hw'
    cases b with
    | true =>
      intro p hp
      simp only [wordPartial, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false),
        Function.iterate_succ_apply']
      exact Calc.partialU_congr hnorm hp
    | false =>
      intro p hp
      have hlen := word_counts w
      have hg : ContDiffOn ℝ (w.count true + 1 : ℕ) ((partialV S)^[w.count false] f) S :=
        Calc.contDiffOn_iterate_partialV hS (w.count false) (w.count true + 1)
          (hf.of_le (by norm_cast; simp only [List.length_cons] at hw; omega))
      have hc := iterate_partialU_partialV_comm hS hint (w.count true) hg hp
      simp only [wordPartial, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
        Function.iterate_succ_apply']
      exact (Calc.partialV_congr hnorm hp).trans hc.symm

/-- Graph node GG-GOU, conclusion (b) (GTCONT-GAPS L.90): the canonical
mixed formal relation for all orders within `k`, using the frozen operators. -/
theorem formal_mixed_relation {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hint : S ⊆ closure (interior S)) {k a b : ℕ} {f H : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f S) (hab : a + b + 2 ≤ k)
    (hbase : EqOn (partialU S (partialV S f)) H S) :
    EqOn ((partialU S)^[a + 1] ((partialV S)^[b + 1] f))
      ((partialU S)^[a] ((partialV S)^[b] H)) S := by
  have hV : ContDiffOn ℝ (b + 1 : ℕ) (partialV S f) S :=
    Calc.contDiffOn_partialV hS (hf.of_le (by norm_cast; omega))
  have hcomm := Calc.iterate_partialV_partialU_comm hS hint b hV
  have heq : EqOn (partialU S ((partialV S)^[b] (partialV S f)))
      ((partialV S)^[b] H) S := fun p hp =>
    (hcomm hp).symm.trans (Calc.iterate_partialV_congr b hbase hp)
  intro p hp
  simp only [Function.iterate_succ_apply]
  exact iterate_partialU_congr a heq hp

/-- Graph node GG-GOU, conclusion (b), in any order of the letters
(GTCONT-GAPS L.70, L.90): every mixed word of length at most `k` is the
corresponding derivative of the forcing after removing one `u` and one `v`. -/
theorem formal_word_relation {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hint : S ⊆ closure (interior S)) {k : ℕ} {f H : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f S) (hbase : EqOn (partialU S (partialV S f)) H S)
    (w : List Bool) (hu : 0 < w.count true) (hv : 0 < w.count false) (hw : w.length ≤ k) :
    EqOn (wordPartial S w f)
      ((partialU S)^[w.count true - 1] ((partialV S)^[w.count false - 1] H)) S := by
  have hc := word_counts w
  have hmix := formal_mixed_relation hS hint hf
    (a := w.count true - 1) (b := w.count false - 1) (by omega) hbase
  have heq := wordPartial_eq_canonical hS hint w hf hw
  intro p hp
  have h1 : w.count true - 1 + 1 = w.count true := by omega
  have h2 : w.count false - 1 + 1 = w.count false := by omega
  rw [h1, h2] at hmix
  exact (heq hp).trans (hmix hp)

end CriticalCollapse.GGGou2
