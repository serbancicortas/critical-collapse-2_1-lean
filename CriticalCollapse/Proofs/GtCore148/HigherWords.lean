module

public import CriticalCollapse.Proofs.GtCore148.HigherAlgebra
public import CriticalCollapse.Proofs.Gt10Ck.Derivatives
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set GtCt14 GGGou2 Loc4b

/-- Graph node GT-22#higher-order-induction:
concatenation of within-domain derivative words is composition. -/
theorem gt22_word_append (D : Set (ℝ × ℝ)) (w v : List Bool)
    (f : ℝ × ℝ → ℝ) :
    wordPartial D (w++v) f = wordPartial D w (wordPartial D v f) := by
  induction w with
  | nil => rfl
  | cons d w ih => cases d <;> simp only [List.cons_append,wordPartial,ih]

/-- Graph node GT-22#higher-order-induction:
every classical word restricts to a uniquely differentiable subdomain at its
available order. No extension or global regularity premise is used. -/
theorem gt22_words_subset {D Q : Set (ℝ × ℝ)} (hQD : Q ⊆ D)
    (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D) (w : List Bool)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ w.length f D) :
    EqOn (wordPartial Q w f) (wordPartial D w f) Q := by
  induction w with
  | nil => intro _ _; rfl
  | cons d w ih =>
    have hf' : ContDiffOn ℝ w.length f D := hf.of_le (by norm_cast; simp only [List.length_cons]; omega)
    have he := ih hf'
    have cW : ContDiffOn ℝ 1 (wordPartial D w f) D :=
      Gt10Ck.contDiffOn_wordPartial hD w 1
        (by simpa only [List.length_cons,Nat.add_comm 1] using hf)
    intro p hp
    cases d
    · change partialV Q (wordPartial Q w f) p = partialV D (wordPartial D w f) p
      rw [Calc.partialV_congr he hp]
      exact Model2.partialV_subset hQD hQ hp (cW.differentiableOn one_ne_zero p (hQD hp))
    · change partialU Q (wordPartial Q w f) p = partialU D (wordPartial D w f) p
      rw [Calc.partialU_congr he hp]
      exact Model2.partialU_subset hQD hQ hp (cW.differentiableOn one_ne_zero p (hQD hp))

/-- Graph node GT-22#higher-order-induction:
ordered derivative-word bounds give the landed finite classical jet bound. -/
theorem gt22_jetDist_of_words (n : ℕ) {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hb : ∀ w : List Bool, w.length ≤ n → ∀ p ∈ D, |wordPartial D w f p| ≤ C) :
    JetDist n D f (fun _ => 0) C := by
  induction n generalizing f with
  | zero => exact jetDist_zero_of_bound (hb [] (by simp))
  | succ n ih =>
    rw [jetDist_zero_succ]
    refine ⟨hb [] (by simp),?_,?_⟩
    · apply ih
      intro w hw p hp
      have he := hb (w++[true]) (by simpa using Nat.succ_le_succ hw) p hp
      simpa only [gt22_word_append,wordPartial] using he
    · apply ih
      intro w hw p hp
      have he := hb (w++[false]) (by simpa using Nat.succ_le_succ hw) p hp
      simpa only [gt22_word_append,wordPartial] using he

/-- Graph node GT-22#higher-order-induction:
original-D bounds on an arbitrary S provide classical jets on every uniquely
differentiable Q contained in S. This connects the local coefficient-algebra
lemmas to point past rectangles without requiring S itself to be open. -/
theorem gt22_jetDist_on_subdomain {D S Q : Set (ℝ × ℝ)}
    (hSD : S ⊆ D) (hQS : Q ⊆ S) (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D)
    (n : ℕ) {f : ℝ × ℝ → ℝ} {C : ℝ} (hf : ContDiffOn ℝ n f D)
    (hb : ∀ w : List Bool, w.length ≤ n → ∀ p ∈ S, |wordPartial D w f p| ≤ C) :
    JetDist n Q f (fun _ => 0) C := by
  apply gt22_jetDist_of_words n
  intro w hw p hp
  have cf : ContDiffOn ℝ w.length f D := hf.of_le (by exact_mod_cast hw)
  rw [gt22_words_subset (hQS.trans hSD) hQ hD w cf hp]
  exact hb w hw p (hQS hp)

/-- Graph node GT-22#higher-order-induction:
the landed jet bound controls every ordered frozen derivative word. -/
theorem gt22_words_of_jetDist {D : Set (ℝ × ℝ)} (w : List Bool)
    {n : ℕ} {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hj : JetDist n D f (fun _ => 0) C) (hw : w.length ≤ n) :
    ∀ p ∈ D, |wordPartial D w f p| ≤ C := by
  induction w using List.reverseRecOn generalizing n f with
  | nil =>
    intro p hp
    simpa only [wordPartial,sub_zero] using hj.zero p hp
  | append_singleton w d ih =>
    cases n with
    | zero => simp at hw
    | succ n =>
      have hw' : w.length ≤ n := by simpa using hw
      have hpd := hj.pd_zero d
      intro p hp
      have hb := ih hpd hw' p hp
      cases d <;> simpa only [gt22_word_append,wordPartial,pd,Bool.false_eq_true,ite_false,ite_true] using hb

end CriticalCollapse.GtCore148
