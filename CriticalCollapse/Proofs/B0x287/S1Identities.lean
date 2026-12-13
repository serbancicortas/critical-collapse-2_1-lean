module

public import CriticalCollapse.Proofs.B0x287.S1

@[expose] public section

namespace CriticalCollapse.B0x287

open Set B0

/-- Ordered partials d_u^a d_V^b, with the frozen within-domain derivatives;
. -/
noncomputable def mixedUV (R : Set (ℝ × ℝ)) (a b : ℕ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  reg41Along R true a (reg41Along R false b f)

section
variable {R : Set (ℝ × ℝ)} (hd : Reg41LocalDomain R R)

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.329-333): a pure coordinate
word of length j loses exactly j orders of finite within-domain regularity. -/
theorem s1Along_contDiff (b : Bool) (j k : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (j + k : ℕ) f R) :
    ContDiffOn ℝ k (reg41Along R b j f) R := by
  induction j generalizing k with
  | zero => simpa only [Nat.zero_add, reg41Along] using hf
  | succ j ih =>
    apply s1Partial_contDiff hd (k := k)
    exact ih (k + 1) (hf.of_le (by norm_cast; omega))

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.329-333): commute a single
u derivative through a pure V word, using only the finite regularity required. -/
theorem s1_moveU (j : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (j + 2 : ℕ) f R) :
    EqOn (partialU R (reg41Along R false (j + 1) f))
      (reg41Along R false j (partialU R (partialV R f))) R := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    have hf' : ContDiffOn ℝ (j + 2 : ℕ) f R := hf.of_le (by norm_cast; omega)
    have hg : ContDiffOn ℝ 2 (reg41Along R false (j + 1) f) R :=
      s1Along_contDiff hd false (j + 1) 2 hf
    have hcomm := s1Partial_comm hd hg true false
    have hind := reg41Local_partial_congr hd false (ih hf')
    simpa only [reg41Along, reg41Partial_true, reg41Partial_false] using hcomm.trans hind

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.329-333): the precise ordered
mixed-reduction identity for any solved scalar wave equation. -/
theorem s1_mixedReduction {k a b : ℕ} {f H : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f R) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ k)
    (he : EqOn (partialU R (partialV R f)) H R) :
    EqOn (mixedUV R a b f) (mixedUV R (a - 1) (b - 1) H) R := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have hmove := s1_moveU hd b (hf.of_le (by norm_cast; omega))
  have hsource := reg41Along_congr hd false b he
  have heq := reg41Along_congr hd true a (hmove.trans hsource)
  simpa only [mixedUV, Nat.add_sub_cancel, Nat.succ_eq_add_one,
    reg41Along_succ, reg41Partial_true] using heq

end

/-- Graph node B0-REG41#S1-mixed-to-pure,
all three displayed identities on Region II with only C3/C4 regularity. -/
theorem b0Reg41S1_identities {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {r l φ : ℝ × ℝ → ℝ}
    (hps : ContDiffOn ℝ 3 φ (toUV n '' B0.regionII n Λ uIn))
    (hls : ContDiffOn ℝ 3 l (toUV n '' B0.regionII n Λ uIn))
    (hrs : ContDiffOn ℝ 4 r (toUV n '' B0.regionII n Λ uIn))
    (heG : EqOn (partialU (toUV n '' B0.regionII n Λ uIn)
        (partialV (toUV n '' B0.regionII n Λ uIn) φ))
      (reg41G (toUV n '' B0.regionII n Λ uIn) r φ) (toUV n '' B0.regionII n Λ uIn))
    (heHL : EqOn (partialU (toUV n '' B0.regionII n Λ uIn)
        (partialV (toUV n '' B0.regionII n Λ uIn) l))
      (reg41HL (toUV n '' B0.regionII n Λ uIn) Λ l φ) (toUV n '' B0.regionII n Λ uIn))
    (heHR : EqOn (partialU (toUV n '' B0.regionII n Λ uIn)
        (partialV (toUV n '' B0.regionII n Λ uIn) r))
      (reg41HR Λ l r) (toUV n '' B0.regionII n Λ uIn)) :
    let R := toUV n '' B0.regionII n Λ uIn
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ 3 →
      EqOn (mixedUV R a b φ) (mixedUV R (a - 1) (b - 1) (reg41G R r φ)) R) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ 3 →
      EqOn (mixedUV R a b l) (mixedUV R (a - 1) (b - 1) (reg41HL R Λ l φ)) R) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ 4 →
      EqOn (mixedUV R a b r) (mixedUV R (a - 1) (b - 1) (reg41HR Λ l r)) R) := by
  intro R
  exact ⟨fun _ _ ha hb hab => s1_mixedReduction (s1Region_domain hn hΛ) hps ha hb hab heG,
    fun _ _ ha hb hab => s1_mixedReduction (s1Region_domain hn hΛ) hls ha hb hab heHL,
    fun _ _ ha hb hab => s1_mixedReduction (s1Region_domain hn hΛ) hrs ha hb hab heHR⟩

end CriticalCollapse.B0x287
