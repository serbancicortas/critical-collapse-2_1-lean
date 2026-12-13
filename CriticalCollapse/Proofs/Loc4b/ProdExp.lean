module

public import Mathlib
public import CriticalCollapse.Proofs.Loc4.Leibniz
public import CriticalCollapse.Proofs.Loc4b.Fubini

/-!
# LOC4-PROD, parts (P3) and (P4)

`|f|_i = max_{|β|=i} sup_D |∂^β f| Loc4.Leibniz` (P1), through
bounds on all `∂_ρ^a ∂_t^b f` with `a + b = i`, where `∂_ρ = partialU D`, `∂_t = partialV D` are the
frozen within-set partials (ρ-derivatives applied last).

* (P3) `e^ω`: induction on the order, peeling one derivative, `∂(e^ω) = e^ω ∂ω`, the Leibniz rule
  (P1) and the Bell recursion `𝔟_{n+1} = Σ binom(n,i) 𝔟_i`. This is Faà di Bruno over set
  partitions in recursive form.
* (P4) `Q = 1/R`: differentiate `R Q = 1` and use the ordered Bell recursion
  `𝔣_{n+1} = Σ_{i ≤ n} binom(n+1,i) 𝔣_i`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4b

open Set Finset Loc4

variable {D : Set (ℝ × ℝ)}

theorem partialU_eq_dirD : partialU D = dirD D (1, 0) := rfl

theorem partialV_eq_dirD : partialV D = dirD D (0, 1) := rfl

theorem mixD_congr (e₁ e₂ : ℝ × ℝ) (a b : ℕ) {u v : ℝ × ℝ → ℝ} (h : EqOn u v D) :
    EqOn (mixD D e₁ e₂ a b u) (mixD D e₁ e₂ a b v) D :=
  iterate_dirD_congr a (iterate_dirD_congr b h)

theorem dirD_const (e : ℝ × ℝ) (c : ℝ) : dirD D e (fun _ => c) = fun _ => 0 := by
  funext p; simp [dirD, fderivWithin_const_apply]

theorem iterate_dirD_zero (e : ℝ × ℝ) (n : ℕ) : (dirD D e)^[n] (fun _ => (0 : ℝ)) = fun _ => 0 :=
  Function.iterate_fixed (dirD_const e 0) n

theorem mixD_const (e₁ e₂ : ℝ × ℝ) {a b : ℕ} (hab : 1 ≤ a + b) (c : ℝ) :
    mixD D e₁ e₂ a b (fun _ => c) = fun _ => 0 := by
  rcases b with _ | b
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp only [mixD, Function.iterate_zero, id_eq, Function.iterate_succ_apply, dirD_const,
      iterate_dirD_zero]
  · simp only [mixD, Function.iterate_succ_apply, dirD_const, iterate_dirD_zero]

/-- Pointwise Leibniz bound with the order-0 term of the second factor removed:
`|∂^{a,b}(f g)(p) − ∂^{a,b} f(p) g(p)| ≤ Σ_{k < a+b} binom(a+b,k) A_k B_{a+b−k}`. -/
theorem mixD_mul_sub_bound (hs : UniqueDiffOn ℝ D) (e₁ e₂ : ℝ × ℝ) (a b : ℕ)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (a + b : ℕ) f D) (hg : ContDiffOn ℝ (a + b : ℕ) g D)
    {p : ℝ × ℝ} (hp : p ∈ D) (A B : ℕ → ℝ)
    (hA : ∀ c d : ℕ, c + d < a + b → |mixD D e₁ e₂ c d f p| ≤ A (c + d))
    (hB : ∀ c d : ℕ, 1 ≤ c + d → c + d ≤ a + b → |mixD D e₁ e₂ c d g p| ≤ B (c + d)) :
    |mixD D e₁ e₂ a b (fun q => f q * g q) p - mixD D e₁ e₂ a b f p * g p| ≤
      ∑ k ∈ range (a + b), ((a + b).choose k : ℝ) * A k * B (a + b - k) := by
  set P : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := fun cd cd' =>
    mixD D e₁ e₂ cd'.1 cd.1 f p * mixD D e₁ e₂ cd'.2 cd.2 g p with hP
  have hz : ∑ cd ∈ antidiagonal b, (b.choose cd.1 : ℝ) *
      ∑ cd' ∈ antidiagonal a, (a.choose cd'.1 : ℝ) *
        (if cd'.2 + cd.2 = 0 then P cd cd' else 0) = mixD D e₁ e₂ a b f p * g p := by
    rw [Finset.sum_eq_single (b, 0)]
    · rw [Finset.sum_eq_single (a, 0)]
      · simp [hP, mixD]
      · intro cd' hcd' hne
        have h1 : cd'.1 + cd'.2 = a := by simpa using hcd'
        have : cd'.2 ≠ 0 := by
          intro h0; apply hne; ext <;> simp_all
        simp [this]
      · intro h; exact absurd (by simp : ((a, 0) : ℕ × ℕ) ∈ antidiagonal a) h
    · intro cd hcd hne
      have h1 : cd.1 + cd.2 = b := by simpa using hcd
      have : cd.2 ≠ 0 := by
        intro h0; apply hne; ext <;> simp_all
      simp [this]
    · intro h; exact absurd (by simp : ((b, 0) : ℕ × ℕ) ∈ antidiagonal b) h
  have hsplit : mixD D e₁ e₂ a b (fun q => f q * g q) p - mixD D e₁ e₂ a b f p * g p =
      ∑ cd ∈ antidiagonal b, (b.choose cd.1 : ℝ) *
        ∑ cd' ∈ antidiagonal a, (a.choose cd'.1 : ℝ) *
          (if cd'.2 + cd.2 = 0 then 0 else P cd cd') := by
    rw [mixD_mul hs e₁ e₂ a b hf hg hp, ← hz, ← sum_sub_distrib]
    refine sum_congr rfl fun cd _ => ?_
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun cd' _ => ?_
    rw [← mul_sub]
    congr 1
    split_ifs <;> simp [hP]
  set h : ℕ → ℝ := fun k => if k < a + b then A k * B (a + b - k) else 0 with hh
  rw [hsplit]
  calc _ ≤ ∑ cd ∈ antidiagonal b, (b.choose cd.1 : ℝ) *
        ∑ cd' ∈ antidiagonal a, (a.choose cd'.1 : ℝ) * h (cd'.1 + cd.1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun cd hcd => ?_)
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun cd' hcd' => ?_)
        have h1 : cd.1 + cd.2 = b := by simpa using hcd
        have h2 : cd'.1 + cd'.2 = a := by simpa using hcd'
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        by_cases hzero : cd'.2 + cd.2 = 0
        · rw [ite_eq_left hzero, abs_zero, hh]
          simp only
          rw [ite_eq_right (by omega)]
        · rw [ite_eq_right hzero, hh]
          simp only
          rw [ite_eq_left (by omega), hP]
          simp only
          rw [abs_mul]
          have hX := hA cd'.1 cd.1 (by omega)
          have hY := hB cd'.2 cd.2 (by omega) (by omega)
          rw [show a + b - (cd'.1 + cd.1) = cd'.2 + cd.2 by omega]
          exact mul_le_mul hX hY (abs_nonneg _) ((abs_nonneg _).trans hX)
    _ = ∑ k ∈ range (a + b + 1), ((a + b).choose k : ℝ) * h k := vandermonde_regroup a b h
    _ = _ := by
        rw [sum_range_succ, hh]
        simp only [lt_irrefl, ite_false, mul_zero, add_zero]
        refine sum_congr rfl fun k hk => ?_
        rw [ite_eq_left (mem_range.1 hk)]; ring

/-- `∂_e (e^ω) = e^ω ∂_e ω` within `D`. -/
theorem dirD_exp (hs : UniqueDiffOn ℝ D) (e : ℝ × ℝ) {ω : ℝ × ℝ → ℝ}
    (hω : DifferentiableOn ℝ ω D) :
    EqOn (dirD D e (fun q => Real.exp (ω q))) (fun q => Real.exp (ω q) * dirD D e ω q) D := by
  intro p hp
  have h := ((hω p hp).hasFDerivWithinAt).exp
  simp only [dirD, h.fderivWithin (hs p hp)]
  simp

/-- One peeling step for `E = e^ω`: for `a + b = j + 1`,
`|∂_ρ^a ∂_t^b e^ω| ≤ Σ_{k ≤ j} binom(j,k) A_k W_{j+1−k}`, where `A` bounds the derivatives of
`e^ω` of order `≤ j` and `W` those of `ω` of orders `1..j+1`. -/
theorem exp_peel_bound (hs : UniqueDiffOn ℝ D) {ω : ℝ × ℝ → ℝ} (j : ℕ)
    (hω : ContDiffOn ℝ (j + 1 : ℕ) ω D) (A W : ℕ → ℝ)
    (hA : ∀ c d : ℕ, c + d ≤ j → ∀ q ∈ D,
      |(partialU D)^[c] ((partialV D)^[d] (fun q => Real.exp (ω q))) q| ≤ A (c + d))
    (hW : ∀ c d : ℕ, 1 ≤ c + d → c + d ≤ j + 1 → ∀ q ∈ D,
      |(partialU D)^[c] ((partialV D)^[d] ω) q| ≤ W (c + d)) :
    ∀ a b : ℕ, a + b = j + 1 → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (fun q => Real.exp (ω q))) p| ≤
        ∑ k ∈ range (j + 1), (j.choose k : ℝ) * A k * W (j + 1 - k) := by
  intro a b hab p hp
  have hωj : ContDiffOn ℝ (j : ℕ) ω D := hω.of_le (by exact_mod_cast Nat.le_succ j)
  have hE : ContDiffOn ℝ (j : ℕ) (fun q => Real.exp (ω q)) D := hωj.exp
  have hdiff : DifferentiableOn ℝ ω D := hω.differentiableOn (by simp)
  have hsum : ∑ k ∈ range (j + 1), (j.choose k : ℝ) * A k * W (j - k + 1) =
      ∑ k ∈ range (j + 1), (j.choose k : ℝ) * A k * W (j + 1 - k) :=
    sum_congr rfl fun k hk => by rw [show j - k + 1 = j + 1 - k by simp at hk; omega]
  rcases b with _ | b
  · -- `b = 0`: peel a `ρ`-derivative
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have ha : a = j := by omega
    subst ha
    have hG : ContDiffOn ℝ (a : ℕ) (dirD D (1, 0) ω) D := contDiffOn_dirD hs hω
    have key := mixD_mul_bound hs (1, 0) (1, 0) a hE hG A (fun m => W (m + 1))
      (fun c d hcd q hq => by
        have := hA (c + d) 0 (by omega) q hq
        simp only [partialU_eq_dirD, Function.iterate_zero, id_eq] at this
        unfold mixD
        rw [← Function.iterate_add_apply]
        exact this)
      (fun c d hcd q hq => by
        have := hW (c + d + 1) 0 (by omega) (by omega) q hq
        simp only [partialU_eq_dirD, Function.iterate_zero, id_eq] at this
        unfold mixD
        rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply,
          show c + (d + 1) = c + d + 1 by omega]
        exact this)
      a 0 (by omega) p hp
    have heq : (partialU D)^[a + 1] ((partialV D)^[0] (fun q => Real.exp (ω q))) p =
        mixD D (1, 0) (1, 0) a 0 (fun q => Real.exp (ω q) * dirD D (1, 0) ω q) p := by
      have := mixD_congr (1, 0) (1, 0) a 0 (dirD_exp hs (1, 0) hdiff) hp
      rw [← this]
      simp only [mixD, Function.iterate_zero, id_eq, Function.iterate_succ_apply]
      rfl
    rw [heq, ← hsum]
    exact key
  · -- `b ≥ 1`: peel a `t`-derivative
    have hG : ContDiffOn ℝ (j : ℕ) (dirD D (0, 1) ω) D := contDiffOn_dirD hs hω
    have key := mixD_mul_bound hs (1, 0) (0, 1) j hE hG A (fun m => W (m + 1))
      (fun c d hcd q hq => hA c d hcd q hq)
      (fun c d hcd q hq => by
        have := hW c (d + 1) (by omega) (by omega) q hq
        simp only [partialU_eq_dirD, partialV_eq_dirD] at this
        rw [Function.iterate_succ_apply, show c + (d + 1) = c + d + 1 by omega] at this
        exact this)
      a b (by omega) p hp
    have heq : (partialU D)^[a] ((partialV D)^[b + 1] (fun q => Real.exp (ω q))) p =
        mixD D (1, 0) (0, 1) a b (fun q => Real.exp (ω q) * dirD D (0, 1) ω q) p := by
      have := mixD_congr (1, 0) (0, 1) a b (dirD_exp hs (0, 1) hdiff) hp
      rw [← this]
      simp only [mixD, Function.iterate_succ_apply]
      rfl
    rw [heq, ← hsum]
    exact key

/-- (P3), all orders `i ≤ N` at once: if `ω ∈ C^N(D)`, `e^ω ≤ 2` and all derivatives of `ω` of
order `≤ N` are bounded by `L ≥ 1`, then `|∂_ρ^a ∂_t^b e^ω| ≤ 2 𝔟_{a+b} L^{a+b}` for `a+b ≤ N`. -/
theorem exp_bound_le (hs : UniqueDiffOn ℝ D) {ω : ℝ × ℝ → ℝ} (N : ℕ)
    (hω : ContDiffOn ℝ (N : ℕ) ω D) {L : ℝ} (hL : 1 ≤ L)
    (hexp : ∀ q ∈ D, Real.exp (ω q) ≤ 2)
    (hωL : ∀ a b : ℕ, a + b ≤ N → ∀ q ∈ D, |(partialU D)^[a] ((partialV D)^[b] ω) q| ≤ L) :
    ∀ i ≤ N, ∀ a b : ℕ, a + b = i → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (fun q => Real.exp (ω q))) p| ≤
        2 * (i.bell : ℝ) * L ^ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hiN a b hab p hp
    rcases i with _ | j
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      simp only [Function.iterate_zero, id_eq, Nat.bell_zero, Nat.cast_one, pow_zero, mul_one]
      rw [abs_of_pos (Real.exp_pos _)]
      exact hexp p hp
    · have hL0 : 0 ≤ L := by linarith
      have key := exp_peel_bound hs j (hω.of_le (by exact_mod_cast hiN))
        (fun k => 2 * (k.bell : ℝ) * L ^ k) (fun _ => L)
        (fun c d hcd q hq => ih (c + d) (by omega) (by omega) c d rfl q hq)
        (fun c d _ hcd q hq => hωL c d (by omega) q hq) a b hab p hp
      refine key.trans ?_
      calc ∑ k ∈ range (j + 1), (j.choose k : ℝ) * (2 * (k.bell : ℝ) * L ^ k) * L
          ≤ ∑ k ∈ range (j + 1), (j.choose k : ℝ) * (2 * (k.bell : ℝ) * L ^ (j + 1)) := by
            refine sum_le_sum fun k hk => ?_
            have hk' : k + 1 ≤ j + 1 := by simp at hk; omega
            have : L ^ k * L ≤ L ^ (j + 1) := by
              rw [← pow_succ]; exact pow_le_pow_right₀ hL hk'
            have hc : (0 : ℝ) ≤ j.choose k * (2 * k.bell) := by positivity
            calc (j.choose k : ℝ) * (2 * (k.bell : ℝ) * L ^ k) * L
                = (j.choose k * (2 * k.bell)) * (L ^ k * L) := by ring
              _ ≤ (j.choose k * (2 * k.bell)) * L ^ (j + 1) :=
                  mul_le_mul_of_nonneg_left this hc
              _ = _ := by ring
        _ = 2 * ((j + 1).bell : ℝ) * L ^ (j + 1) := by
            rw [bell_rec j]
            push_cast
            rw [mul_sum, sum_mul]
            exact sum_congr rfl fun k _ => by ring

/-- Graph node LOC4-PROD, part (P3), first clause: let `L ≥ 1`, `j ≥ 1`,
`ω ∈ C^{j−1}(D)` with `e^ω ≤ 2` and `‖ω‖_{C^{j−1}} ≤ L` (every `∂_ρ^a ∂_t^b ω`, `a+b ≤ j−1`,
bounded by `L` on `D`). Then `|e^ω|_i ≤ 2 𝔟_i L^i` for `i ≤ j−1`, i.e.
`|∂_ρ^a ∂_t^b e^ω| ≤ 2 𝔟_{a+b} L^{a+b}` on `D` for `a+b ≤ j−1`. -/
theorem loc4Prod_exp_low (hs : UniqueDiffOn ℝ D) {L : ℝ} (hL : 1 ≤ L) (j : ℕ) (_hj : 1 ≤ j)
    {ω : ℝ × ℝ → ℝ} (hω : ContDiffOn ℝ (j - 1 : ℕ) ω D)
    (hexp : ∀ q ∈ D, Real.exp (ω q) ≤ 2)
    (hωL : ∀ a b : ℕ, a + b ≤ j - 1 → ∀ q ∈ D, |(partialU D)^[a] ((partialV D)^[b] ω) q| ≤ L) :
    ∀ a b : ℕ, a + b ≤ j - 1 → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (fun q => Real.exp (ω q))) p| ≤
        2 * ((a + b).bell : ℝ) * L ^ (a + b) :=
  fun a b hab p hp => exp_bound_le hs (j - 1) hω hL hexp hωL (a + b) hab a b rfl p hp

/-- Graph node LOC4-PROD, part (P3), top clause: let `L ≥ 1`, `j ≥ 1`,
`ω ∈ C^j(D)` with `e^ω ≤ 2` and `‖ω‖_{C^{j−1}} ≤ L`, and let `W_j` bound `|ω|_j` (every
`∂_ρ^a ∂_t^b ω` with `a+b = j`). Then `|e^ω|_j ≤ 2|ω|_j + 2 𝔟_j L^j`, i.e.
`|∂_ρ^a ∂_t^b e^ω| ≤ 2 W_j + 2 𝔟_j L^j` on `D` for `a+b = j`. -/
theorem loc4Prod_exp_top (hs : UniqueDiffOn ℝ D) {L : ℝ} (hL : 1 ≤ L) (j : ℕ) (hj : 1 ≤ j)
    {ω : ℝ × ℝ → ℝ} (hω : ContDiffOn ℝ (j : ℕ) ω D)
    (hexp : ∀ q ∈ D, Real.exp (ω q) ≤ 2)
    (hωL : ∀ a b : ℕ, a + b ≤ j - 1 → ∀ q ∈ D, |(partialU D)^[a] ((partialV D)^[b] ω) q| ≤ L)
    (Wj : ℝ) (hωj : ∀ a b : ℕ, a + b = j → ∀ q ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] ω) q| ≤ Wj) :
    ∀ a b : ℕ, a + b = j → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (fun q => Real.exp (ω q))) p| ≤
        2 * Wj + 2 * (j.bell : ℝ) * L ^ j := by
  intro a b hab p hp
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hL0 : 0 ≤ L := by linarith
  have low := exp_bound_le hs j (hω.of_le (by exact_mod_cast Nat.le_succ j)) hL hexp
    (fun a b h q hq => hωL a b (by omega) q hq)
  have key := exp_peel_bound hs j hω (fun k => 2 * (k.bell : ℝ) * L ^ k)
    (fun m => if m = j + 1 then Wj else L)
    (fun c d hcd q hq => low (c + d) hcd c d rfl q hq)
    (fun c d _ hcd q hq => by
      by_cases hm : c + d = j + 1
      · rw [ite_eq_left hm]; exact hωj c d hm q hq
      · rw [ite_eq_right hm]; exact hωL c d (by omega) q hq) a b hab p hp
  refine key.trans ?_
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.bell_zero, pow_zero, mul_one, one_mul,
    Nat.sub_zero, ite_true]
  have hrest : ∑ k ∈ range j, (j.choose (k + 1) : ℝ) * (2 * ((k + 1).bell : ℝ) * L ^ (k + 1)) *
      (if j + 1 - (k + 1) = j + 1 then Wj else L) ≤ 2 * ((j + 1).bell : ℝ) * L ^ (j + 1) := by
    calc _ ≤ ∑ k ∈ range j, (j.choose (k + 1) : ℝ) * (2 * ((k + 1).bell : ℝ) * L ^ (j + 1)) := by
          refine sum_le_sum fun k hk => ?_
          have hk' : k < j := by simpa using hk
          rw [ite_eq_right (by omega)]
          have : L ^ (k + 1) * L ≤ L ^ (j + 1) := by
            rw [← pow_succ]; exact pow_le_pow_right₀ hL (by omega)
          have hc : (0 : ℝ) ≤ j.choose (k + 1) * (2 * (k + 1).bell) := by positivity
          calc (j.choose (k + 1) : ℝ) * (2 * ((k + 1).bell : ℝ) * L ^ (k + 1)) * L
              = (j.choose (k + 1) * (2 * (k + 1).bell)) * (L ^ (k + 1) * L) := by ring
            _ ≤ (j.choose (k + 1) * (2 * (k + 1).bell)) * L ^ (j + 1) :=
                mul_le_mul_of_nonneg_left this hc
            _ = _ := by ring
      _ ≤ ∑ k ∈ range (j + 1), (j.choose k : ℝ) * (2 * (k.bell : ℝ) * L ^ (j + 1)) := by
          rw [sum_range_succ' _ j]
          have : (0 : ℝ) ≤ (j.choose 0 : ℝ) * (2 * ((0 : ℕ).bell : ℝ) * L ^ (j + 1)) := by
            positivity
          linarith
      _ = 2 * ((j + 1).bell : ℝ) * L ^ (j + 1) := by
          rw [bell_rec j]
          push_cast
          rw [mul_sum, sum_mul]
          exact sum_congr rfl fun k _ => by ring
  linarith

/-- Graph node LOC4-PROD, part (P4): let `L ≥ 1`, `j ≥ 1`, `R ∈ C^j(D)` with
`R ≥ 1/2` and `‖R‖_{C^j} ≤ L` (every `∂_ρ^a ∂_t^b R`, `a+b ≤ j`, bounded by `L` on `D`), and
`Q = 1/R`. Then `|Q|_i ≤ 2^{i+1} 𝔣_i L^i` for `i ≤ j`, i.e.
`|∂_ρ^a ∂_t^b Q| ≤ 2^{a+b+1} 𝔣_{a+b} L^{a+b}` on `D` for `a+b ≤ j`. -/
theorem loc4Prod_inv (hs : UniqueDiffOn ℝ D) {L : ℝ} (hL : 1 ≤ L) (j : ℕ) (_hj : 1 ≤ j)
    {R : ℝ × ℝ → ℝ} (hR : ContDiffOn ℝ (j : ℕ) R D) (hRhalf : ∀ q ∈ D, 1 / 2 ≤ R q)
    (hRL : ∀ a b : ℕ, a + b ≤ j → ∀ q ∈ D, |(partialU D)^[a] ((partialV D)^[b] R) q| ≤ L) :
    ∀ a b : ℕ, a + b ≤ j → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (fun q => (R q)⁻¹)) p| ≤
        2 ^ (a + b + 1) * (Loc4.fubini (a + b) : ℝ) * L ^ (a + b) := by
  have hRpos : ∀ q ∈ D, 0 < R q := fun q hq => by linarith [hRhalf q hq]
  have hQ : ContDiffOn ℝ (j : ℕ) (fun q => (R q)⁻¹) D :=
    hR.inv fun q hq => (hRpos q hq).ne'
  have hL0 : 0 ≤ L := by linarith
  suffices H : ∀ i ≤ j, ∀ a b : ℕ, a + b = i → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (fun q => (R q)⁻¹)) p| ≤
        2 ^ (i + 1) * (Loc4.fubini i : ℝ) * L ^ i from
    fun a b hab p hp => H (a + b) hab a b rfl p hp
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hij a b hab p hp
    rcases i with _ | i
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      simp only [Function.iterate_zero, id_eq, zero_add, pow_one, Loc4.fubini,
        Finset.sum_range_one, Nat.stirlingSecond_zero, Nat.factorial_zero, mul_one,
        Nat.cast_one, pow_zero]
      rw [abs_of_pos (inv_pos.2 (hRpos p hp))]
      have := hRhalf p hp
      rw [inv_le_comm₀ (hRpos p hp) (by norm_num)]
      linarith
    · have hab' : a + b = i + 1 := hab
      have key := mixD_mul_sub_bound hs (1, 0) (0, 1) a b (f := fun q => (R q)⁻¹) (g := R)
        (by rw [hab']; exact hQ.of_le (by exact_mod_cast hij))
        (by rw [hab']; exact hR.of_le (by exact_mod_cast hij)) hp
        (fun k => 2 ^ (k + 1) * (Loc4.fubini k : ℝ) * L ^ k) (fun _ => L)
        (fun c d hcd => ih (c + d) (by omega) (by omega) c d rfl p hp)
        (fun c d _ hcd => hRL c d (by omega) p hp)
      have hone : EqOn (fun q => (R q)⁻¹ * R q) (fun _ => (1 : ℝ)) D :=
        fun q hq => inv_mul_cancel₀ (hRpos q hq).ne'
      have h0 : mixD D (1, 0) (0, 1) a b (fun q => (R q)⁻¹ * R q) p = 0 := by
        rw [mixD_congr (1, 0) (0, 1) a b hone hp, mixD_const (1, 0) (0, 1) (by omega)]
      rw [h0, zero_sub, abs_neg, abs_mul, abs_of_pos (hRpos p hp)] at key
      set X := |(partialU D)^[a] ((partialV D)^[b] (fun q => (R q)⁻¹)) p| with hX
      have hXeq : |mixD D (1, 0) (0, 1) a b (fun q => (R q)⁻¹) p| = X := rfl
      rw [hXeq, hab'] at key
      have hsum : ∑ k ∈ range (i + 1), ((i + 1).choose k : ℝ) *
            (2 ^ (k + 1) * (Loc4.fubini k : ℝ) * L ^ k) * L ≤
          2 ^ (i + 1) * L ^ (i + 1) * ∑ k ∈ range (i + 1), ((i + 1).choose k : ℝ) * Loc4.fubini k := by
        rw [mul_sum]
        refine sum_le_sum fun k hk => ?_
        have hk' : k < i + 1 := by simpa using hk
        have h1 : L ^ k * L ≤ L ^ (i + 1) := by
          rw [← pow_succ]; exact pow_le_pow_right₀ hL (by omega)
        have h2 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hc : (0 : ℝ) ≤ (i + 1).choose k * Loc4.fubini k := by positivity
        calc ((i + 1).choose k : ℝ) * (2 ^ (k + 1) * (Loc4.fubini k : ℝ) * L ^ k) * L
            = ((i + 1).choose k * Loc4.fubini k) * (2 ^ (k + 1) * (L ^ k * L)) := by ring
          _ ≤ ((i + 1).choose k * Loc4.fubini k) * (2 ^ (i + 1) * L ^ (i + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ hc
              exact mul_le_mul h2 h1 (by positivity) (by positivity)
          _ = _ := by ring
      have hfub : ∑ k ∈ range (i + 1), ((i + 1).choose k : ℝ) * Loc4.fubini k =
          (Loc4.fubini (i + 1) : ℝ) := by
        rw [fubini_rec i]; push_cast; rfl
      rw [hfub] at hsum
      have hRp := hRhalf p hp
      have hX0 : 0 ≤ X := abs_nonneg _
      have : X * (1 / 2) ≤ X * R p := mul_le_mul_of_nonneg_left hRp hX0
      calc X ≤ 2 * (2 ^ (i + 1) * L ^ (i + 1) * (Loc4.fubini (i + 1) : ℝ)) := by nlinarith
        _ = 2 ^ (i + 1 + 1) * (Loc4.fubini (i + 1) : ℝ) * L ^ (i + 1) := by ring

end Loc4b
end CriticalCollapse
