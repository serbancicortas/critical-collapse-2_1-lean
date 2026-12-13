module

public import CriticalCollapse.Proofs.P52gData2.EdgeBounds

@[expose] public section

namespace CriticalCollapse.P52gData

open Set

/-- Graph node P52G-DATAR (P52-GAPS L.157, derivative induction): a weighted
Leibniz sum preserves the sum of its derivative weights. -/
theorem datar_leibniz_weight {n u v : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (f g F G : ℕ → ℝ)
    (hF : ∀ i ≤ n, 0 ≤ F i) (_hG : ∀ i ≤ n, 0 ≤ G i)
    (hf : ∀ i ≤ n, |f i| ≤ F i * t ^ (i + u))
    (hg : ∀ i ≤ n, |g i| ≤ G i * t ^ (i + v)) :
    |∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * f i * g (n - i)| ≤
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * F i * G (n - i)) *
        t ^ (n + u + v) := by
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), |(n.choose i : ℝ) * f i * g (n - i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℝ) * F i * G (n - i)) * t ^ (n + u + v) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hni : n - i ≤ n := Nat.sub_le _ _
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ (n.choose i : ℝ) * (F i * t ^ (i + u)) *
            (G (n - i) * t ^ (n - i + v)) := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hf i hin) (Nat.cast_nonneg _))
            (hg (n - i) hni) (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hF i hin) (pow_nonneg ht _)))
        _ = ((n.choose i : ℝ) * F i * G (n - i)) *
            (t ^ (i + u) * t ^ (n - i + v)) := by ring
        _ = _ := by rw [← pow_add, show i + u + (n - i + v) = n + u + v by omega]
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- P52-GAPS L.157: constants in the induction obtained by differentiating
`q'' = a q' - b q`, when `a_j` has constant `L` and `b_j` has constant
`L² 2^j`. The first two constants come from the uniform ODE estimate. -/
noncomputable def radiusJetConstant (L D : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => D
  | n + 2 => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      (L * radiusJetConstant L D (n + 1 - i) +
        (L ^ 2 * 2 ^ i) * radiusJetConstant L D (n - i))
termination_by n => n
decreasing_by all_goals omega

/-- Graph node P52G-DATAR (P52-GAPS L.157): every recursive derivative
constant is nonnegative, independently of epsilon and the interval width. -/
theorem radiusJetConstant_nonneg {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (n : ℕ) :
    0 ≤ radiusJetConstant L D n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [radiusJetConstant]
    | 1 => simpa only [radiusJetConstant] using hD
    | n + 2 =>
      rw [radiusJetConstant]
      apply Finset.sum_nonneg
      intro i hi
      apply mul_nonneg (Nat.cast_nonneg _)
      exact add_nonneg (mul_nonneg hL (ih _ (by omega)))
        (mul_nonneg (by positivity) (ih _ (by omega)))

/-- Graph node P52G-DATAR (P52-GAPS L.157): differentiating the radius
equation n times gives the two finite Leibniz convolutions, using only
within-domain classical regularity. -/
theorem datar_commuted_radius {s : Set ℝ} {x : ℝ} {n : ℕ} {q a b : ℝ → ℝ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hq : ContDiffOn ℝ (n + 2 : ℕ) q s)
    (ha : ContDiffOn ℝ n a s) (hb : ContDiffOn ℝ n b s)
    (heq : EqOn (derivWithin (derivWithin q s) s)
      (a * derivWithin q s - b * q) s) :
    iteratedDerivWithin (n + 2) q s x =
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        iteratedDerivWithin i a s x * iteratedDerivWithin (n + 1 - i) q s x) -
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        iteratedDerivWithin i b s x * iteratedDerivWithin (n - i) q s x) := by
  have hqn : ContDiffOn ℝ n q s := hq.of_le (by norm_cast; omega)
  have hqd : ContDiffOn ℝ n (derivWithin q s) s :=
    hq.derivWithin hs (by norm_cast; omega)
  simp only [iteratedDerivWithin_succ']
  rw [iteratedDerivWithin_congr heq hx,
    iteratedDerivWithin_sub (f := a * derivWithin q s) (g := b * q)
      hx hs ((ha.mul hqd) x hx) ((hb.mul hqn) x hx),
    iteratedDerivWithin_mul (f := a) (g := derivWithin q s) hx hs (ha x hx) (hqd x hx),
    iteratedDerivWithin_mul (f := b) (g := q) hx hs (hb x hx) (hqn x hx)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [show n + 1 - i = (n - i) + 1 by omega, iteratedDerivWithin_succ']

end CriticalCollapse.P52gData
