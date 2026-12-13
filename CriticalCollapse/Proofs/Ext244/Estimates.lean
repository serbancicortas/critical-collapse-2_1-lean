module

public import CriticalCollapse.Proofs.Ext244.Weights
public import Mathlib.Data.Nat.Choose.Bounds

/- Reused from the partial analytic development, with source references and
within-domain conventions retained. -/

@[expose] public section
namespace CriticalCollapse.Ext244

/-- P52G-FB (P52-GAPS L90–99): the source Taylor coefficient
V^j/j! is at most one, and is at most V at every positive order. -/
theorem p52gFb_taylor_weight {V : ℝ} (hV : 0 ≤ V) (hV1 : V ≤ 1) (j : ℕ) :
    |V^j/(j.factorial:ℝ)| ≤ 1 ∧
      (1 ≤ j → |V^j/(j.factorial:ℝ)| ≤ V) := by
  have hf : (1:ℝ) ≤ (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfn : 0 < (j.factorial:ℝ) := by positivity
  rw [abs_of_nonneg (by positivity : 0 ≤ V^j/(j.factorial:ℝ))]
  constructor
  · apply (div_le_iff₀ hfn).mpr
    simpa only [one_mul] using (pow_le_one₀ hV hV1).trans hf
  · intro hj
    apply (div_le_iff₀ hfn).mpr
    calc
      V^j ≤ V := by simpa only [pow_one] using pow_le_pow_of_le_one hV hV1 (show 1 ≤ j by omega)
      _ ≤ V*(j.factorial:ℝ) := by nlinarith

/-- P52G-FB (source L2026–2031): a uniform binomial
majorant over every index appearing in the seven forcing contributions. -/
theorem p52gFb_binomial {k n : ℕ} (hn : n ≤ 2*k) (l : ℕ) :
    |(n.choose l:ℝ)| ≤ (2:ℝ)^(2*k) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have hb : n.choose l ≤ 2^(2*k) :=
    (Nat.choose_le_two_pow n l).trans (Nat.pow_le_pow_right (by omega) hn)
  exact_mod_cast hb

/-- P52G-FB (P52-GAPS L94–98): a product of two bounded
jets has the sum of their weights, with excess powers absorbed uniformly. -/
theorem p52gFb_jet_product {x a b A B E R S : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (ha : |a| ≤ R*x^A) (hb : |b| ≤ S*x^B) (he : E ≤ A+B) :
    |a*b| ≤ R*S*x^E := by
  rw [abs_mul]
  calc
    |a| * |b| ≤ (R*x^A)*(S*x^B) :=
      mul_le_mul ha hb (abs_nonneg _) (by positivity)
    _ = (R*S)*(x^A*x^B) := by ring
    _ ≤ (R*S)*x^E := mul_le_mul_of_nonneg_left
      (p52gFb_weight_product hx hx1 he) (mul_nonneg hR hS)

/-- P52G-FB (source L2026–2031): finite double sums cost
only the square of the uniform index bound; no point or exponent enters it. -/
theorem p52gFb_double_sum {α β : Type*} (s : Finset α) (t : α → Finset β)
    (f : α → β → ℝ) {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hs : s.card ≤ N) (ht : ∀ j ∈ s, (t j).card ≤ N)
    (hf : ∀ j ∈ s, ∀ l ∈ t j, |f j l| ≤ M) :
    |∑ j ∈ s, ∑ l ∈ t j, f j l| ≤ (N:ℝ)^2*M := by
  calc
    _ ≤ ∑ j ∈ s, |∑ l ∈ t j, f j l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ s, (N:ℝ)*M := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ l ∈ t j, |f j l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l ∈ t j, M := Finset.sum_le_sum (hf j hj)
        _ = ((t j).card:ℝ)*M := by simp
        _ ≤ (N:ℝ)*M := by gcongr; exact_mod_cast ht j hj
    _ = (s.card:ℝ)*((N:ℝ)*M) := by simp
    _ ≤ (N:ℝ)^2*M := by
      have hh : (s.card:ℝ) ≤ N := by exact_mod_cast hs
      calc
        _ ≤ (N:ℝ)*((N:ℝ)*M) := mul_le_mul_of_nonneg_right hh (by positivity)
        _ = _ := by ring

/-- P52G-FB (source L2026–2031): the triangle inequality
in precisely the source order of the seven forcing contributions. -/
theorem p52gFb_seven_terms (a b c d e f g : ℝ) :
    |a+b+c-d-e-f+g| ≤ |a|+|b|+|c|+|d|+|e|+|f|+|g| := by
  linarith [abs_add_le a b, abs_add_le (a+b) c, abs_sub (a+b+c) d,
    abs_sub (a+b+c-d) e, abs_sub (a+b+c-d-e) f,
    abs_add_le (a+b+c-d-e-f) g]

end CriticalCollapse.Ext244
