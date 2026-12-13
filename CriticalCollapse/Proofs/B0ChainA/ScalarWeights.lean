module

public import CriticalCollapse.Proofs.B0ChainA.H1
public import CriticalCollapse.Proofs.B0.Weight

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 Elem

/-- Graph node B0-HYP51: remove the square-root
radius from the second and third scalar bounds using the MONO cone lower bound.
The loss is the fixed numerical factor two, independent of the cone. -/
theorem hyp51_remove_sqrt {U r x C s : ℝ} (hU : 0 < U)
    (hr : U / 2 ≤ r) (hx : |Real.sqrt r * x| ≤ C * U ^ (s + 1/2)) :
    |x| ≤ (2*C) * U ^ s := by
  have hr0 : 0 ≤ r := by linarith
  have hSU := Real.sqrt_nonneg U
  have hSR := Real.sqrt_nonneg r
  have hU2 := Real.sq_sqrt hU.le
  have hr2 := Real.sq_sqrt hr0
  have hroot : Real.sqrt U ≤ 2 * Real.sqrt r := by nlinarith
  have he : U ^ (s+1/2) = U ^ s * Real.sqrt U := by
    rw [Real.rpow_add hU, Real.sqrt_eq_rpow]
  rw [abs_mul,abs_of_nonneg hSR,he] at hx
  have hh : Real.sqrt U * |x| ≤ Real.sqrt U * ((2*C)*U^s) := by
    calc
      _ ≤ 2 * (Real.sqrt r * |x|) := by nlinarith [abs_nonneg x]
      _ ≤ 2 * (C * (U ^ s * Real.sqrt U)) := mul_le_mul_of_nonneg_left hx (by norm_num)
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hU)).mp hh

/-- Graph node B0-HYP51: the source leading
u-asymptotic implies the required two-sided u-derivative comparison after a
threshold depending only on n and the source coefficient. No cone-dependent
constant is introduced. -/
theorem hyp51_du_comparison {n : ℕ} (hn : 4 ≤ n) {A : ℝ} (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ uIn : ℝ, |uIn| ≤ U → ∀ u ∈ Ico uIn 0, ∀ x : ℝ,
      |x - b0c n / (|u|)| ≤ A * |u| ^ (1-b0alpha n) →
        C⁻¹ * |u|⁻¹ ≤ |x| ∧ |x| ≤ C * |u|⁻¹ := by
  have hc := b0Par_c_pos n hn
  have hβ := (b0Par_two_sub_alpha n hn).2.1
  let U : ℝ := (b0c n / (2*A)) ^ (1 / (2-b0alpha n))
  let C : ℝ := max (2 / b0c n) (3*b0c n/2)
  have hU : 0 < U := Real.rpow_pos_of_pos (by positivity) _
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2 / b0c n) (le_max_left _ _)
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn hsmall u hu x hx
  have hu0 : 0 < |u| := abs_pos.mpr hu.2.ne
  have hle : |u| ≤ U := (by rw [abs_of_neg hu.2,abs_of_neg (hu.1.trans_lt hu.2)]; linarith [hu.1] : |u| ≤ |uIn|).trans hsmall
  have hpow : |u| ^ (2-b0alpha n) ≤ b0c n / (2*A) := by
    have hh := Real.rpow_le_rpow hu0.le hle hβ.le
    have he : U ^ (2-b0alpha n) = b0c n / (2*A) := by
      dsimp only [U]
      rw [← Real.rpow_mul (by positivity : 0 ≤ b0c n / (2*A)),
        one_div_mul_cancel hβ.ne',Real.rpow_one]
    exact hh.trans_eq he
  have herror : A * |u| ^ (1-b0alpha n) ≤ b0c n/2 * |u|⁻¹ := by
    apply (mul_le_mul_iff_left₀ hu0).mp
    rw [show A * |u| ^ (1-b0alpha n) * |u| =
      A * |u| ^ (2-b0alpha n) by
        rw [show 2-b0alpha n = (1-b0alpha n)+1 by ring,Real.rpow_add hu0,Real.rpow_one]; ring]
    rw [mul_assoc,inv_mul_cancel₀ hu0.ne',mul_one]
    have hh := mul_le_mul_of_nonneg_left hpow hA.le
    have he : A * (b0c n / (2*A)) = b0c n / 2 := by field_simp
    exact hh.trans_eq he
  have hmain : |b0c n / (|u|)| = b0c n * |u|⁻¹ := by
    rw [abs_of_pos (div_pos hc hu0),div_eq_mul_inv]
  have hlo := abs_sub_abs_le_abs_sub (b0c n / |u|) x
  rw [abs_sub_comm] at hlo
  have hup := abs_add_le (x-b0c n / |u|) (b0c n / |u|)
  rw [hmain] at hlo hup
  have hsmallerr := hx.trans herror
  have hxlo : b0c n/2 * |u|⁻¹ ≤ |x| := by linarith
  have hxup : |x| ≤ 3*b0c n/2 * |u|⁻¹ := by
    have he : x-b0c n / |u| + b0c n / |u| = x := by ring
    rw [he] at hup
    linarith
  refine ⟨?_, hxup.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hu0.le))⟩
  apply le_trans _ hxlo
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hu0.le)
  have hinv : C⁻¹ ≤ (2/b0c n)⁻¹ := inv_anti₀ (by positivity) (le_max_left _ _)
  simpa only [inv_div,inv_inv,one_div] using hinv

end CriticalCollapse.B0ChainA
