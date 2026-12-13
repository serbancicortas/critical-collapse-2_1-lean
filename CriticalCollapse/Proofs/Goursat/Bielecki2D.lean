module

public import Mathlib

@[expose] public section

/-!
# A two-dimensional Bielecki (weighted sup-norm) lemma on a characteristic rectangle

Infrastructure for graph node GT-17 ( §2.8, L.613-624,
step 4: "2D Bielecki argument"). A nonnegative continuous function `w` on an oriented closed
rectangle `uIcc u₀ u₁ ×ˢ uIcc v₀ v₁` (any of the four quadrants at the corner `(u₀, v₀)`) that is
bounded by `K` times the sum of its oriented line integrals along the two null directions from the
edges through the corner vanishes identically. The proof is the weighted-sup argument of GT-17
step 4 with weight `exp (-λ (|u-u₀| + |v-v₀|))`, `λ = 2K + 1`.
-/

namespace CriticalCollapse
namespace Goursat

open Set MeasureTheory intervalIntegral

/-- The exponential primitive bound: `|∫_a^x e^{λ|y-a|} dy| ≤ e^{λ|x-a|}/λ` for `λ > 0`,
for either orientation of `[a, x]`. -/
lemma abs_integral_exp_abs_le (a x : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    |∫ y in a..x, Real.exp (lam * |y - a|)| ≤ Real.exp (lam * |x - a|) / lam := by
  rcases le_total a x with hax | hxa
  · have hcongr : ∫ y in a..x, Real.exp (lam * |y - a|) =
        ∫ y in a..x, Real.exp (lam * (y - a)) := by
      refine integral_congr fun y hy => ?_
      rw [uIcc_of_le hax] at hy
      simp only [abs_of_nonneg (sub_nonneg.mpr hy.1)]
    have hderiv : ∀ y ∈ uIcc a x, HasDerivAt (fun y => Real.exp (lam * (y - a)) / lam)
        (Real.exp (lam * (y - a))) y := by
      intro y _
      have h1 : HasDerivAt (fun y => lam * (y - a)) lam y := by
        simpa using ((hasDerivAt_id y).sub_const a).const_mul lam
      have h2 := (h1.exp).div_const lam
      convert h2 using 1
      field_simp
    rw [hcongr, integral_eq_sub_of_hasDerivAt hderiv
      (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [abs_of_nonneg (sub_nonneg.mpr hax), sub_self, mul_zero, Real.exp_zero]
    have hpos : 0 ≤ Real.exp (lam * (x - a)) / lam - 1 / lam := by
      rw [← sub_div]
      apply div_nonneg _ hlam.le
      have : 0 ≤ lam * (x - a) := mul_nonneg hlam.le (sub_nonneg.mpr hax)
      linarith [Real.add_one_le_exp (lam * (x - a))]
    rw [abs_of_nonneg hpos]
    have : 0 ≤ 1 / lam := by positivity
    linarith
  · have hcongr : ∫ y in a..x, Real.exp (lam * |y - a|) =
        ∫ y in a..x, Real.exp (lam * (a - y)) := by
      refine integral_congr fun y hy => ?_
      rw [uIcc_of_ge hxa] at hy
      simp only [abs_of_nonpos (sub_nonpos.mpr hy.2), neg_sub]
    have hderiv : ∀ y ∈ uIcc a x, HasDerivAt (fun y => -(Real.exp (lam * (a - y)) / lam))
        (Real.exp (lam * (a - y))) y := by
      intro y _
      have h1 : HasDerivAt (fun y => lam * (a - y)) (-lam) y := by
        simpa using ((hasDerivAt_id y).const_sub a).const_mul lam
      have h2 := ((h1.exp).div_const lam).neg
      convert h2 using 1
      field_simp
    rw [hcongr, integral_eq_sub_of_hasDerivAt hderiv
      (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [abs_of_nonpos (sub_nonpos.mpr hxa), neg_sub, sub_self, mul_zero, Real.exp_zero]
    have hpos : 0 ≤ -(1 / lam) - -(Real.exp (lam * (a - x)) / lam) := by
      rw [neg_sub_neg, ← sub_div]
      apply div_nonneg _ hlam.le
      have : 0 ≤ lam * (a - x) := mul_nonneg hlam.le (sub_nonneg.mpr hxa)
      linarith [Real.add_one_le_exp (lam * (a - x))]
    rw [abs_sub_comm, abs_of_nonneg hpos]
    have : 0 ≤ 1 / lam := by positivity
    linarith

/-- The Bielecki line-integral bound: if `w ≤ N e^{λ|y-a|} c` on the oriented interval from `a`
to `x`, then `|∫_a^x w| ≤ N c e^{λ|x-a|}/λ`. -/
lemma abs_integral_le_of_le_exp {w : ℝ → ℝ} {a x N c lam : ℝ} (hlam : 0 < lam) (hN : 0 ≤ N)
    (hc : 0 ≤ c) (hw0 : ∀ y ∈ uIcc a x, 0 ≤ w y)
    (hw : ∀ y ∈ uIcc a x, w y ≤ N * c * Real.exp (lam * |y - a|)) :
    |∫ y in a..x, w y| ≤ N * c * (Real.exp (lam * |x - a|) / lam) := by
  have h1 : ‖∫ y in a..x, w y‖ ≤ |∫ y in a..x, N * c * Real.exp (lam * |y - a|)| := by
    apply norm_integral_le_abs_of_norm_le
    · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall ?_)
      intro y hy
      have hy' : y ∈ uIcc a x := uIoc_subset_uIcc hy
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 y hy')]
      exact hw y hy'
    · apply Continuous.intervalIntegrable; fun_prop
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (mul_nonneg hN hc)]
  exact mul_le_mul_of_nonneg_left (abs_integral_exp_abs_le a x hlam) (mul_nonneg hN hc)

/-- **Two-dimensional Bielecki lemma** (GT-17 step 4). Let
`R = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁` (a closed rectangle in any quadrant at the corner `(u₀, v₀)`) and
let `w ≥ 0` be continuous on `R` with
`w(u,v) ≤ K (|∫_{u₀}^u w(·,v)| + |∫_{v₀}^v w(u,·)|)` on `R`. Then `w = 0` on `R`. -/
theorem bielecki2D_eq_zero {u₀ u₁ v₀ v₁ K : ℝ} {w : ℝ × ℝ → ℝ} (hK : 0 ≤ K)
    (hcont : ContinuousOn w (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hnonneg : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 ≤ w p)
    (hbound : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      w p ≤ K * (|∫ x in u₀..p.1, w (x, p.2)| + |∫ y in v₀..p.2, w (p.1, y)|)) :
    ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, w p = 0 := by
  set R := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ with hR
  set lam : ℝ := 2 * K + 1 with hlam_def
  have hlam : 0 < lam := by positivity
  let ψ : ℝ × ℝ → ℝ := fun p => Real.exp (-(lam * (|p.1 - u₀| + |p.2 - v₀|))) * w p
  have hRc : IsCompact R := isCompact_uIcc.prod isCompact_uIcc
  have hRne : R.Nonempty := ⟨(u₀, v₀), left_mem_uIcc, left_mem_uIcc⟩
  have hψc : ContinuousOn ψ R := by
    apply ContinuousOn.mul _ hcont
    exact (Continuous.continuousOn (by fun_prop))
  obtain ⟨pm, hpmR, hpm⟩ := hRc.exists_isMaxOn hRne hψc
  set N := ψ pm with hN_def
  have hψle : ∀ p ∈ R, ψ p ≤ N := fun p hp => hpm hp
  have hN0 : 0 ≤ N := mul_nonneg (Real.exp_pos _).le (hnonneg pm hpmR)
  -- pointwise: `w p ≤ N e^{λ(|u-u₀|+|v-v₀|)}`
  have hwle : ∀ p ∈ R, w p ≤ N * Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|)) := by
    intro p hp
    have h := hψle p hp
    have he : Real.exp (-(lam * (|p.1 - u₀| + |p.2 - v₀|))) *
        Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|)) = 1 := by
      rw [← Real.exp_add]; simp
    calc w p = (Real.exp (-(lam * (|p.1 - u₀| + |p.2 - v₀|))) * w p) *
          Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|)) := by
            rw [mul_comm (Real.exp _) (w p), mul_assoc, he, mul_one]
      _ ≤ N * Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|)) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  -- the weighted bound `ψ p ≤ (2K/λ) N`
  have hψbound : ∀ p ∈ R, ψ p ≤ (2 * K / lam) * N := by
    intro p hp
    obtain ⟨hpu, hpv⟩ := hp
    have hsubu : uIcc u₀ p.1 ⊆ uIcc u₀ u₁ := uIcc_subset_uIcc left_mem_uIcc hpu
    have hsubv : uIcc v₀ p.2 ⊆ uIcc v₀ v₁ := uIcc_subset_uIcc left_mem_uIcc hpv
    have hI1 : |∫ x in u₀..p.1, w (x, p.2)| ≤
        N * Real.exp (lam * |p.2 - v₀|) * (Real.exp (lam * |p.1 - u₀|) / lam) := by
      apply abs_integral_le_of_le_exp hlam hN0 (Real.exp_pos _).le
      · intro x hx; exact hnonneg _ ⟨hsubu hx, hpv⟩
      · intro x hx
        have := hwle (x, p.2) ⟨hsubu hx, hpv⟩
        simp only at this
        rw [mul_add, Real.exp_add] at this
        linarith [this]
    have hI2 : |∫ y in v₀..p.2, w (p.1, y)| ≤
        N * Real.exp (lam * |p.1 - u₀|) * (Real.exp (lam * |p.2 - v₀|) / lam) := by
      apply abs_integral_le_of_le_exp hlam hN0 (Real.exp_pos _).le
      · intro y hy; exact hnonneg _ ⟨hpu, hsubv hy⟩
      · intro y hy
        have := hwle (p.1, y) ⟨hpu, hsubv hy⟩
        simp only at this
        rw [mul_add, Real.exp_add] at this
        linarith [this]
    have hwp := hbound p ⟨hpu, hpv⟩
    have hE : Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|)) =
        Real.exp (lam * |p.1 - u₀|) * Real.exp (lam * |p.2 - v₀|) := by
      rw [mul_add, Real.exp_add]
    have hw2 : w p ≤ (2 * K / lam) * N * Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|)) := by
      rw [hE]
      have : w p ≤ K * (N * Real.exp (lam * |p.2 - v₀|) * (Real.exp (lam * |p.1 - u₀|) / lam)
          + N * Real.exp (lam * |p.1 - u₀|) * (Real.exp (lam * |p.2 - v₀|) / lam)) :=
        hwp.trans (mul_le_mul_of_nonneg_left (add_le_add hI1 hI2) hK)
      refine this.trans (le_of_eq ?_)
      field_simp
      ring
    have hpos : 0 < Real.exp (-(lam * (|p.1 - u₀| + |p.2 - v₀|))) := Real.exp_pos _
    have he : Real.exp (-(lam * (|p.1 - u₀| + |p.2 - v₀|))) *
        Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|)) = 1 := by
      rw [← Real.exp_add]; simp
    calc ψ p = Real.exp (-(lam * (|p.1 - u₀| + |p.2 - v₀|))) * w p := rfl
      _ ≤ Real.exp (-(lam * (|p.1 - u₀| + |p.2 - v₀|))) *
          ((2 * K / lam) * N * Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|))) :=
          mul_le_mul_of_nonneg_left hw2 hpos.le
      _ = (2 * K / lam) * N := by
          rw [mul_comm ((2 * K / lam) * N), ← mul_assoc, he, one_mul]
  -- `N ≤ (2K/λ) N` with `2K/λ < 1` forces `N = 0`
  have hfrac : 2 * K / lam < 1 := by
    rw [div_lt_one hlam]; linarith
  have hN : N = 0 := by
    have h := hψbound pm hpmR
    rw [← hN_def] at h
    by_contra hne
    have hNpos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hne)
    have : (2 * K / lam) * N < 1 * N := mul_lt_mul_of_pos_right hfrac hNpos
    linarith
  intro p hp
  have h1 := hwle p hp
  rw [hN, zero_mul] at h1
  exact le_antisymm h1 (hnonneg p hp)

end Goursat
end CriticalCollapse
