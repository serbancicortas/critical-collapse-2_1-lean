module

public import CriticalCollapse.Proofs.Pa236.Weights

@[expose] public section
namespace CriticalCollapse.Pa236
open Set

/-- Graph node P52G-PA (P52-GAPS L63, Step 1): the logarithmic bootstrap
bound at order zero gives a multiplicative comparison of positive lapses. -/
theorem p52gPa_lapse_comparison {x V δ a b : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hV : V ∈ Icc 0 1) (hδ : 0 ≤ δ)
    (ha : 0 < a) (hb : 0 < b)
    (hA2 : |Real.log a - Real.log b| ≤ V * x ^ δ) :
    Real.exp (-1) * b ≤ a ∧ a ≤ Real.exp 1 * b := by
  have hw : V * x ^ δ ≤ 1 := by
    simpa using p52gPa_weight_absorption (A := 0) hx hx1 hV.1 hV.2 hδ
  have hh := abs_le.mp (hA2.trans hw)
  constructor
  · have ht : -1 + Real.log b ≤ Real.log a := by linarith
    have he := Real.exp_le_exp.mpr ht
    simpa only [Real.exp_add, Real.exp_log ha, Real.exp_log hb] using he
  · have ht : Real.log a ≤ 1 + Real.log b := by linarith
    have he := Real.exp_le_exp.mpr ht
    simpa only [Real.exp_add, Real.exp_log ha, Real.exp_log hb] using he

/-- Graph node P52G-PA (P52-GAPS L63): H10 and A2 give the two-sided
lapse estimate in P3, with constants independent of both bootstrap exponents. -/
theorem p52gPa_lapse_bound {c C x V δ a b : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hV : V ∈ Icc 0 1) (hδ : 0 ≤ δ)
    (ha : 0 < a) (hb : 0 < b)
    (h10 : C⁻¹ * x ^ c ≤ b ∧ b ≤ C * x ^ c)
    (hA2 : |Real.log a - Real.log b| ≤ V * x ^ δ) :
    (Real.exp 1 * C)⁻¹ * x ^ c ≤ a ∧ a ≤ (Real.exp 1 * C) * x ^ c := by
  obtain ⟨hl,hu⟩ := p52gPa_lapse_comparison hx hx1 hV hδ ha hb hA2
  constructor
  · calc
      (Real.exp 1 * C)⁻¹ * x ^ c = Real.exp (-1) * (C⁻¹ * x ^ c) := by
        rw [mul_inv_rev, Real.exp_neg]
        ring
      _ ≤ Real.exp (-1) * b := mul_le_mul_of_nonneg_left h10.1 (Real.exp_pos _).le
      _ ≤ a := hl
  · exact hu.trans (by calc
      Real.exp 1 * b ≤ Real.exp 1 * (C * x ^ c) :=
        mul_le_mul_of_nonneg_left h10.2 (Real.exp_pos _).le
      _ = _ := by ring)

/-- Graph node P52G-PA (P52-GAPS L63): H12 and A2 give all the positive
log-lapse derivative bounds in P3, in the frozen derivative convention. -/
theorem p52gPa_logLapse_derivative {k : ℕ} {w δ C u V : ℝ}
    {B D : Set (ℝ × ℝ)} {Ω2 Ω2a : ℝ × ℝ → ℝ}
    (hu : u < 0) (hu1 : |u| ≤ 1) (hV : V ∈ Icc 0 1) (hδ : 0 ≤ δ)
    (h12 : ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV B)^[j] (fun p => Real.log (Ω2 p))) (u,0)| ≤
        C * |u| ^ ((j : ℝ)*w))
    (hA2 : ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ω2a p))) (u,V) -
        ((partialV B)^[i] (fun p => Real.log (Ω2 p))) (u,0)| ≤
          V * |u| ^ ((i : ℝ)*w+δ))
    {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k-1) :
    |((partialV D)^[j] (fun p => Real.log (Ω2a p))) (u,V)| ≤
      (C+1) * |u| ^ ((j : ℝ)*w) := by
  exact p52gPa_bootstrap_bound (abs_pos.mpr hu.ne) hu1 hV.1 hV.2 hδ
    (h12 j hj hjk) (hA2 j hjk)

end CriticalCollapse.Pa236
