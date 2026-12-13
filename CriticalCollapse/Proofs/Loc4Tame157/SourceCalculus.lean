module

public import CriticalCollapse.Proofs.Loc4Tame157.Products
public import CriticalCollapse.Proofs.Loc4Tame157.Combinatorics

@[expose] public section
namespace CriticalCollapse.Loc4Tame157
open Set Finset Abel Loc4 Loc4b GtCt14 Loc4D3 _root_.CriticalCollapse.Inv

/-- Graph node LOC4-TAME: mixed derivatives of a first
coordinate derivative are bounded by the next source seminorm. -/
theorem mixed_pd_le_orderNorm {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {a b : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (a + b + 1 : ℕ) f D) (e : Bool) {p : ℝ × ℝ} (hp : p ∈ D) :
    |(partialU D)^[a] ((partialV D)^[b] (pd D e f)) p| ≤ fieldOrderNorm (a + b + 1) D f := by
  have hd : ContDiffOn ℝ (a + b : ℕ) (pd D e f) D := by
    cases e <;> exact contDiffOn_dirD hu hf
  exact (mixed_le_orderNorm hD hu hd hp).trans (orderNorm_pd_le hD hu hf e)

/-- Graph node LOC4-TAME: the low exponential
bounds may be made uniform through a fixed order, by monotonicity of Bell numbers. -/
theorem exp_mixed_uniform {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {n : ℕ} {ω : ℝ × ℝ → ℝ} {L : ℝ}
    (hL : 1 ≤ L) (hω : ContDiffOn ℝ n ω D)
    (hexp : ∀ p ∈ D, Real.exp (ω p) ≤ 2)
    (hωL : ∀ i ≤ n, fieldOrderNorm i D ω ≤ L) :
    ∀ a b, a + b ≤ n → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (fun q => Real.exp (ω q))) p| ≤
        2 * (n.bell : ℝ) * L ^ n := by
  intro a b hab p hp
  have h := exp_bound_le hu n hω hL hexp
    (fun c d hcd q hq => (mixed_le_orderNorm hD hu
      (hω.of_le (by exact_mod_cast hcd)) hq).trans (hωL _ hcd)) (a + b) hab a b rfl p hp
  refine h.trans ?_
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast bell_monotone hab) (by norm_num)
  · exact pow_le_pow_right₀ hL hab
  · positivity
  · positivity

/-- Graph node LOC4-TAME: uniform reciprocal bounds
through order n, with precisely the source power of two and Fubini number. -/
theorem inv_mixed_uniform {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {n : ℕ} (hn : 1 ≤ n) {R : ℝ × ℝ → ℝ} {L : ℝ}
    (hL : 1 ≤ L) (hR : ContDiffOn ℝ n R D)
    (hRhalf : ∀ p ∈ D, 1 / 2 ≤ R p)
    (hRL : ∀ i ≤ n, fieldOrderNorm i D R ≤ L) :
    ∀ a b, a + b ≤ n → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (fun q => (R q)⁻¹)) p| ≤
        2 ^ (n + 1) * (fubini n : ℝ) * L ^ n := by
  intro a b hab p hp
  have h := loc4Prod_inv hu hL n hn hR hRhalf
    (fun c d hcd q hq => (mixed_le_orderNorm hD hu
      (hR.of_le (by exact_mod_cast hcd)) hq).trans (hRL _ hcd)) a b hab p hp
  refine h.trans ?_
  have hf : (fubini (a + b) : ℝ) ≤ fubini n := by exact_mod_cast fubini_monotone hab
  have h2 : (2 : ℝ) ^ (a + b + 1) ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpw : L ^ (a + b) ≤ L ^ n := pow_le_pow_right₀ hL hab
  exact mul_le_mul (mul_le_mul h2 hf (by positivity) (by positivity)) hpw
    (by positivity) (by positivity)

/-- Graph node LOC4-TAME: negation preserves the source seminorm bound. -/
theorem orderNorm_neg_le {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f D) :
    fieldOrderNorm j D (fun p => -f p) ≤ fieldOrderNorm j D f := by
  simpa only [neg_mul, one_mul, abs_neg, abs_one] using orderNorm_const_mul_le hD hu hf (-1)

end CriticalCollapse.Loc4Tame157
