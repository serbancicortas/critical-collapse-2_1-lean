module

public import CriticalCollapse.Proofs.Loc4A.Main

/-!
# FL-AB: the explicit length-dependent norm bound

The existing declarations
supply the cone map, inverse, inversion, uniqueness, and regularity clauses.
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set MeasureTheory intervalIntegral CriticalCollapse.Abel YClass
open scoped Pointwise

/-- : an admissible constant for the
max-over-orders C^k norm, depending only on the order and interval length. -/
def flAbConstant (k : ℕ) (δ : ℝ) : ℝ := 1 + 2 * ((k - 1 : ℕ) + δ)

/--, with the norm convention at L.463:
the C^k norm on [u0,u0+delta], transported by translation to the
max-over-orders, within-interval derivative norm on [0,delta]. -/
noncomputable def flatCkNormAt (k : ℕ) (u₀ δ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ckNorm k δ (fun σ => f (u₀ + σ))

/-- Graph node FL-AB (CONSTANT_SCOPE): the explicit constant is
nondecreasing in the interval length. -/
theorem flAb_constant_monotone (k : ℕ) : Monotone (flAbConstant k) := by
  intro a b hab
  dsimp [flAbConstant]
  linarith

/-- Graph node FL-AB ( §2): the explicit constant is
positive on every positive-length interval. -/
theorem flAb_constant_pos (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 < flAbConstant k δ := by
  unfold flAbConstant
  positivity

/-- Graph node FL-AB (CONSTANT_SCOPE): in the contracted range
the constant is exactly the stated real expression 1+2(k-1+delta). -/
theorem flAb_constant_eq {k : ℕ} (hk : 1 ≤ k) (δ : ℝ) :
    flAbConstant k δ = 1 + 2 * ((k : ℝ) - 1 + δ) := by
  simp only [flAbConstant, Nat.cast_sub hk, Nat.cast_one]

/-- Graph node FL-AB ( §2): the
zeroth derivative of the inverse has bound (1+2 delta) times the data norm. -/
theorem flAb_value_bound {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc 0 δ)) {τ : ℝ}
    (hτ : τ ∈ Icc 0 δ) :
    |abelInverse δ f τ| ≤ (1 + 2 * δ) * ckNorm k δ f := by
  have h0 : |f 0| ≤ ckNorm k δ f := by
    simpa only [iteratedDerivWithin_zero] using
      abs_le_ckNorm hf (Nat.zero_le k) (show (0 : ℝ) ∈ Icc 0 δ from ⟨le_rfl, hδ.le⟩)
  have h1 := flAb_kernel_bound hτ (fun x hx => abs_le_ckNorm hf hk hx) 0
  have he : abelInverse δ f τ =
      f 0 + τ * flatKernelIntegral 0 (iteratedDerivWithin 1 f (Icc 0 δ)) τ := by
    simp only [abelInverse, flatKernelIntegral, pow_zero, one_mul, iteratedDerivWithin_one]
  rw [he]
  calc
    |f 0 + τ * flatKernelIntegral 0 (iteratedDerivWithin 1 f (Icc 0 δ)) τ| ≤
        |f 0| + |τ * flatKernelIntegral 0 (iteratedDerivWithin 1 f (Icc 0 δ)) τ| :=
      abs_add_le _ _
    _ ≤ ckNorm k δ f + δ * (2 * ckNorm k δ f) := by
      rw [abs_mul, abs_of_nonneg hτ.1]
      exact add_le_add h0 (mul_le_mul hτ.2 h1 (abs_nonneg _) hδ.le)
    _ = (1 + 2 * δ) * ckNorm k δ f := by ring

/-- Graph node FL-AB: the inverse
has the amended max-over-orders C^(k-1) bound on the closed interval,
with the explicit constant 1+2(k-1+delta). -/
theorem flAb_ckNorm_bound {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 3 ≤ k)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc 0 δ)) :
    ckNorm (k - 1) δ (abelInverse δ f) ≤ flAbConstant k δ * ckNorm k δ f := by
  have hM : 0 ≤ ckNorm k δ f := ckNorm_nonneg
  refine ckNorm_le (mul_nonneg (flAb_constant_pos k hδ).le hM) ?_
  intro j hj τ hτ
  cases j with
  | zero =>
    simp only [iteratedDerivWithin_zero]
    exact (flAb_value_bound hδ (by omega) hf hτ).trans
      (mul_le_mul_of_nonneg_right (by dsimp [flAbConstant]; have := Nat.cast_nonneg (α := ℝ) (k - 1); linarith) hM)
  | succ j =>
    have hjk : j + 2 ≤ k := by omega
    have hfj : ContDiffOn ℝ (j + 2 : ℕ) f (Icc 0 δ) :=
      hf.of_le (by exact_mod_cast hjk)
    rw [flAb_derivative_formula hδ j hfj τ hτ]
    have h1 := flAb_kernel_bound hτ
      (fun x hx => abs_le_ckNorm hf (show j + 1 ≤ k by omega) hx) j
    have h2 := flAb_kernel_bound hτ (fun x hx => abs_le_ckNorm hf hjk hx) (j + 1)
    have hjr : ((j + 1 : ℕ) : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast hj
    calc
      |((j + 1 : ℕ) : ℝ) *
          flatKernelIntegral j (iteratedDerivWithin (j + 1) f (Icc 0 δ)) τ +
          τ * flatKernelIntegral (j + 1) (iteratedDerivWithin (j + 2) f (Icc 0 δ)) τ| ≤
          |((j + 1 : ℕ) : ℝ) *
            flatKernelIntegral j (iteratedDerivWithin (j + 1) f (Icc 0 δ)) τ| +
          |τ * flatKernelIntegral (j + 1) (iteratedDerivWithin (j + 2) f (Icc 0 δ)) τ| :=
        abs_add_le _ _
      _ ≤ ((j + 1 : ℕ) : ℝ) * (2 * ckNorm k δ f) + δ * (2 * ckNorm k δ f) := by
        simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) from Nat.cast_nonneg _), abs_of_nonneg hτ.1]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
          (mul_le_mul hτ.2 h2 (abs_nonneg _) hδ.le)
      _ = (2 * ((j + 1 : ℕ) : ℝ) + 2 * δ) * ckNorm k δ f := by ring
      _ ≤ flAbConstant k δ * ckNorm k δ f := by
        apply mul_le_mul_of_nonneg_right _ hM
        dsimp [flAbConstant]
        linarith

/-- Graph node FL-AB: the translated norm is exactly the max-over-orders supremum of the actual
within-domain derivatives on the original closed interval. -/
theorem flatCkNormAt_eq (k : ℕ) (u₀ δ : ℝ) (f : ℝ → ℝ) :
    flatCkNormAt k u₀ δ f = sSup {r : ℝ | ∃ j ≤ k, ∃ x ∈ Icc u₀ (u₀ + δ),
      r = |iteratedDerivWithin j f (Icc u₀ (u₀ + δ)) x|} := by
  have hset : u₀ +ᵥ Icc (0 : ℝ) δ = Icc u₀ (u₀ + δ) := by
    change (fun x : ℝ => u₀ + x) '' Icc 0 δ = _
    rw [image_const_add_Icc, add_zero]
  unfold flatCkNormAt ckNorm
  congr 1
  ext r
  change (∃ j ≤ k, ∃ x ∈ Icc 0 δ,
    r = |iteratedDerivWithin j (fun σ => f (u₀ + σ)) (Icc 0 δ) x|) ↔ _
  simp_rw [iteratedDerivWithin_comp_const_add, hset]
  constructor
  · rintro ⟨j, hj, x, hx, rfl⟩
    exact ⟨j, hj, u₀ + x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
  · rintro ⟨j, hj, x, hx, rfl⟩
    refine ⟨j, hj, x - u₀, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    rw [show u₀ + (x - u₀) = x by ring]

/-- Graph node FL-AB: the
explicit C^k bound is uniform in the cone vertex and datum. -/
theorem flAb_ckNorm_bound_translated {u₀ δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 3 ≤ k)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc u₀ (u₀ + δ))) :
    flatCkNormAt (k - 1) u₀ δ (flatConeInverse u₀ δ f) ≤
      flAbConstant k δ * flatCkNormAt k u₀ δ f := by
  have hshift : MapsTo (fun σ : ℝ => u₀ + σ) (Icc 0 δ) (Icc u₀ (u₀ + δ)) := by
    intro σ hσ
    constructor <;> linarith [hσ.1, hσ.2]
  have hf₀ := hf.comp (contDiff_const.add contDiff_id).contDiffOn hshift
  simpa only [flatCkNormAt, flatConeInverse, add_sub_cancel_left, Function.comp_def, id_eq] using
    flAb_ckNorm_bound hδ hk hf₀

/-- Graph node FL-AB (CONSTANT_SCOPE): on every bounded range
of positive lengths, the constant at the upper length is a uniform bound. -/
theorem flAb_ckNorm_bound_of_le {u₀ δ D : ℝ} (hδ : 0 < δ) (hδD : δ ≤ D)
    {k : ℕ} (hk : 3 ≤ k) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc u₀ (u₀ + δ))) :
    flatCkNormAt (k - 1) u₀ δ (flatConeInverse u₀ δ f) ≤
      flAbConstant k D * flatCkNormAt k u₀ δ f := by
  exact (flAb_ckNorm_bound_translated hδ hk hf).trans
    (mul_le_mul_of_nonneg_right (flAb_constant_monotone k hδD) ckNorm_nonneg)

/-- Graph node FL-AB: away from its
vertex the cone map is precisely the translated Abel transform. -/
theorem flAb_cone_eq_translated (u₀ : ℝ) (F : ℝ → ℝ) {v : ℝ} (hv : u₀ < v) :
    flatCone u₀ F v = flatAbel (fun σ => F (u₀ + σ)) (v - u₀) := by
  have ht := flAb_cone_translation u₀ F (v - u₀)
  rw [show u₀ + (v - u₀) = v by ring] at ht
  exact ht.trans (flAb_cone_eq _ (sub_pos.mpr hv))

/-- Graph node FL-AB in full: the actual cone map and its unique inverse,
formula (star), vertex-inclusive C^k to C^(k-1) regularity with explicit
C(k,delta)=1+2(k-1+delta), monotonicity in delta, and the local Holder clause.
The norm constant is uniform in the arbitrary vertex and source datum. -/
theorem flAb :
    (∀ (u₀ : ℝ) (F : ℝ → ℝ), flatCone u₀ F u₀ = F u₀ ∧
      ∀ v, u₀ < v → flatCone u₀ F v = flatAbel (fun σ => F (u₀ + σ)) (v - u₀)) ∧
    (∀ k, Monotone (flAbConstant k)) ∧
    (∀ (k : ℕ), 3 ≤ k → ∀ δ, 0 < δ → ∀ (u₀ : ℝ) (f : ℝ → ℝ),
      ContDiffOn ℝ k f (Icc u₀ (u₀ + δ)) →
      (∀ τ, flatConeInverse u₀ δ f τ = f u₀ + (τ - u₀) * ∫ x in (0 : ℝ)..1,
        derivWithin f (Icc u₀ (u₀ + δ)) (u₀ + (τ - u₀) * x) *
          (1 - x) ^ (-(1 / 2 : ℝ))) ∧
      ContDiffOn ℝ (k - 1 : ℕ) (flatConeInverse u₀ δ f) (Icc u₀ (u₀ + δ)) ∧
      flatCkNormAt (k - 1) u₀ δ (flatConeInverse u₀ δ f) ≤
        flAbConstant k δ * flatCkNormAt k u₀ δ f ∧
      EqOn (flatCone u₀ (flatConeInverse u₀ δ f)) f (Icc u₀ (u₀ + δ)) ∧
      (∀ G : ℝ → ℝ, ContinuousOn G (Icc u₀ (u₀ + δ)) →
        EqOn (flatCone u₀ G) f (Icc u₀ (u₀ + δ)) →
        EqOn G (flatConeInverse u₀ δ f) (Icc u₀ (u₀ + δ)))) ∧
    (∀ α, 1 / 2 < α ∧ α < 1 → ∀ δ, 0 < δ → δ ≤ 1 →
      ∀ (u₀ : ℝ) (f : ℝ → ℝ), FlatMemC2HolderAt α u₀ δ f →
        FlatMemC2HolderAt (α - 1 / 2) u₀ δ (flatConeInverse u₀ δ f)) := by
  refine ⟨?_, flAb_constant_monotone, ?_, ?_⟩
  · intro u₀ F
    exact ⟨flAb_cone_vertex F u₀, fun _ hv => flAb_cone_eq_translated u₀ F hv⟩
  · intro k hk δ hδ u₀ f hf
    obtain ⟨hreg, hinv, huniq⟩ := flAb_regularInverse hδ hk hf
    exact ⟨flAb_inverse_formula u₀ δ f, hreg,
      flAb_ckNorm_bound_translated hδ hk hf, hinv, huniq⟩
  · intro α hα δ hδ hδ1 u₀ f hf
    exact flAb_holder_translated hα hδ hδ1 hf

end CriticalCollapse.Flat
