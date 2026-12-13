module

public import CriticalCollapse.Proofs.YClass.Y3p
public import CriticalCollapse.Proofs.GAb1.Main

/-!
# CTX-Y3': composition differences in `𝒴¹`, sum-norm form

.  The landed `ctxY3p_compositionDifference` states the bound for the
max-`C¹` convention `y1Norm C¹`
norm `‖f‖₀ + ‖f'‖₀ + [f]_{𝒴¹}` of CTX-AB1(d).  The proof of the landed theorem
bounds `‖g‖₀ ≤ GD`, `‖g'‖₀ ≤ 2GD`, `[g]_{𝒴¹} ≤ 8 S D + 5 G D`, which gives the sum-norm bound
with the same constant 16; it is replayed here with the sum-norm conclusion.
-/

@[expose] public section
namespace CriticalCollapse.Ctr220
open Set YClass GAb1

/-- Graph node CTX-Y3p, sum-norm form: under the hypotheses of the
landed `ctxY3p_compositionDifference` and `0 < ℓ`, `g := φ_c∘ϱ₁ - φ_c∘ϱ₂ ∈ 𝒴¹_α([0,ℓ])` and
`‖g‖_{𝒴¹} := ‖g‖₀ + ‖g'‖₀ + [g]_{𝒴¹} ≤ 16 M ‖Δϱ‖_{C²}`. -/
theorem ctxY3p_sum {α ℓ ρs M : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ)
    {φ ϱ₁ ϱ₂ : ℝ → ℝ} (hφ : MemY α ρs φ) (hM : yNorm α ρs φ ≤ M)
    (hϱ₁ : ContDiffOn ℝ 2 ϱ₁ (Icc 0 ℓ)) (hϱ₂ : ContDiffOn ℝ 2 ϱ₂ (Icc 0 ℓ)) (hℓ1 : ℓ ≤ 1)
    (h₁0 : ϱ₁ 0 = 0) (h₂0 : ϱ₂ 0 = 0)
    (h₁' : ∀ x ∈ Icc (0 : ℝ) ℓ, 1 / 4 ≤ derivWithin ϱ₁ (Icc 0 ℓ) x ∧
      derivWithin ϱ₁ (Icc 0 ℓ) x ≤ 1)
    (h₂' : ∀ x ∈ Icc (0 : ℝ) ℓ, 1 / 4 ≤ derivWithin ϱ₂ (Icc 0 ℓ) x ∧
      derivWithin ϱ₂ (Icc 0 ℓ) x ≤ 1)
    (h₁map : MapsTo ϱ₁ (Icc 0 ℓ) (Icc 0 ρs)) (h₂map : MapsTo ϱ₂ (Icc 0 ℓ) (Icc 0 ρs))
    (h₁'' : supNorm ℓ (iteratedDerivWithin 2 ϱ₁ (Icc 0 ℓ)) ≤ 2) :
    MemY1 α ℓ (φ ∘ ϱ₁ - φ ∘ ϱ₂) ∧
      sourceY1Norm α ℓ (φ ∘ ϱ₁ - φ ∘ ϱ₂) ≤ 16 * M * ckNorm 2 ℓ (ϱ₁ - ϱ₂) := by
  have hM0 : 0 ≤ M := yNorm_nonneg.trans hM
  have hD0 : 0 ≤ ckNorm 2 ℓ (ϱ₁ - ϱ₂) := ckNorm_nonneg
  -- main case
  set D := ckNorm 2 ℓ (ϱ₁ - ϱ₂) with hDdef
  set G := ckNorm 2 ρs φ with hGdef
  set Sφ := ySemi α ρs φ with hSφdef
  have hG0 : 0 ≤ G := ckNorm_nonneg
  have hD0' : 0 ≤ D := ckNorm_nonneg
  have hSφ0 : 0 ≤ Sφ := ySemi_nonneg
  have hGS : G + Sφ ≤ M := hM
  have hρs : 0 < ρs := by
    have := h₁map ⟨hℓ.le, le_rfl⟩
    have hl := mul_sub_le_sub_of_le_deriv (hϱ₁.differentiableOn (by norm_num))
      (fun t ht => (h₁' t ht).1) le_rfl hℓ.le le_rfl
    rw [h₁0] at hl
    linarith [this.2]
  -- derivative facts for `ϱ_i`
  have hp1 : ∀ x ∈ Icc (0 : ℝ) ℓ, 1 / 4 ≤ iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x ∧
      iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x ≤ 1 := by
    intro x hx; rw [iteratedDerivWithin_one]; exact h₁' x hx
  have hp2 : ∀ x ∈ Icc (0 : ℝ) ℓ, 1 / 4 ≤ iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x ∧
      iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x ≤ 1 := by
    intro x hx; rw [iteratedDerivWithin_one]; exact h₂' x hx
  have hlow : ∀ (ϱ : ℝ → ℝ), ContDiffOn ℝ 2 ϱ (Icc 0 ℓ) → ϱ 0 = 0 →
      (∀ x ∈ Icc (0 : ℝ) ℓ, 1 / 4 ≤ derivWithin ϱ (Icc 0 ℓ) x ∧ derivWithin ϱ (Icc 0 ℓ) x ≤ 1) →
      ∀ x ∈ Icc (0 : ℝ) ℓ, x / 4 ≤ ϱ x := by
    intro ϱ hϱ h0 h' x hx
    have := mul_sub_le_sub_of_le_deriv (hϱ.differentiableOn (by norm_num))
      (fun t ht => (h' t ht).1) le_rfl hx.1 hx.2
    rw [h0] at this; linarith
  have hlip : ∀ (ϱ : ℝ → ℝ), ContDiffOn ℝ 2 ϱ (Icc 0 ℓ) →
      (∀ x ∈ Icc (0 : ℝ) ℓ, 1 / 4 ≤ derivWithin ϱ (Icc 0 ℓ) x ∧ derivWithin ϱ (Icc 0 ℓ) x ≤ 1) →
      ∀ x ∈ Icc (0 : ℝ) ℓ, ∀ y ∈ Icc (0 : ℝ) ℓ, |ϱ x - ϱ y| ≤ |x - y| := by
    intro ϱ hϱ h' x hx y hy
    have := abs_sub_iter_le hϱ hℓ (j := 0) (B := 1) (by norm_num) (fun t ht => by
      rw [zero_add, iteratedDerivWithin_one]
      exact abs_le.2 ⟨by linarith [(h' t ht).1], (h' t ht).2⟩) hx hy
    simpa only [iteratedDerivWithin_zero, one_mul] using this
  -- facts for `Δϱ`
  have hΔ : ContDiffOn ℝ 2 (ϱ₁ - ϱ₂) (Icc 0 ℓ) := hϱ₁.sub hϱ₂
  have hbΔ : ∀ j ≤ 2, ∀ x ∈ Icc (0 : ℝ) ℓ,
      |iteratedDerivWithin j (ϱ₁ - ϱ₂) (Icc 0 ℓ) x| ≤ D :=
    fun j hj x hx => abs_le_ckNorm hΔ hj hx
  have hΔval : ∀ x ∈ Icc (0 : ℝ) ℓ, |ϱ₁ x - ϱ₂ x| ≤ D := fun x hx => by
    have := hbΔ 0 (by norm_num) x hx
    simpa using this
  have hδ1 : ∀ x ∈ Icc (0 : ℝ) ℓ, iteratedDerivWithin 1 (ϱ₁ - ϱ₂) (Icc 0 ℓ) x =
      iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x := by
    intro x hx
    have d1 := hasDerivWithinAt_iter hϱ₁ hℓ (j := 0) (by norm_num) hx
    have d2 := hasDerivWithinAt_iter hϱ₂ hℓ (j := 0) (by norm_num) hx
    simp only [iteratedDerivWithin_zero, zero_add] at d1 d2
    rw [iteratedDerivWithin_one]
    exact (d1.sub d2).derivWithin (uniqueDiffOn_Icc hℓ x hx)
  have hδ1b : ∀ x ∈ Icc (0 : ℝ) ℓ,
      |iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x| ≤ D :=
    fun x hx => by rw [← hδ1 x hx]; exact hbΔ 1 (by norm_num) x hx
  have hΔsub : ∀ x ∈ Icc (0 : ℝ) ℓ, ∀ y ∈ Icc (0 : ℝ) ℓ,
      |(ϱ₁ x - ϱ₂ x) - (ϱ₁ y - ϱ₂ y)| ≤ D * |x - y| := by
    intro x hx y hy
    have := abs_sub_iter_le hΔ hℓ (j := 0) (B := D) (by norm_num)
      (fun t ht => hbΔ 1 (by norm_num) t ht) hx hy
    simpa using this
  have hδsub : ∀ x ∈ Icc (0 : ℝ) ℓ, ∀ y ∈ Icc (0 : ℝ) ℓ,
      |(iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x) -
        (iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) y - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) y)|
        ≤ D * |x - y| := by
    intro x hx y hy
    have := abs_sub_iter_le hΔ hℓ (j := 1) (B := D) (by norm_num)
      (fun t ht => hbΔ 2 (by norm_num) t ht) hx hy
    rwa [hδ1 x hx, hδ1 y hy] at this
  -- facts for `φ`
  have hbφ : ∀ j ≤ 2, ∀ z ∈ Icc (0 : ℝ) ρs, |iteratedDerivWithin j φ (Icc 0 ρs) z| ≤ G :=
    fun j hj z hz => abs_le_ckNorm hφ.1 hj hz
  have hφlip0 : ∀ a ∈ Icc (0 : ℝ) ρs, ∀ b ∈ Icc (0 : ℝ) ρs, |φ a - φ b| ≤ G * |a - b| := by
    intro a ha b hb
    have := abs_sub_iter_le hφ.1 hρs (j := 0) (B := G) (by norm_num)
      (fun t ht => hbφ 1 (by norm_num) t ht) ha hb
    simpa using this
  have hφlip1 : ∀ a ∈ Icc (0 : ℝ) ρs, ∀ b ∈ Icc (0 : ℝ) ρs,
      |iteratedDerivWithin 1 φ (Icc 0 ρs) a - iteratedDerivWithin 1 φ (Icc 0 ρs) b|
        ≤ G * |a - b| := fun a ha b hb =>
    abs_sub_iter_le hφ.1 hρs (j := 1) (B := G) (by norm_num)
      (fun t ht => hbφ 2 (by norm_num) t ht) ha hb
  -- the derivative of `g`
  have hg' : ∀ x ∈ Icc (0 : ℝ) ℓ, iteratedDerivWithin 1 (φ ∘ ϱ₁ - φ ∘ ϱ₂) (Icc 0 ℓ) x =
      iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₁ x) * iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x -
        iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₂ x) * iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x := by
    intro x hx
    have dφ1 := hasDerivWithinAt_iter hφ.1 hρs (j := 0) (by norm_num) (h₁map hx)
    have dφ2 := hasDerivWithinAt_iter hφ.1 hρs (j := 0) (by norm_num) (h₂map hx)
    have d1 := hasDerivWithinAt_iter hϱ₁ hℓ (j := 0) (by norm_num) hx
    have d2 := hasDerivWithinAt_iter hϱ₂ hℓ (j := 0) (by norm_num) hx
    simp only [iteratedDerivWithin_zero, zero_add] at dφ1 dφ2 d1 d2
    rw [iteratedDerivWithin_one]
    exact ((dφ1.comp x d1 h₁map).sub (dφ2.comp x d2 h₂map)).derivWithin
      (uniqueDiffOn_Icc hℓ x hx)
  have hcd : ContDiffOn ℝ 2 (φ ∘ ϱ₁ - φ ∘ ϱ₂) (Icc 0 ℓ) :=
    (hφ.1.comp hϱ₁ h₁map).sub (hφ.1.comp hϱ₂ h₂map)
  -- (1) the sum `C¹` part
  have hc0 : ∀ x ∈ Icc (0 : ℝ) ℓ, |(φ ∘ ϱ₁ - φ ∘ ϱ₂) x| ≤ G * D := by
    intro x hx
    simp only [Pi.sub_apply, Function.comp_apply]
    calc _ ≤ G * |ϱ₁ x - ϱ₂ x| := hφlip0 _ (h₁map hx) _ (h₂map hx)
      _ ≤ G * D := mul_le_mul_of_nonneg_left (hΔval x hx) hG0
  have hc1 : ∀ x ∈ Icc (0 : ℝ) ℓ, |derivWithin (φ ∘ ϱ₁ - φ ∘ ϱ₂) (Icc 0 ℓ) x| ≤ 2 * G * D := by
    intro x hx
    rw [← iteratedDerivWithin_one, hg' x hx]
    have e : iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₁ x) * iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x -
        iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₂ x) * iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x =
        (iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₁ x) - iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₂ x)) *
          iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x + iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₂ x) *
          (iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x) := by ring
    rw [e]
    have a1 : |iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₁ x) -
        iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₂ x)| ≤ G * D :=
      (hφlip1 _ (h₁map hx) _ (h₂map hx)).trans (mul_le_mul_of_nonneg_left (hΔval x hx) hG0)
    have a2 : |iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x| ≤ 1 :=
      abs_le.2 ⟨by linarith [(hp1 x hx).1], (hp1 x hx).2⟩
    calc _ ≤ |(iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₁ x) -
            iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₂ x)) * iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x| +
          |iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₂ x) *
            (iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x)| :=
          abs_add_le _ _
      _ ≤ G * D * 1 + G * D := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul a1 a2 (abs_nonneg _) (by positivity))
            (mul_le_mul (hbφ 1 (by norm_num) _ (h₂map hx)) (hδ1b x hx) (abs_nonneg _) hG0)
      _ = 2 * G * D := by ring
  have hs0 : supNorm ℓ (φ ∘ ϱ₁ - φ ∘ ϱ₂) ≤ G * D :=
    Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hc0 x hx) (by positivity)
  have hs1 : supNorm ℓ (derivWithin (φ ∘ ϱ₁ - φ ∘ ϱ₂) (Icc 0 ℓ)) ≤ 2 * G * D :=
    Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hc1 x hx) (by positivity)
  -- (2) the weighted seminorm
  have hCs : 0 ≤ 8 * Sφ * D + 5 * G * D := by positivity
  have hsemi := wSemi_le (m := 1) (α := α) (ℓ := ℓ) (f := φ ∘ ϱ₁ - φ ∘ ϱ₂) hCs
    (fun x y hx0 hxl hy0 hyl hxy hxy2 => by
      have hxS : x ∈ Icc (0 : ℝ) ℓ := ⟨hx0.le, hxl⟩
      have hyS : y ∈ Icc (0 : ℝ) ℓ := ⟨hy0, hyl⟩
      have hyx : x / 2 ≤ y := by linarith [le_abs_self (x - y)]
      have hx12 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
      have hdα : 0 ≤ |x - y| ^ α := Real.rpow_nonneg hxy.le α
      -- Lipschitz ⟹ 𝒴¹ (`x ≤ 1`)
      have hconv : x ^ (1 / 2 : ℝ) * |x - y| ≤ |x - y| ^ α := by
        have h1 := conv_lip (x := x) hxy (by linarith) hα.2.le
        have h2 : x ^ (3 / 2 - α) ≤ 1 :=
          Real.rpow_le_one hx0.le (by linarith) (by linarith)
        calc _ ≤ x ^ (3 / 2 - α) * |x - y| ^ α := h1
          _ ≤ 1 * |x - y| ^ α := mul_le_mul_of_nonneg_right h2 hdα
          _ = _ := one_mul _
      set a₁ := ϱ₁ x
      set a₂ := ϱ₂ x
      set b₁ := ϱ₁ y
      set b₂ := ϱ₂ y
      have ha₁ := h₁map hxS
      have ha₂ := h₂map hxS
      have hb₁ := h₁map hyS
      have hb₂ := h₂map hyS
      have hla₁ := hlow ϱ₁ hϱ₁ h₁0 h₁' x hxS
      have hla₂ := hlow ϱ₂ hϱ₂ h₂0 h₂' x hxS
      have hlb₁ := hlow ϱ₁ hϱ₁ h₁0 h₁' y hyS
      have hlb₂ := hlow ϱ₂ hϱ₂ h₂0 h₂' y hyS
      have hab₁ := hlip ϱ₁ hϱ₁ h₁' x hxS y hyS
      have hab₂ := hlip ϱ₂ hϱ₂ h₂' x hxS y hyS
      have hK : ∀ s ∈ Icc (0 : ℝ) 1, x ^ (1 / 2 : ℝ) *
          |iteratedDerivWithin 2 φ (Icc 0 ρs) (a₂ + s * (a₁ - a₂)) -
            iteratedDerivWithin 2 φ (Icc 0 ρs) (b₂ + s * (b₁ - b₂))| ≤ 8 * Sφ * |x - y| ^ α := by
        intro s hs
        have hAB : |(a₂ + s * (a₁ - a₂)) - (b₂ + s * (b₁ - b₂))| ≤ |x - y| := by
          have e : (a₂ + s * (a₁ - a₂)) - (b₂ + s * (b₁ - b₂)) =
              (1 - s) * (a₂ - b₂) + s * (a₁ - b₁) := by ring
          rw [e]
          have h1s : 0 ≤ 1 - s := by linarith [hs.2]
          calc _ ≤ |(1 - s) * (a₂ - b₂)| + |s * (a₁ - b₁)| := abs_add_le _ _
            _ = (1 - s) * |a₂ - b₂| + s * |a₁ - b₁| := by
                rw [abs_mul, abs_mul, abs_of_nonneg h1s, abs_of_nonneg hs.1]
            _ ≤ (1 - s) * |x - y| + s * |x - y| := by
                have := mul_le_mul_of_nonneg_left hab₂ h1s
                have := mul_le_mul_of_nonneg_left hab₁ hs.1
                linarith
            _ = |x - y| := by ring
        have hA8 : x / 8 ≤ a₂ + s * (a₁ - a₂) := by
          have := (y3p_affine_mem (a := a₁ - x / 4) (b := a₂ - x / 4) (ρ := ρs)
            ⟨by linarith, by linarith [ha₁.2, hx0]⟩ ⟨by linarith, by linarith [ha₂.2, hx0]⟩ hs).1
          nlinarith
        have hB8 : x / 8 ≤ b₂ + s * (b₁ - b₂) := by
          have := (y3p_affine_mem (a := b₁ - x / 8) (b := b₂ - x / 8) (ρ := ρs)
            ⟨by linarith, by linarith [hb₁.2, hx0]⟩ ⟨by linarith, by linarith [hb₂.2, hx0]⟩ hs).1
          nlinarith
        exact y3p_chain hα hφ hx0 hxy hxy2 hA8 hB8 (y3p_affine_mem ha₁ ha₂ hs).2
          (y3p_affine_mem hb₁ hb₂ hs).2 hAB
      have hQ := y3p_Q hφ.1 hρs ha₁ ha₂ hb₁ hb₂ hx12 hG0 hK (fun z hz => hbφ 2 (by norm_num) z hz)
        (hΔval x hxS) (hΔsub x hxS y hyS)
      rw [hg' x hxS, hg' y hyS]
      have e : iteratedDerivWithin 1 φ (Icc 0 ρs) a₁ * iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x -
            iteratedDerivWithin 1 φ (Icc 0 ρs) a₂ * iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x -
          (iteratedDerivWithin 1 φ (Icc 0 ρs) b₁ * iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) y -
            iteratedDerivWithin 1 φ (Icc 0 ρs) b₂ * iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) y) =
          ((iteratedDerivWithin 1 φ (Icc 0 ρs) a₁ - iteratedDerivWithin 1 φ (Icc 0 ρs) a₂) -
            (iteratedDerivWithin 1 φ (Icc 0 ρs) b₁ - iteratedDerivWithin 1 φ (Icc 0 ρs) b₂)) *
            iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x +
          (iteratedDerivWithin 1 φ (Icc 0 ρs) b₁ - iteratedDerivWithin 1 φ (Icc 0 ρs) b₂) *
            (iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) y) +
          (iteratedDerivWithin 1 φ (Icc 0 ρs) a₂ - iteratedDerivWithin 1 φ (Icc 0 ρs) b₂) *
            (iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x) +
          iteratedDerivWithin 1 φ (Icc 0 ρs) b₂ *
            ((iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x) -
              (iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) y - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) y)) := by
        ring
      rw [e]
      exact y3p_assemble hx12 hG0 hD0' hxy.le
        (abs_le.2 ⟨by linarith [(hp1 x hxS).1], (hp1 x hxS).2⟩)
        ((hφlip1 _ hb₁ _ hb₂).trans (mul_le_mul_of_nonneg_left (hΔval y hyS) hG0))
        (abs_sub_iter_le hϱ₁ hℓ (j := 1) (B := 2) (by norm_num)
          (fun t ht => (abs_le_supNorm hϱ₁ le_rfl ht).trans h₁'') hxS hyS)
        ((hφlip1 _ ha₂ _ hb₂).trans (mul_le_mul_of_nonneg_left hab₂ hG0))
        (hδ1b x hxS) (hbφ 1 (by norm_num) _ hb₂) (hδsub x hxS y hyS) hQ hconv)
  refine ⟨⟨hcd.of_le (by norm_num), hsemi.1⟩, ?_⟩
  have hsemi2 : y1Semi α ℓ (φ ∘ ϱ₁ - φ ∘ ϱ₂) ≤ 8 * Sφ * D + 5 * G * D := hsemi.2
  calc sourceY1Norm α ℓ (φ ∘ ϱ₁ - φ ∘ ϱ₂)
      = (supNorm ℓ (φ ∘ ϱ₁ - φ ∘ ϱ₂) + supNorm ℓ (derivWithin (φ ∘ ϱ₁ - φ ∘ ϱ₂) (Icc 0 ℓ))) +
          y1Semi α ℓ (φ ∘ ϱ₁ - φ ∘ ϱ₂) := rfl
    _ ≤ (G * D + 2 * G * D) + (8 * Sφ * D + 5 * G * D) := add_le_add (add_le_add hs0 hs1) hsemi2
    _ = (8 * G + 8 * Sφ) * D := by ring
    _ ≤ (8 * M) * D := by
        apply mul_le_mul_of_nonneg_right _ hD0
        linarith
    _ ≤ 16 * M * D := by nlinarith

end CriticalCollapse.Ctr220
