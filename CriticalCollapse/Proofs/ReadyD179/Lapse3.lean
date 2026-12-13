module

public import CriticalCollapse.Proofs.ReadyD179.Lapse2

/-!
# C3X-H2, lapse component: `⟨ω⟩₂(Φ(X)) ≤ δ^{1-β}(72 L₂³ + 54 𝔩₂²(𝔩₂ + 3Z₂(X)))`

Source: (steps 1-4, "ω: 72L₂³ + 54𝔩₂²(…)").
-/

@[expose] public section
namespace CriticalCollapse.ReadyD179
open Set ZClass DsS3 Abel Loc4 Loc4b GtCt14 SmallSet2.Unique Flat

/-- `‖c f g‖_𝒵 ≤ |c| x y` from `‖f‖_𝒵 ≤ x`, `‖g‖_𝒵 ≤ y`. -/
theorem zNorm_mul3_le_real {α : ℝ} {Ω : Set (ℝ × ℝ)} (c x y : ℝ) (f g : ℝ × ℝ → ℝ)
    (hx : 0 ≤ x) (hf : zNorm α Ω f ≤ ENNReal.ofReal x) (hg : zNorm α Ω g ≤ ENNReal.ofReal y) :
    zNorm α Ω (fun p => c * f p * g p) ≤ ENNReal.ofReal (|c| * (x * y)) := by
  have hf' : zNorm α Ω f < ⊤ := lt_of_le_of_lt hf ENNReal.ofReal_lt_top
  have hg' : zNorm α Ω g < ⊤ := lt_of_le_of_lt hg ENNReal.ofReal_lt_top
  refine (zNorm_mul3_le c f g hf' hg').trans ?_
  rw [ENNReal.ofReal_mul (abs_nonneg c), ENNReal.ofReal_mul hx]
  gcongr

theorem l_facts {Λ κ : ℝ} (hκ : 1 ≤ κ) :
    8 ≤ bigM2 Λ κ ∧ κ + 1 ≤ bigM2 Λ κ ∧ |Λ| ≤ bigM2 Λ κ / 4 ∧
      bigM2 Λ κ + 1 ≤ bigL2 Λ κ ∧ 9 ≤ bigL2 Λ κ ∧ bigL2 Λ κ ≤ smallL2 Λ κ ∧
      100 ≤ smallL2 Λ κ := by
  have h0 := abs_nonneg Λ
  have hM8 : 8 ≤ bigM2 Λ κ := by unfold bigM2; nlinarith
  refine ⟨hM8, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
  · unfold bigM2; nlinarith [sq_nonneg (κ - 1)]
  · unfold bigM2; nlinarith [sq_nonneg κ]
  · unfold bigL2; linarith
  · unfold smallL2; unfold bigL2 at *; nlinarith
  · unfold smallL2; unfold bigL2 at *; nlinarith

/-- `zNorm_le_of_bounds` stated on `Δ_J = deltaJ` (the model triangle). -/
theorem zNorm_le_of_bounds_J {t₀ δ α a b : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α)
    (hα1 : α < 1) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ))
    (ha : ∀ p ∈ deltaJ t₀ δ, |f p| ≤ a)
    (hb : ∀ p ∈ deltaJ t₀ δ, |partialU (deltaJ t₀ δ) f p| ≤ b ∧
      |partialV (deltaJ t₀ δ) f p| ≤ b) :
    zNorm α (deltaJ t₀ δ) f ≤ ENNReal.ofReal (a + 3 * b) :=
  zNorm_le_of_bounds hδ hδ1 hα hα1 hf ha hb

/-- Numerical facts with `M, l` named. -/
theorem l_facts' {Λ κ M l : ℝ} (hκ : 1 ≤ κ) (hM : M = bigM2 Λ κ) (hl : l = smallL2 Λ κ) :
    8 ≤ M ∧ κ + 1 ≤ M ∧ |Λ| ≤ M / 4 ∧ 4 * M + 2 ≤ l ∧ |Λ| ≤ l ∧ 1 ≤ l := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := l_facts (Λ := Λ) hκ
  subst hM hl
  refine ⟨h1, h2, h3, ?_, by linarith, by linarith⟩
  unfold smallL2 bigL2 at *
  nlinarith

end CriticalCollapse.ReadyD179
