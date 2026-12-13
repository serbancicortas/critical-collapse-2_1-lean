module

public import CriticalCollapse.Proofs.ReadyD179.H3Ops
public import CriticalCollapse.Proofs.ReadyD179.Consts

/-!
# Weighted-norm toolbox for the C3X-H2 factor estimates

Real bounds to `‖·‖_𝒵` (C3X-Z1), additivity, constants, and the Banach-algebra product
(C3X-Z2) in the forms used by steps 1-2.
-/

@[expose] public section
namespace CriticalCollapse.ReadyD179
open Set ZClass DsS3 Abel Loc4 Loc4b SideS SideS2 SideS3

theorem supNorm_add_le (Ω : Set (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ) :
    supNorm Ω (fun p => f p + g p) ≤ supNorm Ω f + supNorm Ω g := by
  unfold supNorm
  refine iSup₂_le fun x hx => ?_
  calc ENNReal.ofReal |f x + g x| ≤ ENNReal.ofReal (|f x| + |g x|) :=
        ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ ≤ ENNReal.ofReal |f x| + ENNReal.ofReal |g x| := ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add (le_iSup₂_of_le x hx le_rfl) (le_iSup₂_of_le x hx le_rfl)

theorem zNorm_add_le (α : ℝ) (Ω : Set (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ) :
    zNorm α Ω (fun p => f p + g p) ≤ zNorm α Ω f + zNorm α Ω g := by
  unfold zNorm
  calc _ ≤ (supNorm Ω f + supNorm Ω g) + (zSemi α Ω f + zSemi α Ω g) :=
        add_le_add (supNorm_add_le Ω f g) (zSemi_add_le α Ω f g)
    _ = _ := by ring

theorem zNorm_const_le (α : ℝ) (Ω : Set (ℝ × ℝ)) (c : ℝ) :
    zNorm α Ω (fun _ => c) ≤ ENNReal.ofReal |c| := by
  unfold zNorm zSemi
  have h1 : supNorm Ω (fun _ => c) ≤ ENNReal.ofReal |c| :=
    supNorm_le_ofReal (fun _ _ => le_rfl)
  have h2 : holderSemi (α - 1 / 2) Ω (fun _ => c) ≤ ENNReal.ofReal 0 :=
    holderSemi_le_ofReal (fun x _ y _ _ => by simp)
  have h3 : weightedSemi α Ω (fun _ => c) ≤ ENNReal.ofReal 0 :=
    weightedSemi_le_ofReal (fun x _ y _ _ _ => by simp)
  simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h2 h3
  rw [h2, h3]; simpa using h1

/-- C3X-Z1 as used in step 1: pointwise bounds on `f` and its two first partials
give `‖f‖_𝒵 ≤ a + 3b` (`0 < δ ≤ 1`, `α ∈ (1/2,1)`). -/
theorem zNorm_le_of_bounds {t₀ δ α a b : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α)
    (hα1 : α < 1) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (sideTriangle t₀ δ))
    (ha : ∀ p ∈ sideTriangle t₀ δ, |f p| ≤ a)
    (hb : ∀ p ∈ sideTriangle t₀ δ, |partialU (sideTriangle t₀ δ) f p| ≤ b ∧
      |partialV (sideTriangle t₀ δ) f p| ≤ b) :
    zNorm α (sideTriangle t₀ δ) f ≤ ENNReal.ofReal (a + 3 * b) := by
  have h := (c3xZ1_lipschitz t₀ δ α hδ hδ1 hα hα1 f hf).2
  rw [sidewaysTriangle_eq] at h
  refine h.trans ?_
  have hb0 : 0 ≤ b := by
    have := hb (0, t₀) ⟨le_rfl, by linarith, by simp, by linarith⟩
    exact (abs_nonneg _).trans this.1
  have h1 : supNorm (sideTriangle t₀ δ) f ≤ ENNReal.ofReal a := supNorm_le_ofReal ha
  have h2 : c1Semi (sideTriangle t₀ δ) f ≤ ENNReal.ofReal b := by
    unfold c1Semi
    refine iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal (max_le (hb x hx).1 (hb x hx).2)
  have ha0 : 0 ≤ a := by
    have := ha (0, t₀) ⟨le_rfl, by linarith, by simp, by linarith⟩
    exact (abs_nonneg _).trans this
  calc _ ≤ ENNReal.ofReal a + 3 * ENNReal.ofReal b := add_le_add h1 (by gcongr)
    _ = ENNReal.ofReal (a + 3 * b) := by
        rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add ha0 (by positivity)]

/-- `‖f‖_𝒵 ≤ a + ⟨f⟩` when `|f| ≤ a` (top-order factors, step 1). -/
theorem zNorm_le_of_sup {α a : ℝ} {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (ha : ∀ p ∈ Ω, |f p| ≤ a) :
    zNorm α Ω f ≤ ENNReal.ofReal a + zSemi α Ω f :=
  add_le_add (supNorm_le_ofReal ha) le_rfl

end CriticalCollapse.ReadyD179
