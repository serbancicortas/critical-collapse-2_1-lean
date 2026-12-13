module

public import CriticalCollapse.Proofs.Znorm186.SemiAlgebra

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull
open scoped ENNReal

/-- Graph node CTX-L1: a C¹ function with
first partials bounded by b has Z seminorm at most `3b` on width at most one. -/
theorem zSemi_le_three {t₀ δ α b : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) (hb : 0 ≤ b)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ))
    (hfirst : ∀ j : Bool, ∀ p ∈ deltaJ t₀ δ, |pd (deltaJ t₀ δ) j f p| ≤ b) :
    zSemi α (deltaJ t₀ δ) f ≤ ENNReal.ofReal (3*b) := by
  have hp : δ^(1-(α-1/2)) ≤ 1 :=
    Real.rpow_le_one hδ.le hδ1 (by linarith)
  have hz := (c3xZ1_lipschitz t₀ δ α hδ hδ1 hα hα1 f hf).1
  change zSemi α (deltaJ t₀ δ) f ≤ ENNReal.ofReal (3*δ^(1-(α-1/2))) * c1Semi (deltaJ t₀ δ) f at hz
  refine hz.trans ?_
  have h1 := ctxL1_c1Semi_le hfirst
  calc _ ≤ ENNReal.ofReal (3*δ^(1-(α-1/2))) * ENNReal.ofReal b := mul_le_mul' le_rfl h1
    _ = ENNReal.ofReal (3*δ^(1-(α-1/2))*b) := by rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (3*b) := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Graph node CTX-L1 (225–228): the actual
Q and exponential seminorm bounds, keeping their source constants `3k`, `3k²`. -/
theorem ctxL1_qExp_zSemi {Λ t₀ δ α k : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    zSemi α (deltaJ t₀ δ) (fun p => (loc4R t₀ δ X.1 p)⁻¹) ≤ ENNReal.ofReal (3*k) ∧
    zSemi α (deltaJ t₀ δ) (fun p => Real.exp (X.2.1 p)) ≤ ENNReal.ofReal (3*k^2) := by
  rcases hκ with ⟨hk,_hΛ,_hω0,hexp,_hr1,_hr2,hω1,_hφ1,_hQ0,hQ1⟩
  have hD := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨hR,_hfac,hRpos⟩ := ctxRepr_radiusFactor hδ hX
  have hQreg : ContDiffOn ℝ 1 (fun p => (loc4R t₀ δ X.1 p)⁻¹) (deltaJ t₀ δ) :=
    (hR.of_le (by norm_num)).inv
    (fun p hp => (hRpos p hp).ne')
  constructor
  · exact zSemi_le_three hδ hδ1 hα hα1 (by linarith) hQreg hQ1
  have hω : ContDiffOn ℝ 1 X.2.1 (deltaJ t₀ δ) := hX.2.1.of_le (by norm_num)
  apply zSemi_le_three hδ hδ1 hα hα1 (sq_nonneg k) hω.exp
  intro j p hp
  have he := hexp p hp
  have hw := hω1 j p hp
  simp only [Real.log_exp] at he hw
  have he' : Real.exp (X.2.1 p) ≤ k :=
    (Real.exp_le_exp.mpr (le_abs_self _)).trans he
  have hder := partial_exp (hD p hp) (hω.differentiableOn (by norm_num) p hp)
  have hj : pd (deltaJ t₀ δ) j (fun q => Real.exp (X.2.1 q)) p =
      Real.exp (X.2.1 p) * pd (deltaJ t₀ δ) j X.2.1 p := by
    cases j
    · exact hder.2
    · exact hder.1
  rw [hj,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc _ ≤ k*k := mul_le_mul he' hw (abs_nonneg _) (by linarith)
    _ = _ := by ring

/-- Graph node CTX-L1: first scalar/lapse
seminorms are at most z₁ and first averaged-radius seminorms at most 3z₁. -/
theorem ctxL1_firstFactor_zSemi {Λ t₀ δ α z₁ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hα : 1/2 < α) (hα1 : α < 1)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁) :
    (∀ j : Bool, zSemi α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j X.2.2) ≤ ENNReal.ofReal z₁) ∧
    (∀ j : Bool, zSemi α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j X.2.1) ≤ ENNReal.ofReal z₁) ∧
    (∀ j : Bool, zSemi α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (loc4R t₀ δ X.1)) ≤
      ENNReal.ofReal (3*z₁)) := by
  have hr : c3xWeightedDerivativeSize 2 α (deltaJ t₀ δ) X.1 ≤ ENNReal.ofReal z₁ :=
    (le_trans le_self_add le_self_add).trans hz
  have hw : c3xWeightedDerivativeSize 1 α (deltaJ t₀ δ) X.2.1 ≤ ENNReal.ofReal z₁ :=
    (le_trans le_add_self le_self_add).trans hz
  have hφ : c3xWeightedDerivativeSize 1 α (deltaJ t₀ δ) X.2.2 ≤ ENNReal.ofReal z₁ :=
    le_add_self.trans hz
  refine ⟨fun j => (ctxL1_firstSemi_le_size j).trans hφ,
    fun j => (ctxL1_firstSemi_le_size j).trans hw, fun j => ?_⟩
  refine (ctxL1_avgRadius_first_zSemi hδ hα hα1 hX.1 j).trans ?_
  calc _ ≤ 3*ENNReal.ofReal z₁ := by gcongr
    _ = ENNReal.ofReal (3*z₁) := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num

end CriticalCollapse.Znorm186
