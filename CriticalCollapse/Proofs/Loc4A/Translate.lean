module

public import CriticalCollapse.Proofs.Loc4A.Cone

/-!
# FL-AB: arbitrary cone vertices

Source:. The source formula (star) uses
vertex-zero coordinates. These definitions transport it by translation only.
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set MeasureTheory intervalIntegral CriticalCollapse.Abel YClass
open scoped Pointwise

/--: formula (star) based at the vertex u0;
ell is the length of the data interval. -/
noncomputable def flatConeInverse (u₀ ℓ : ℝ) (f : ℝ → ℝ) (τ : ℝ) : ℝ :=
  abelInverse ℓ (fun σ => f (u₀ + σ)) (τ - u₀)

/-- Graph node FL-AB: formula
(star) in the original coordinates, with the source's within-interval derivative. -/
theorem flAb_inverse_formula (u₀ ℓ : ℝ) (f : ℝ → ℝ) (τ : ℝ) :
    flatConeInverse u₀ ℓ f τ = f u₀ + (τ - u₀) * ∫ x in (0 : ℝ)..1,
      derivWithin f (Icc u₀ (u₀ + ℓ)) (u₀ + (τ - u₀) * x) *
        (1 - x) ^ (-(1 / 2 : ℝ)) := by
  unfold flatConeInverse abelInverse
  simp only [add_zero]
  have hset : u₀ +ᵥ Icc (0 : ℝ) ℓ = Icc u₀ (u₀ + ℓ) := by
    change (fun x : ℝ => u₀ + x) '' Icc 0 ℓ = _
    rw [image_const_add_Icc, add_zero]
  simp_rw [derivWithin_comp_const_add, hset]

/-- Graph node FL-AB: translating both null
coordinates translates the source argument by the same amount. -/
theorem flAb_cone_translation (u₀ : ℝ) (F : ℝ → ℝ) (v : ℝ) :
    flatCone u₀ F (u₀ + v) = flatCone 0 (fun τ => F (u₀ + τ)) v := by
  unfold flatCone flatA
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  ring

/-- Graph node FL-AB: the translated
inverse reproduces the original cone datum through both closed endpoints. -/
theorem flAb_inversion_translated {u₀ ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc u₀ (u₀ + ℓ))) :
    ContinuousOn (flatConeInverse u₀ ℓ f) (Icc u₀ (u₀ + ℓ)) ∧
    EqOn (flatCone u₀ (flatConeInverse u₀ ℓ f)) f (Icc u₀ (u₀ + ℓ)) ∧
    (∀ G : ℝ → ℝ, ContinuousOn G (Icc u₀ (u₀ + ℓ)) →
      EqOn (flatCone u₀ G) f (Icc u₀ (u₀ + ℓ)) →
      EqOn G (flatConeInverse u₀ ℓ f) (Icc u₀ (u₀ + ℓ))) := by
  let f₀ : ℝ → ℝ := fun σ => f (u₀ + σ)
  have hshift : MapsTo (fun σ : ℝ => u₀ + σ) (Icc 0 ℓ) (Icc u₀ (u₀ + ℓ)) := by
    intro σ hσ
    constructor <;> linarith [hσ.1, hσ.2]
  have hf₀ : ContDiffOn ℝ 1 f₀ (Icc 0 ℓ) :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn hshift
  have hback : MapsTo (fun τ : ℝ => τ - u₀) (Icc u₀ (u₀ + ℓ)) (Icc 0 ℓ) := by
    intro τ hτ
    constructor <;> linarith [hτ.1, hτ.2]
  have hI := flAb_inversion hℓ hf₀
  have he (v : ℝ) :
      flatCone u₀ (flatConeInverse u₀ ℓ f) v =
        flatCone 0 (abelInverse ℓ f₀) (v - u₀) := by
    have h := flAb_cone_translation u₀ (flatConeInverse u₀ ℓ f) (v - u₀)
    simpa [flatConeInverse, f₀] using h
  refine ⟨hI.2.1.comp (continuous_id.sub continuous_const).continuousOn hback, ?_, ?_⟩
  · intro v hv
    rw [he, hI.2.2.1 (hback hv)]
    simp [f₀]
  · intro G hG hGf v hv
    have hGc : ContinuousOn (fun σ => G (u₀ + σ)) (Icc 0 ℓ) :=
      hG.comp (continuous_const.add continuous_id).continuousOn hshift
    have hG₀ : EqOn (flatCone 0 (fun σ => G (u₀ + σ))) f₀ (Icc 0 ℓ) := by
      intro σ hσ
      rw [← flAb_cone_translation]
      exact hGf (hshift hσ)
    have h := hI.2.2.2 _ hGc hG₀ (hback hv)
    simpa [flatConeInverse] using h

end CriticalCollapse.Flat
