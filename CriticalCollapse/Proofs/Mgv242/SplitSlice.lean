module

public import CriticalCollapse.Proofs.Mgv242.Main

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230 MeasureTheory
open scoped ENNReal

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hΛ : Λ < 0) {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
  (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
include hd hΛ hDp hv hu

lemma generatorRadius_strictMono {t : ℝ} (ht : t ∈ Ico u₀ a) :
    StrictMonoOn (generatorRadius hd hDp hv hu (Mg155.uB D r t))
      (Icc (r (u₀,t)) (r (u₀,a))) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (generatorRadius_continuousOn hd hΛ hDp hv hu ht)
    (fun x hx => ?_)
  rw [interior_Icc] at hx
  have hx' : x ∈ Icc (r (u₀,t)) (r (u₀,a)) := Ioo_subset_Icc_self hx
  have hd1 := generatorRadius_hasDeriv hd hΛ hDp hv hu ht hx'
  rw [← volumeForm_eq hd hΛ hDp hv hu ht hx'] at hd1
  rw [(hd1.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
  exact volumeForm_pos_at hd hΛ hDp hv hu ht hx'

/-- Slice change of variables for nonnegative measurable test functions (no integrability
hypothesis): `∫⁻_{[r(u₀,t),r₁]} g(ρ(r₀)) 𝐯 dr₀ = ∫⁻_{[0,ρ(r₁)]} g`. -/
lemma slice_lintegral {t : ℝ} (ht : t ∈ Ico u₀ a) {r₁ : ℝ}
    (h1 : r (u₀,t) ≤ r₁) (h2 : r₁ ≤ r (u₀,a)) {g : ℝ → ℝ≥0∞} :
    ∫⁻ x in Icc (r (u₀,t)) r₁, g (generatorRadius hd hDp hv hu (Mg155.uB D r t) x) *
        ENNReal.ofReal (volumeForm hd hDp hv hu (Mg155.uB D r t) x) =
      ∫⁻ y in Icc 0 (generatorRadius hd hDp hv hu (Mg155.uB D r t) r₁), g y := by
  set f := generatorRadius hd hDp hv hu (Mg155.uB D r t) with hf
  have hsub : Icc (r (u₀,t)) r₁ ⊆ Icc (r (u₀,t)) (r (u₀,a)) := Icc_subset_Icc_right h2
  have hmono : StrictMonoOn f (Icc (r (u₀,t)) r₁) :=
    (generatorRadius_strictMono hd hΛ hDp hv hu ht).mono hsub
  have himg : f '' Icc (r (u₀,t)) r₁ = Icc 0 (f r₁) := by
    have := ((generatorRadius_continuousOn hd hΛ hDp hv hu ht).mono hsub).image_Icc_of_monotoneOn
      h1 hmono.monotoneOn
    rw [this, generatorRadius_start hd hΛ hDp hv hu ht]
  have := lintegral_image_eq_lintegral_abs_deriv_mul (f := f)
    (f' := volumeForm hd hDp hv hu (Mg155.uB D r t)) measurableSet_Icc
    (fun x hx => by
      have hx' := hsub hx
      have hd1 := generatorRadius_hasDeriv hd hΛ hDp hv hu ht hx'
      rw [← volumeForm_eq hd hΛ hDp hv hu ht hx'] at hd1
      exact hd1.mono hsub) hmono.injOn g
  rw [himg] at this
  rw [this]
  refine setLIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
  rw [abs_of_pos (volumeForm_pos_at hd hΛ hDp hv hu ht (hsub hx)), mul_comm]

end
end CriticalCollapse.Mgv242
