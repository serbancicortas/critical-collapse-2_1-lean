module

public import CriticalCollapse.Proofs.Mgi284.WeightedMeasure

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H1-IMP#weighted-energy`:
the slice Jacobian substitution and integrability equivalence hold for arbitrary
real densities, including the integrable weighted centre singularities. -/
theorem mgH1Imp_slice_change {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {t : ℝ} (ht : t ∈ Ico u₀ a)
    {r₁ : ℝ} (h1 : r (u₀,t) ≤ r₁) (h2 : r₁ ≤ r (u₀,a)) (g : ℝ → ℝ) :
    ((∫ x in (r (u₀,t))..r₁, g (generatorRadius hd hDp hv hu (uB D r t) x) *
      volumeForm hd hDp hv hu (uB D r t) x) =
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu (uB D r t) r₁, g y) ∧
    (IntervalIntegrable (fun x => g (generatorRadius hd hDp hv hu (uB D r t) x) *
      volumeForm hd hDp hv hu (uB D r t) x) volume (r (u₀,t)) r₁ ↔
      IntervalIntegrable g volume 0 (generatorRadius hd hDp hv hu (uB D r t) r₁)) := by
  let f := generatorRadius hd hDp hv hu (uB D r t)
  let v := volumeForm hd hDp hv hu (uB D r t)
  have hsub : Icc (r (u₀,t)) r₁ ⊆ Icc (r (u₀,t)) (r (u₀,a)) := Icc_subset_Icc_right h2
  have hfc : ContinuousOn f (uIcc (r (u₀,t)) r₁) := by
    rw [uIcc_of_le h1]
    exact (generatorRadius_continuousOn hd hΛ hDp hv hu ht).mono hsub
  have hfd : ∀ x ∈ Ioo (min (r (u₀,t)) r₁) (max (r (u₀,t)) r₁),
      HasDerivAt f (v x) x := by
    intro x hx
    rw [min_eq_left h1,max_eq_right h1] at hx
    have hx' := hsub ⟨hx.1.le,hx.2.le⟩
    have hh := generatorRadius_hasDeriv hd hΛ hDp hv hu ht hx'
    rw [← volumeForm_eq hd hΛ hDp hv hu ht hx'] at hh
    exact hh.hasDerivAt (Icc_mem_nhds hx.1 (hx.2.trans_le h2))
  have hvn : ∀ x ∈ Ioo (min (r (u₀,t)) r₁) (max (r (u₀,t)) r₁), 0 ≤ v x := by
    intro x hx
    rw [min_eq_left h1,max_eq_right h1] at hx
    exact (volumeForm_pos_at hd hΛ hDp hv hu ht (hsub ⟨hx.1.le,hx.2.le⟩)).le
  have hf0 : f (r (u₀,t)) = 0 := generatorRadius_start hd hΛ hDp hv hu ht
  have he := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g) hfc hfd hvn
  have hi := intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg (g := g) hfc hfd hvn
  simp only [smul_eq_mul,Function.comp_apply,mul_comm, hf0] at he hi
  exact ⟨he,hi⟩

end CriticalCollapse.Mgi284
