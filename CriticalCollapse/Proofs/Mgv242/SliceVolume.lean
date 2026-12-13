module

public import CriticalCollapse.Proofs.Mgv242.Bounds

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230 MeasureTheory

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hΛ : Λ < 0) {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
  (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
include hd hΛ hDp hv hu

lemma label_mem_deltaP {t : ℝ} (ht : t ∈ Ico u₀ a) {x : ℝ}
    (hx : x ∈ Icc (r (u₀,t)) (r (u₀,a))) :
    (t, sliceInverse r u₀ a x) ∈ Mg155.deltaP a ∧
      (u₀, sliceInverse r u₀ a x) ∈ Mg155.deltaP a := by
  have h0 : 0 ≤ r (u₀,t) :=
    slice_radius_nonneg hd hΛ hDp hv hu ⟨le_rfl, hu.2.le⟩ hu.2 ⟨ht.1, ht.2.le⟩
  have hs := sliceInverse_spec hd hDp hv hu (x := x) ⟨h0.trans hx.1, hx.2⟩
  exact ⟨Mg155.mem_deltaP_iff.mpr ⟨hu.1.trans ht.1,
      le_sliceInverse hd hΛ hDp hv hu ht hx, hs.1.2, ht.2⟩,
    Mg155.mem_deltaP_iff.mpr ⟨hu.1, hs.1.1, hs.1.2, hu.2⟩⟩

lemma volumeForm_pos_at {t : ℝ} (ht : t ∈ Ico u₀ a) {x : ℝ}
    (hx : x ∈ Icc (r (u₀,t)) (r (u₀,a))) :
    0 < volumeForm hd hDp hv hu (Mg155.uB D r t) x := by
  rw [volumeForm_eq hd hΛ hDp hv hu ht hx]
  obtain ⟨h1, h2⟩ := label_mem_deltaP hd hΛ hDp hv hu ht hx
  exact div_pos (hv _ h1) (hv _ h2)

lemma generatorRadius_continuousOn {t : ℝ} (ht : t ∈ Ico u₀ a) :
    ContinuousOn (generatorRadius hd hDp hv hu (Mg155.uB D r t))
      (Icc (r (u₀,t)) (r (u₀,a))) :=
  fun x hx => (generatorRadius_hasDeriv hd hΛ hDp hv hu ht hx).continuousWithinAt

lemma generatorRadius_start {t : ℝ} (ht : t ∈ Ico u₀ a) :
    generatorRadius hd hDp hv hu (Mg155.uB D r t) (r (u₀,t)) = 0 := by
  have hx : r (u₀,t) ∈ Icc (r (u₀,t)) (r (u₀,a)) :=
    ⟨le_rfl, (slice_radius_lt hd hΛ hDp hv hu ht).le⟩
  rw [generatorRadius_eq hd hΛ hDp hv hu ht hx]
  have h0 : 0 ≤ r (u₀,t) :=
    slice_radius_nonneg hd hΛ hDp hv hu ⟨le_rfl, hu.2.le⟩ hu.2 ⟨ht.1, ht.2.le⟩
  have hs := sliceInverse_spec hd hDp hv hu (x := r (u₀,t))
    ⟨h0, (slice_radius_lt hd hΛ hDp hv hu ht).le⟩
  have : sliceInverse r u₀ a (r (u₀,t)) = t :=
    (radius_slice_strictMono hd hDp hv hu).injOn hs.1 ⟨ht.1, ht.2.le⟩ hs.2
  rw [this]
  exact (hd.2.2.2.2.2.2.1 _ (hDp (Mg155.mem_deltaP_iff.mpr
    ⟨hu.1.trans ht.1, le_rfl, ht.2.le, ht.2⟩))).2.mpr rfl

lemma generatorRadius_monotone {t : ℝ} (ht : t ∈ Ico u₀ a) :
    MonotoneOn (generatorRadius hd hDp hv hu (Mg155.uB D r t))
      (Icc (r (u₀,t)) (r (u₀,a))) :=
  mono_convex (convex_Icc _ _)
    (f' := fun x => volumeForm hd hDp hv hu (Mg155.uB D r t) x)
    (fun x hx => by
      rw [volumeForm_eq hd hΛ hDp hv hu ht hx]
      exact generatorRadius_hasDeriv hd hΛ hDp hv hu ht hx)
    (fun x hx => (volumeForm_pos_at hd hΛ hDp hv hu ht hx).le)

lemma volumeForm_continuousOn {t : ℝ} (ht : t ∈ Ico u₀ a) :
    ContinuousOn (volumeForm hd hDp hv hu (Mg155.uB D r t))
      (Icc (r (u₀,t)) (r (u₀,a))) := by
  have hsol := hd.2.2.2.2.2.1
  have h0 : 0 ≤ r (u₀,t) :=
    slice_radius_nonneg hd hΛ hDp hv hu ⟨le_rfl, hu.2.le⟩ hu.2 ⟨ht.1, ht.2.le⟩
  have hsub : Icc (r (u₀,t)) (r (u₀,a)) ⊆ Icc 0 (r (u₀,a)) := Icc_subset_Icc_left h0
  have hVc := (sliceInverse_continuousOn hd hΛ hDp hv hu).mono hsub
  have hAc : ContinuousOn (partialV D r) D := fun p hp =>
    (Cont180.dn_dA hsol hp).continuousWithinAt
  have e1 : ContinuousOn (fun x => partialV D r (t, sliceInverse r u₀ a x))
      (Icc (r (u₀,t)) (r (u₀,a))) :=
    hAc.comp ((continuousOn_const.prodMk hVc)) (fun x hx =>
      hDp (label_mem_deltaP hd hΛ hDp hv hu ht hx).1)
  have e2 : ContinuousOn (fun x => partialV D r (u₀, sliceInverse r u₀ a x))
      (Icc (r (u₀,t)) (r (u₀,a))) :=
    hAc.comp ((continuousOn_const.prodMk hVc)) (fun x hx =>
      hDp (label_mem_deltaP hd hΛ hDp hv hu ht hx).2)
  refine (e1.div e2 (fun x hx => (hv _ (label_mem_deltaP hd hΛ hDp hv hu ht hx).2).ne')).congr
    (fun x hx => volumeForm_eq hd hΛ hDp hv hu ht hx)

/-- Change of variables in `r₀` at a fixed time: for `r₀ ↦ ρ(s,r₀) = r(χ_{u₀,r₀}(s))`
increasing from `0` (at `r₀ = r(u₀,t)`, the generator reaching the centre at time
`s = u_B(t)`) with `dρ/dr₀ = 𝐯`, `∫ g(ρ(r₀)) 𝐯 dr₀ = ∫₀^{ρ(r₁)} g`. -/
lemma slice_change_of_variables {t : ℝ} (ht : t ∈ Ico u₀ a) {r₁ : ℝ}
    (h1 : r (u₀,t) ≤ r₁) (h2 : r₁ ≤ r (u₀,a)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 (generatorRadius hd hDp hv hu (Mg155.uB D r t) r₁))) :
    ∫ x in (r (u₀,t))..r₁, g (generatorRadius hd hDp hv hu (Mg155.uB D r t) x) *
        volumeForm hd hDp hv hu (Mg155.uB D r t) x =
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu (Mg155.uB D r t) r₁, g y := by
  set f := generatorRadius hd hDp hv hu (Mg155.uB D r t) with hf
  have hsub : Icc (r (u₀,t)) r₁ ⊆ Icc (r (u₀,t)) (r (u₀,a)) := Icc_subset_Icc_right h2
  have hfc : ContinuousOn f (Icc (r (u₀,t)) r₁) :=
    (generatorRadius_continuousOn hd hΛ hDp hv hu ht).mono hsub
  have hmono : MonotoneOn f (Icc (r (u₀,t)) r₁) :=
    (generatorRadius_monotone hd hΛ hDp hv hu ht).mono hsub
  have hf0 : f (r (u₀,t)) = 0 := generatorRadius_start hd hΛ hDp hv hu ht
  have himg : f '' Icc (r (u₀,t)) r₁ ⊆ Icc 0 (f r₁) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hf0 ▸ hmono ⟨le_rfl, h1⟩ hx hx.1, hmono hx ⟨h1, le_rfl⟩ hx.2⟩
  have hgc : ContinuousOn g (f '' Icc (r (u₀,t)) r₁) := hg.mono himg
  have := intervalIntegral.integral_comp_mul_deriv''' (a := r (u₀,t)) (b := r₁) (f := f)
    (f' := volumeForm hd hDp hv hu (Mg155.uB D r t)) (g := g)
    (by rw [uIcc_of_le h1]; exact hfc)
    (by
      intro x hx
      rw [min_eq_left h1, max_eq_right h1] at hx
      have hx' : x ∈ Icc (r (u₀,t)) (r (u₀,a)) := hsub ⟨hx.1.le, hx.2.le⟩
      have hd1 := generatorRadius_hasDeriv hd hΛ hDp hv hu ht hx'
      rw [← volumeForm_eq hd hΛ hDp hv hu ht hx'] at hd1
      have hdA := hd1.hasDerivAt (Icc_mem_nhds hx.1 (hx.2.trans_le h2))
      exact hdA.hasDerivWithinAt)
    (by
      rw [min_eq_left h1, max_eq_right h1]
      exact hgc.mono (image_mono Ioo_subset_Icc_self))
    (by
      rw [uIcc_of_le h1]
      exact hgc.integrableOn_compact (isCompact_Icc.image_of_continuousOn hfc))
    (by
      rw [uIcc_of_le h1]
      have hvc := (volumeForm_continuousOn hd hΛ hDp hv hu ht).mono hsub
      refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      exact ((hg.comp hfc (fun x hx => himg ⟨x, hx, rfl⟩)).mul hvc))
  rw [hf0] at this
  exact this

end
end CriticalCollapse.Mgv242
