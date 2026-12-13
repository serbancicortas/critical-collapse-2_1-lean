module

public import CriticalCollapse.Proofs.Mgv242.Carriers

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hΛ : Λ < 0) {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
  (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
include hd hΛ hDp hv hu

/-- `r` is differentiable within `D` at every point of `D`. -/
lemma r_differentiable {p : ℝ × ℝ} (hp : p ∈ D) : DifferentiableWithinAt ℝ r D p := by
  have hsol := hd.2.2.2.2.2.1
  exact DoubleNull.differentiableWithinAt_of_contDiffOn hsol.2.2.2.1
    (by exact_mod_cast (show k + 1 ≠ 0 by omega)) hp

lemma slice_radius_nonneg {t : ℝ} (ht : t ∈ Icc u₀ a) (hta : t < a) {v : ℝ} (hv' : v ∈ Icc t a) :
    0 ≤ r (t,v) :=
  (hd.2.2.2.2.2.2.1 _ (hDp (Mg155.mem_deltaP_iff.mpr
    ⟨hu.1.trans ht.1, hv'.1, hv'.2, hta⟩))).1

/-- Domain of the generators at a time `uB t`: the initial radii `r₀ ∈ [r(u₀,t), r_*]`. -/
lemma generatorRadii_eq {t : ℝ} (ht : t ∈ Ico u₀ a) :
    generatorRadii hd hDp hv hu (Mg155.uB D r t) = Icc (r (u₀,t)) (r (u₀,a)) := by
  have ha : 0 ≤ a := hu.1.trans hu.2.le
  have hm := uB_strictMono hd hDp hΛ ha
  have hmono := radius_slice_strictMono hd hDp hv hu
  have htI : t ∈ Icc u₀ a := ⟨ht.1, ht.2.le⟩
  ext x
  constructor
  · rintro ⟨hr, hs⟩
    obtain ⟨y, hy, hyt⟩ := hs
    have hy' : y = t := hm.injOn ⟨hu.1.trans hy.1.1, hy.2.le⟩
      ⟨hu.1.trans ht.1, ht.2.le⟩ hyt
    subst hy'
    have h1 := generatorV_spec hd hDp hv hu hr
    refine ⟨?_, hr.2⟩
    rw [← h1.2]
    exact hmono.monotoneOn htI h1.1 hy.1.2
  · rintro ⟨h1, h2⟩
    have h0 : 0 ≤ r (u₀,t) := slice_radius_nonneg hd hΛ hDp hv hu ⟨le_rfl, hu.2.le⟩ hu.2 ⟨ht.1, ht.2.le⟩
    have hr : x ∈ Icc 0 (r (u₀,a)) := ⟨h0.trans h1, h2⟩
    refine ⟨hr, t, ⟨⟨ht.1, ?_⟩, ht.2⟩, rfl⟩
    have hs := generatorV_spec hd hDp hv hu hr
    by_contra hnle
    have hlt := lt_of_not_ge hnle
    have h3 : r (u₀,generatorV hd hDp hv hu x hr) < r (u₀,t) := hmono hs.1 htI hlt
    rw [hs.2] at h3
    linarith


lemma sliceInverse_continuousOn :
    ContinuousOn (sliceInverse r u₀ a) (Icc 0 (r (u₀,a))) := by
  have hc := radius_slice_continuous hd hDp hu
  have hmono := radius_slice_strictMono hd hDp hv hu
  have := Gt36P.Chart.gt36_continuousOn_invFunOn (isCompact_Icc (a := u₀) (b := a)) hc
    hmono.injOn
  rwa [radius_slice_image hd hDp hv hu] at this

lemma sliceInverse_mapsTo :
    MapsTo (sliceInverse r u₀ a) (Icc 0 (r (u₀,a))) (Icc u₀ a) :=
  fun _ hx => (sliceInverse_spec hd hDp hv hu hx).1

/-- Inverse function rule within the initial slice: the derivative of the label as a
function of the initial radius is `1 / ∂_v r(u₀,v)`. -/
lemma sliceInverse_hasDeriv {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 (r (u₀,a))) :
    HasDerivWithinAt (sliceInverse r u₀ a)
      (partialV D r (u₀,sliceInverse r u₀ a x₀))⁻¹ (Icc 0 (r (u₀,a))) x₀ := by
  have hs := sliceInverse_spec hd hDp hv hu hx₀
  set V₀ := sliceInverse r u₀ a x₀ with hV₀
  have hmem : ∀ v ∈ Icc u₀ a, ((u₀,v) : ℝ × ℝ) ∈ D := fun v hv' => slice_mem hDp hu hv'
  have hder : HasDerivWithinAt (fun v => r (u₀,v)) (partialV D r (u₀,V₀)) (Icc u₀ a) V₀ :=
    MassGap194.line_deriv (r_differentiable hd hΛ hDp hv hu (hmem V₀ hs.1)) hmem
  have hA : 0 < partialV D r (u₀,V₀) :=
    hv _ (Mg155.mem_deltaP_iff.mpr ⟨hu.1, hs.1.1, hs.1.2, hu.2⟩)
  have hder' : HasFDerivWithinAt (fun v => r (u₀,v))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (partialV D r (u₀,V₀))) (Icc u₀ a)
      (sliceInverse r u₀ a x₀) := hder.hasFDerivWithinAt
  have hct := (sliceInverse_continuousOn hd hΛ hDp hv hu x₀ hx₀)
  have hInv := HasFDerivWithinAt.of_comp_of_leftInverse
    (g := sliceInverse r u₀ a) (f := fun v => r (u₀,v)) (h := id) (s := Icc 0 (r (u₀,a)))
    (t := Icc u₀ a)
    (hct.tendsto_nhdsWithin (sliceInverse_mapsTo hd hΛ hDp hv hu)) hder'
    (hasFDerivWithinAt_id _ _)
    (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (sliceInverse_spec hd hDp hv hu hx).2)
    (f'symm := (partialV D r (u₀,V₀))⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (by
      intro x
      change (partialV D r (u₀,V₀))⁻¹ * (x * partialV D r (u₀,V₀)) = x
      rw [mul_left_comm, inv_mul_cancel₀ hA.ne', mul_one]) hx₀
  simpa using hInv.hasDerivWithinAt


lemma slice_radius_lt {t : ℝ} (ht : t ∈ Ico u₀ a) : r (u₀,t) < r (u₀,a) :=
  radius_slice_strictMono hd hDp hv hu ⟨ht.1, ht.2.le⟩ ⟨hu.2.le, le_rfl⟩ ht.2

lemma le_sliceInverse {t : ℝ} (ht : t ∈ Ico u₀ a) {x : ℝ}
    (hx : x ∈ Icc (r (u₀,t)) (r (u₀,a))) :
    t ≤ sliceInverse r u₀ a x := by
  have h0 : 0 ≤ r (u₀,t) :=
    slice_radius_nonneg hd hΛ hDp hv hu ⟨le_rfl, hu.2.le⟩ hu.2 ⟨ht.1, ht.2.le⟩
  have hs := sliceInverse_spec hd hDp hv hu (x := x) ⟨h0.trans hx.1, hx.2⟩
  by_contra hnle
  have hlt := lt_of_not_ge hnle
  have h3 : r (u₀,sliceInverse r u₀ a x) < r (u₀,t) :=
    radius_slice_strictMono hd hDp hv hu hs.1 ⟨ht.1, ht.2.le⟩ hlt
  rw [hs.2] at h3
  linarith [hx.1]

/-- The radius of the generator `χ_{u₀,r₀}` at the normalized time `uB t`. -/
lemma generatorRadius_eq {t : ℝ} (ht : t ∈ Ico u₀ a) {x : ℝ}
    (hx : x ∈ Icc (r (u₀,t)) (r (u₀,a))) :
    generatorRadius hd hDp hv hu (Mg155.uB D r t) x = r (t,sliceInverse r u₀ a x) := by
  have hx' := (generatorRadii_eq hd hΛ hDp hv hu ht) ▸ hx
  obtain ⟨hr, hs⟩ := hx'
  have ha : 0 ≤ a := hu.1.trans hu.2.le
  unfold generatorRadius
  simp only [hr, hs, ↓reduceDIte]
  have e : timeInverse D r a (Mg155.uB D r t)
      (image_mono Ico_subset_Icc_self (generatorTimes_mem hd hDp hv hu hr hs)) = t :=
    timeInverse_uB hd hΛ hDp ha ⟨hu.1.trans ht.1, ht.2.le⟩
  simp only [chi, e]
  exact congrArg (fun z => r (t,z)) (generatorV_eq_sliceInverse hd hDp hv hu hr)

/-- The derivative of `r₀ ↦ r(χ_{u₀,r₀}(uB t))` within its domain `[r(u₀,t), r_*]`. -/
lemma generatorRadius_hasDeriv {t : ℝ} (ht : t ∈ Ico u₀ a) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (r (u₀,t)) (r (u₀,a))) :
    HasDerivWithinAt (generatorRadius hd hDp hv hu (Mg155.uB D r t))
      (partialV D r (t,sliceInverse r u₀ a x₀) /
        partialV D r (u₀,sliceInverse r u₀ a x₀)) (Icc (r (u₀,t)) (r (u₀,a))) x₀ := by
  have h0 : 0 ≤ r (u₀,t) :=
    slice_radius_nonneg hd hΛ hDp hv hu ⟨le_rfl, hu.2.le⟩ hu.2 ⟨ht.1, ht.2.le⟩
  have hsub : Icc (r (u₀,t)) (r (u₀,a)) ⊆ Icc 0 (r (u₀,a)) :=
    Icc_subset_Icc_left h0
  have hr0 : x₀ ∈ Icc 0 (r (u₀,a)) := hsub hx₀
  have hs0 := sliceInverse_spec hd hDp hv hu hr0
  have hderV := (sliceInverse_hasDeriv hd hΛ hDp hv hu hr0).mono hsub
  have hmem : ∀ v ∈ Icc t a, ((t,v) : ℝ × ℝ) ∈ D := fun v hv' =>
    hDp (Mg155.mem_deltaP_iff.mpr ⟨hu.1.trans ht.1, hv'.1, hv'.2, ht.2⟩)
  have hline : HasDerivWithinAt (fun v => r (t,v))
      (partialV D r (t,sliceInverse r u₀ a x₀)) (Icc t a) (sliceInverse r u₀ a x₀) :=
    MassGap194.line_deriv (r_differentiable hd hΛ hDp hv hu
      (hmem _ ⟨le_sliceInverse hd hΛ hDp hv hu ht hx₀, hs0.1.2⟩)) hmem
  have hcomp := hline.scomp x₀ hderV (fun x hx =>
    ⟨le_sliceInverse hd hΛ hDp hv hu ht hx, (sliceInverse_spec hd hDp hv hu (hsub hx)).1.2⟩)
  have hcomp' := hcomp.congr (fun x hx => generatorRadius_eq hd hΛ hDp hv hu ht hx)
      (generatorRadius_eq hd hΛ hDp hv hu ht hx₀)
  convert hcomp' using 1
  simp [div_eq_mul_inv, mul_comm]

/-- Explicit form of the volume form: `𝐯 = ∂_v r(t,v) / ∂_v r(u₀,v)` at the label
`v = v(r₀)`, i.e. the Jacobian `dr/dr₀` of `r₀ ↦ r(χ_{u₀,r₀}(s))`. -/
lemma volumeForm_eq {t : ℝ} (ht : t ∈ Ico u₀ a) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (r (u₀,t)) (r (u₀,a))) :
    volumeForm hd hDp hv hu (Mg155.uB D r t) x₀ =
      partialV D r (t,sliceInverse r u₀ a x₀) /
        partialV D r (u₀,sliceInverse r u₀ a x₀) := by
  unfold volumeForm
  rw [generatorRadii_eq hd hΛ hDp hv hu ht,
    (generatorRadius_hasDeriv hd hΛ hDp hv hu ht hx₀).derivWithin
      (uniqueDiffOn_Icc (slice_radius_lt hd hΛ hDp hv hu ht) x₀ hx₀)]

end
end CriticalCollapse.Mgv242
