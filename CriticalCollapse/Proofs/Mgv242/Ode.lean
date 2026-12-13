module

public import CriticalCollapse.Proofs.Mgv242.Formula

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

/-- On the parameter interval of a generator the label `v(r₀)` is at least the time. -/
lemma time_le_label {r₀ : ℝ} (hr : r₀ ∈ Icc 0 (r (u₀,a))) {t : ℝ}
    (ht : t ∈ Icc u₀ (generatorV hd hDp hv hu r₀ hr) ∩ Iio a) :
    t ∈ Ico u₀ a ∧ r (u₀,t) ∈ Icc 0 r₀ ∧ r₀ ∈ Icc (r (u₀,t)) (r (u₀,a)) := by
  have hs := generatorV_spec hd hDp hv hu hr
  have htI : t ∈ Ico u₀ a := ⟨ht.1.1, ht.2⟩
  have h0 : 0 ≤ r (u₀,t) :=
    slice_radius_nonneg hd hΛ hDp hv hu ⟨le_rfl, hu.2.le⟩ hu.2 ⟨ht.1.1, ht.2.le⟩
  have h1 : r (u₀,t) ≤ r₀ := by
    rw [← hs.2]
    exact (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨ht.1.1, ht.2.le⟩ hs.1 ht.1.2
  exact ⟨htI, ⟨h0, h1⟩, h1, hr.2⟩

/-- The ODE of the volume form along a generator, at the double-null level:
`d𝐯/ds = (2 ∂_v r(t,t))⁻¹ ∂_u∂_v r(t,v) / ∂_v r(u₀,v)` at the label `v = v(r₀)`. -/
lemma volumeForm_hasDeriv_dn {r₀ : ℝ} (hr : r₀ ∈ Icc 0 (r (u₀,a))) {t : ℝ}
    (ht : t ∈ Icc u₀ (generatorV hd hDp hv hu r₀ hr) ∩ Iio a) :
    HasDerivWithinAt (fun s => volumeForm hd hDp hv hu s r₀)
      ((2 * partialV D r (t,t))⁻¹ * partialU D (partialV D r) (t,generatorV hd hDp hv hu r₀ hr) /
        partialV D r (u₀,generatorV hd hDp hv hu r₀ hr))
      (generatorTimes hd hDp hv hu r₀ hr) (Mg155.uB D r t) := by
  have ha : 0 ≤ a := hu.1.trans hu.2.le
  have hm := uB_strictMono hd hDp hΛ ha
  have hsol := hd.2.2.2.2.2.1
  obtain ⟨htI, -, -⟩ := time_le_label hd hΛ hDp hv hu hr ht
  set V₀ := generatorV hd hDp hv hu r₀ hr with hV₀
  have hVs := generatorV_spec hd hDp hv hu hr
  let tf := Function.invFunOn (Mg155.uB D r) (Icc 0 a)
  have hg : ∀ s (hs : s ∈ Mg155.uB D r '' Icc 0 a), tf s = timeInverse D r a s hs := by
    rintro s ⟨x, hx, rfl⟩
    rw [timeInverse_uB hd hΛ hDp ha hx]
    exact hm.injOn.leftInvOn_invFunOn hx
  have htf : ∀ x ∈ Icc 0 a, tf (Mg155.uB D r x) = x := fun x hx =>
    hm.injOn.leftInvOn_invFunOn hx
  have hsub : generatorTimes hd hDp hv hu r₀ hr ⊆ Mg155.uB D r '' Ico 0 a :=
    fun s hs => generatorTimes_mem hd hDp hv hu hr hs
  have hInv := (timeInverse_hasDeriv hd hΛ hDp ⟨hu.1.trans htI.1, htI.2⟩ tf hg).mono hsub
  have hl := hInv.prodMk (hasDerivWithinAt_const (Mg155.uB D r t)
    (generatorTimes hd hDp hv hu r₀ hr) V₀)
  have hmem : ∀ x ∈ Icc u₀ V₀, x < a → ((x, V₀) : ℝ × ℝ) ∈ D := fun x hx hxa =>
    hDp (Mg155.mem_deltaP_iff.mpr ⟨hu.1.trans hx.1, hx.2, hVs.1.2, hxa⟩)
  have hmap : MapsTo (fun s => (tf s, V₀)) (generatorTimes hd hDp hv hu r₀ hr) D := by
    rintro s ⟨x, hx, rfl⟩
    change (tf (Mg155.uB D r x), V₀) ∈ D
    rw [htf x ⟨hu.1.trans hx.1.1, hx.2.le⟩]
    exact hmem x hx.1 hx.2
  have htD : (t, V₀) ∈ D := hmem t ht.1 ht.2
  have hAd : HasFDerivWithinAt (partialV D r) (fderivWithin ℝ (partialV D r) D (t, V₀)) D
      (tf (Mg155.uB D r t), V₀) := by
    rw [htf t ⟨hu.1.trans ht.1.1, ht.2.le⟩]
    exact (Cont180.dn_dA hsol htD).hasFDerivWithinAt
  have hcomp := hAd.comp_hasDerivWithinAt (Mg155.uB D r t) hl hmap
  have hdEq : (fderivWithin ℝ (partialV D r) D (t, V₀))
      ((2 * partialV D r (t,t))⁻¹, 0) =
      (2 * partialV D r (t,t))⁻¹ * partialU D (partialV D r) (t, V₀) := by
    rw [Calc.fderivWithin_eq_partials]
    simp [mul_comm]
  have hcomp2 := (hcomp.div_const (partialV D r (u₀, V₀)))
  rw [hdEq] at hcomp2
  refine hcomp2.congr_of_mem ?_ ⟨t, ht, rfl⟩
  intro s hs
  obtain ⟨x, hx, rfl⟩ := hs
  obtain ⟨hxI, -, hxr⟩ := time_le_label hd hΛ hDp hv hu hr hx
  have e : V₀ = sliceInverse r u₀ a r₀ := generatorV_eq_sliceInverse hd hDp hv hu hr
  rw [volumeForm_eq hd hΛ hDp hv hu hxI hxr, ← e]
  show _ = partialV D r (tf (Mg155.uB D r x), V₀) / _
  rw [htf x ⟨hu.1.trans hx.1.1, hx.2.le⟩]

end
end CriticalCollapse.Mgv242
