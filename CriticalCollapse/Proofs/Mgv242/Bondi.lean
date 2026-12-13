module

public import CriticalCollapse.Proofs.Mgv242.Ode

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

/-- The indexed generator `χ_{u₀,r₀}` at a time `uB t` is the Bondi image `Φ(t,v(r₀))`. -/
lemma chi_eq_chartMap {r₀ : ℝ} (hr : r₀ ∈ Icc 0 (r (u₀,a))) {t : ℝ}
    (ht : t ∈ Icc u₀ (generatorV hd hDp hv hu r₀ hr) ∩ Iio a)
    (hs : Mg155.uB D r t ∈ generatorTimes hd hDp hv hu r₀ hr) :
    chi hd hDp hv hu r₀ hr (Mg155.uB D r t) hs =
      Cont180.chartMap (Mg155.uB D r) r (t,generatorV hd hDp hv hu r₀ hr) := by
  have ha : 0 ≤ a := hu.1.trans hu.2.le
  have e : timeInverse D r a (Mg155.uB D r t)
      (image_mono Ico_subset_Icc_self (generatorTimes_mem hd hDp hv hu hr hs)) = t :=
    timeInverse_uB hd hΛ hDp ha ⟨hu.1.trans ht.1.1, ht.2.le⟩
  simp only [chi, Cont180.chartMap, e]

/-- The Bondi ODE of the volume form (MASS-GAP L333): along the generator `χ_{u₀,r₀}`,
`d𝐯/ds = -(1/2) ∂_r γ̄(χ(s)) 𝐯`, derivative within the parameter interval of the
generator, `∂_r γ̄` the Bondi radial derivative of `γ̄` within `Φ(Δ_p)`. -/
lemma volumeForm_hasDeriv {r₀ : ℝ} (hr : r₀ ∈ Icc 0 (r (u₀,a))) {s : ℝ}
    (hs : s ∈ generatorTimes hd hDp hv hu r₀ hr) :
    HasDerivWithinAt (fun s' => volumeForm hd hDp hv hu s' r₀)
      (-(1 / 2) * partialV (Cont180.bondiImage D r a) (Cont180.bondiGamBar D r a)
          (chi hd hDp hv hu r₀ hr s hs) * volumeForm hd hDp hv hu s r₀)
      (generatorTimes hd hDp hv hu r₀ hr) s := by
  obtain ⟨t, ht, rfl⟩ := hs
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hsol := hd.2.2.2.2.2.1
  obtain ⟨htI, -, hxr⟩ := time_le_label hd hΛ hDp hv hu hr ht
  have hV := generatorV_spec hd hDp hv hu hr
  set V₀ := generatorV hd hDp hv hu r₀ hr with hV₀
  have hp : (t, V₀) ∈ Mg155.deltaP a :=
    Mg155.mem_deltaP_iff.mpr ⟨hu.1.trans ht.1.1, ht.1.2, hV.1.2, ht.2⟩
  have hder := volumeForm_hasDeriv_dn hd hΛ hDp hv hu hr ht
  rw [← hV₀] at hder
  rw [chi_eq_chartMap hd hΛ hDp hv hu hr ht ⟨t, ht, rfl⟩]
  have hmem : Cont180.chartMap (Mg155.uB D r) r (t, V₀) ∈ Cont180.bondiImage D r a :=
    mem_image_of_mem _ hp
  have hB3 := Cont180.clause_B3 hΛ hd ha hDp hv _ hmem
  have hgam := Cont180.val_gam hΛ hd ha hDp hv hp
  obtain ⟨-, -, -, -, -, -, hAS⟩ := Cont180.bondi_ctx hΛ hd ha hDp hv
  have hAV := (hAS _ hp).1
  have hA : 0 < partialV D r (t, V₀) := hv _ hp
  have hA0 : 0 < partialV D r (u₀, V₀) :=
    hv _ (Mg155.mem_deltaP_iff.mpr ⟨hu.1, hV.1.1, hV.1.2, hu.2⟩)
  have hC : 0 < partialV D r (t, t) :=
    hv _ (Mg155.diag_mem_deltaP ⟨hu.1.trans ht.1.1, ht.2⟩)
  have hwave := (hsol.2.2.2.2.2.2 (t, V₀) (hDp hp)).2.1
  have hvf : volumeForm hd hDp hv hu (Mg155.uB D r t) r₀ =
      partialV D r (t, V₀) / partialV D r (u₀, V₀) := by
    rw [volumeForm_eq hd hΛ hDp hv hu htI hxr,
      ← generatorV_eq_sliceInverse hd hDp hv hu hr]
  have hq2 : (Cont180.chartMap (Mg155.uB D r) r (t, V₀)).2 = r (t, V₀) := rfl
  rw [hB3, hgam, hq2, hvf]
  convert hder using 1
  simp only [Cont180.bondiC, hAV]
  have hΩ := hsol.2.2.2.2.2.1 (t, V₀) (hDp hp)
  have hΛ' : |Λ| = -Λ := abs_of_neg hΛ
  have hwave' : partialU D (partialV D r) (t, V₀) = Λ * Ω (t, V₀) * r (t, V₀) / 2 := by
    linarith
  rw [hwave', hΛ']
  field_simp

end
end CriticalCollapse.Mgv242
