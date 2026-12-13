module

public import CriticalCollapse.Proofs.Mgv242.GeomNoC3

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230

/-- Monotonicity on a convex set from a nonnegative within-derivative. -/
lemma mono_convex {S : Set ℝ} (hS : Convex ℝ S) {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ S, HasDerivWithinAt f (f' t) S t) (h0 : ∀ t ∈ S, 0 ≤ f' t) :
    MonotoneOn f S :=
  monotoneOn_of_hasDerivWithinAt_nonneg hS (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => h0 t (interior_subset ht))

/-- Derivative of a function differentiable within `S` along the line `s ↦ (s,v)`. -/
lemma line_deriv_u {S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} {t v : ℝ} {J : Set ℝ}
    (hF : DifferentiableWithinAt ℝ F S (t, v))
    (hmaps : MapsTo (fun s : ℝ => ((s, v) : ℝ × ℝ)) J S) :
    HasDerivWithinAt (fun s => F (s, v)) (partialU S F (t, v)) J t := by
  have hl : HasDerivWithinAt (fun s : ℝ => ((s, v) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) J t :=
    (hasDerivWithinAt_id t J).prodMk (hasDerivWithinAt_const t J v)
  have := hF.hasFDerivWithinAt.comp_hasDerivWithinAt t hl hmaps
  unfold partialU
  exact this

open scoped Classical in
/-- Monotonicity on a convex set when each point carries some nonnegative derivative value. -/
lemma mono_convex' {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → ℝ}
    (hd : ∀ t ∈ S, ∃ d, HasDerivWithinAt f d S t ∧ 0 ≤ d) : MonotoneOn f S := by
  refine mono_convex hS (f' := fun t => if h : t ∈ S then Classical.choose (hd t h) else 0)
    (fun t ht => ?_) (fun t ht => ?_)
  · simp only [ht, ↓reduceDIte]
    exact (Classical.choose_spec (hd t ht)).1
  · simp only [ht, ↓reduceDIte]
    exact (Classical.choose_spec (hd t ht)).2

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hΛ : Λ < 0) {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
  (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
include hd hΛ hDp hv hu

/-- The parameter interval of a generator is convex. -/
lemma generatorTimes_convex {r₀ : ℝ} (hr : r₀ ∈ Icc 0 (r (u₀,a))) :
    Convex ℝ (generatorTimes hd hDp hv hu r₀ hr) := by
  have ha : 0 ≤ a := hu.1.trans hu.2.le
  have hcont := uB_continuous hd hDp hΛ ha
  have hsub : Icc u₀ (generatorV hd hDp hv hu r₀ hr) ∩ Iio a ⊆ Icc 0 a := fun x hx =>
    ⟨hu.1.trans hx.1.1, hx.2.le⟩
  have hI : (Icc u₀ (generatorV hd hDp hv hu r₀ hr) ∩ Iio a).OrdConnected :=
    ordConnected_Icc.inter ordConnected_Iio
  have := (hI.isPreconnected.image _ (hcont.mono hsub)).ordConnected
  exact (convex_iff_ordConnected).2 this

end

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hΛ : Λ < 0) {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
  (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
  {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1) (ha2 : a ≤ 2 * ρ₀)
include hd hΛ hDp hv hu hρ₀ hm ha2

/-- The radius along the generator never exceeds its initial radius: for `u₀ ≤ t ≤ v ≤ a`,
`t < a`: `r(t,v) ≤ r(u₀,v)`, since `∂_u r < 0` on `D_{ρ₀}` (MG-REG). -/
lemma radius_decreasing {t v : ℝ} (ht : t ∈ Ico u₀ a) (htv : t ≤ v) (hva : v ≤ a) :
    r (t, v) ≤ r (u₀, v) := by
  have hreg := (Mg155.mgReg_regularRegion hΛ hd hρ₀ hm).2.2
  have hmem : ∀ x ∈ Icc u₀ t, ((x, v) : ℝ × ℝ) ∈ D := fun x hx =>
    hDp (Mg155.mem_deltaP_iff.mpr ⟨hu.1.trans hx.1, hx.2.trans htv, hva, hx.2.trans_lt ht.2⟩)
  have hder : ∀ x ∈ Icc u₀ t, HasDerivWithinAt (fun s => -r (s, v))
      (-partialU D r (x, v)) (Icc u₀ t) x := fun x hx =>
    (line_deriv_u (r_differentiable hd hΛ hDp hv hu (hmem x hx)) hmem).neg
  have hmono := mono_convex (convex_Icc u₀ t) hder (fun x hx => by
    have := (hreg _ (hmem x hx) (by simpa using hva.trans ha2)).2.1
    linarith)
  have := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  simp only at this
  linarith


/-- Bounds for the volume form along a generator (MASS-GAP L334): `0 < 𝐯 ≤ 1` and
`1 - 𝐯(s) ≤ (|Λ| r_*/δ)(s - u_B(u₀))`. -/
lemma volumeForm_bounds {r₀ : ℝ} (hr : r₀ ∈ Icc 0 (r (u₀,a))) (ha : 0 < a) {s : ℝ}
    (hs : s ∈ generatorTimes hd hDp hv hu r₀ hr) :
    0 < volumeForm hd hDp hv hu s r₀ ∧ volumeForm hd hDp hv hu s r₀ ≤ 1 ∧
      1 - volumeForm hd hDp hv hu s r₀ ≤
        |Λ| * r (u₀,a) / (1 - Elem.dataMass Λ R φd ρ₀) * (s - Mg155.uB D r u₀) := by
  set δ := 1 - Elem.dataMass Λ R φd ρ₀ with hδdef
  have hδ : 0 < δ := (Mg155.mgReg_regularRegion hΛ hd hρ₀ hm).1
  have hV := generatorV_spec hd hDp hv hu hr
  set V₀ := generatorV hd hDp hv hu r₀ hr with hV₀
  set K := |Λ| * r (u₀,a) / δ with hK
  have hS := generatorTimes_convex hd hΛ hDp hv hu hr
  have hs0 : Mg155.uB D r u₀ ∈ generatorTimes hd hDp hv hu r₀ hr :=
    generatorTimes_start hd hDp hv hu hr
  have hΛa := abs_nonneg Λ
  have hrstar : 0 ≤ r (u₀,a) :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨hu.2.le, le_rfl⟩)).1
  have hK0 : 0 ≤ K := by positivity
  -- positivity and the value at the start
  have hpos : ∀ s' ∈ generatorTimes hd hDp hv hu r₀ hr, 0 < volumeForm hd hDp hv hu s' r₀ := by
    rintro s' ⟨t, ht, rfl⟩
    obtain ⟨htI, -, hxr⟩ := time_le_label hd hΛ hDp hv hu hr ht
    rw [volumeForm_eq hd hΛ hDp hv hu htI hxr,
      ← generatorV_eq_sliceInverse hd hDp hv hu hr]
    have hp : (t, V₀) ∈ Mg155.deltaP a :=
      Mg155.mem_deltaP_iff.mpr ⟨hu.1.trans ht.1.1, ht.1.2, hV.1.2, ht.2⟩
    have hp0 : (u₀, V₀) ∈ Mg155.deltaP a :=
      Mg155.mem_deltaP_iff.mpr ⟨hu.1, hV.1.1, hV.1.2, hu.2⟩
    exact div_pos (hv _ hp) (hv _ hp0)
  have hstart : volumeForm hd hDp hv hu (Mg155.uB D r u₀) r₀ = 1 := by
    have h0 : r (u₀,u₀) = 0 :=
      (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl, hu.2.le⟩)).2.mpr rfl
    have hx : r₀ ∈ Icc (r (u₀,u₀)) (r (u₀,a)) := by rw [h0]; exact hr
    rw [volumeForm_eq hd hΛ hDp hv hu ⟨le_rfl, hu.2⟩ hx,
      ← generatorV_eq_sliceInverse hd hDp hv hu hr]
    have hp0 : (u₀, V₀) ∈ Mg155.deltaP a :=
      Mg155.mem_deltaP_iff.mpr ⟨hu.1, hV.1.1, hV.1.2, hu.2⟩
    exact div_self (hv _ hp0).ne'
  -- pointwise data for the ODE
  have hdata : ∀ s' ∈ generatorTimes hd hDp hv hu r₀ hr, ∃ hs' : s' ∈ generatorTimes hd hDp hv hu r₀ hr,
      0 ≤ partialV (Cont180.bondiImage D r a) (Cont180.bondiGamBar D r a)
          (chi hd hDp hv hu r₀ hr s' hs') ∧
        partialV (Cont180.bondiImage D r a) (Cont180.bondiGamBar D r a)
          (chi hd hDp hv hu r₀ hr s' hs') ≤ 2 * K := by
    intro s' hs'
    refine ⟨hs', ?_⟩
    obtain ⟨t, ht, rfl⟩ := hs'
    obtain ⟨htI, -, hxr⟩ := time_le_label hd hΛ hDp hv hu hr ht
    have hp : (t, V₀) ∈ Mg155.deltaP a :=
      Mg155.mem_deltaP_iff.mpr ⟨hu.1.trans ht.1.1, ht.1.2, hV.1.2, ht.2⟩
    have hg := mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv (t, V₀) hp (hV.1.2.trans ha2)
    have hg4 := hg.2.2.2.1
    have hchi : chi hd hDp hv hu r₀ hr (Mg155.uB D r t) ⟨t, ht, rfl⟩ =
        Cont180.chartMap (Mg155.uB D r) r (t, V₀) :=
      chi_eq_chartMap hd hΛ hDp hv hu hr ht ⟨t, ht, rfl⟩
    rw [hchi]
    have hρle : r (t, V₀) ≤ r (u₀, a) := by
      refine (radius_decreasing hd hΛ hDp hv hu hρ₀ hm ha2 htI ht.1.2 hV.1.2).trans ?_
      exact (radius_slice_strictMono hd hDp hv hu).monotoneOn hV.1 ⟨hu.2.le, le_rfl⟩ hV.1.2
    refine ⟨hg4.1, ?_⟩
    have h2 : (Cont180.chartMap (Mg155.uB D r) r (t, V₀)).2 = r (t, V₀) := rfl
    rw [hg4.2.1]
    refine hg4.2.2.trans ?_
    rw [h2, hK]
    have e : 2 * |Λ| * r (t, V₀) / δ = 2 * (|Λ| * r (t, V₀) / δ) := by ring
    rw [e]
    gcongr
  have hmono_u : MonotoneOn (Mg155.uB D r) (Icc 0 a) :=
    (uB_strictMono hd hDp hΛ (hu.1.trans hu.2.le)).monotoneOn
  have hge : ∀ s' ∈ generatorTimes hd hDp hv hu r₀ hr, Mg155.uB D r u₀ ≤ s' := by
    rintro s' ⟨t, ht, rfl⟩
    exact hmono_u ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans ht.1.1, ht.2.le⟩ ht.1.1
  -- `𝐯 ≤ 1`
  have hanti : MonotoneOn (fun s' => -volumeForm hd hDp hv hu s' r₀)
      (generatorTimes hd hDp hv hu r₀ hr) := by
    refine mono_convex' hS (fun s' hs' => ?_)
    obtain ⟨hs'', hc0, hc2⟩ := hdata s' hs'
    refine ⟨-(-(1 / 2) * _ * volumeForm hd hDp hv hu s' r₀),
      (volumeForm_hasDeriv hd hΛ hDp hv hu hr hs'').neg, ?_⟩
    have := hpos s' hs'
    nlinarith
  have hle1 : ∀ s' ∈ generatorTimes hd hDp hv hu r₀ hr, volumeForm hd hDp hv hu s' r₀ ≤ 1 := by
    intro s' hs'
    have := hanti hs0 hs' (hge s' hs')
    simp only at this
    linarith [hstart]
  -- `1 - 𝐯 ≤ K (s - s₀)`
  have hlow : MonotoneOn (fun s' => volumeForm hd hDp hv hu s' r₀ + K * s')
      (generatorTimes hd hDp hv hu r₀ hr) := by
    refine mono_convex' hS (fun s' hs' => ?_)
    obtain ⟨hs'', hc0, hc2⟩ := hdata s' hs'
    refine ⟨-(1 / 2) * _ * volumeForm hd hDp hv hu s' r₀ + K * 1,
      (volumeForm_hasDeriv hd hΛ hDp hv hu hr hs'').add
        ((hasDerivWithinAt_id s' _).const_mul K), ?_⟩
    have h1 := hpos s' hs'
    have h2 := hle1 s' hs'
    have h3 : _ * volumeForm hd hDp hv hu s' r₀ ≤ _ * 1 :=
      mul_le_mul_of_nonneg_left h2 hc0
    nlinarith
  have hfin := hlow hs0 hs (hge s hs)
  simp only at hfin
  refine ⟨hpos s hs, hle1 s hs, ?_⟩
  rw [hstart] at hfin
  nlinarith

end
end CriticalCollapse.Mgv242
