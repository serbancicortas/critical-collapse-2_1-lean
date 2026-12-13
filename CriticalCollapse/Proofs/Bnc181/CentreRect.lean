module

public import CriticalCollapse.Proofs.C3Gauge.Normalized
public import CriticalCollapse.Proofs.GtCt14.Uniqueness
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Goursat.GT17
public import CriticalCollapse.Proofs.Ode3.BNC0902CenterJets
public import CriticalCollapse.Proofs.LocBnc149.Bnc04Core

/-!
Steps 1, 2 and 4 of the BNC-04 proof map (L.76–97), for solutions in the frozen carrier
`IsDoubleNullSolution 2` (so `r ∈ C³`, which is BNC-03's output, is part of the carrier).

* Step 1 (derived centre data): `bnc04_hasRegularCentre` and the GT-CT-14 class membership via
  `C3Gauge.loc4Gauge_classUJ`.
* Step 2 (centre triangle): `bnc04_centreTriangle_eq`, by GT-CT-14 uniqueness.
* Step 4 (rectangles off Γ): `bnc04_rectangle_eq`, by GT-17.
-/

@[expose] public section

namespace CriticalCollapse.Bnc181

open Set CentreExt DoubleNull

/-- The GT-CT-14 class only depends on its centre datum through its values on `J`. -/
theorem classUJ_congr_datum {Λ t₀ δ : ℝ} {F G : ℝ → ℝ}
    (hFG : ∀ t ∈ Icc t₀ (t₀ + δ), F t = G t)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ Loc4.classUJ Λ F t₀ δ) :
    X ∈ Loc4.classUJ Λ G t₀ δ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hX
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun p hp => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h8 p hp
  have hp0 : p.1 = 0 := hp.2
  have hmem : p.2 ∈ Icc t₀ (t₀ + δ) := by
    obtain ⟨-, -, hlo, hhi⟩ := hp.1
    rw [hp0] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  exact ⟨a1, a2, a3, a4, a5.trans (hFG _ hmem), a6⟩

/-- The centre trace of a closed centre triangle is the closed interval. -/
theorem centreTriangle_diag (a b : ℝ) :
    {s : ℝ | ((s, s) : ℝ × ℝ) ∈ centreTriangle a b} = Icc a b := by
  ext s
  simp [centreTriangle]

/-- Graph node BNC-04, step 1: with `r = 0`, `∂_v r = 1/2` and
`Ω² = 1` on the centre and `r > 0` off it, a `C²` double-null solution on a closed centre
triangle has a regular centre: `∂_u r = -1/2` there by the tangential derivative of `r = 0`, so
the frozen Hawking-mass expression `4Ω⁻²∂_u r ∂_v r - Λ r² + 1` vanishes on `Γ`. -/
theorem bnc04_hasRegularCentre {Λ a b : ℝ} (hab : a < b) {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω r φ)
    (hpos : ∀ p ∈ centreTriangle a b, p.1 < p.2 → 0 < r p)
    (hr0 : ∀ t ∈ Icc a b, r (t, t) = 0)
    (hv : ∀ t ∈ Icc a b, partialV (centreTriangle a b) r (t, t) = 1 / 2)
    (hΩ : ∀ t ∈ Icc a b, Ω (t, t) = 1) :
    HasRegularCentreOn Λ (centreTriangle a b) centerLine Ω r := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, v⟩ ⟨hp, hc⟩
    change u = v at hc
    subst hc
    exact hr0 u ⟨hp.1, hp.2.2⟩
  · rintro ⟨u, v⟩ ⟨hp, hc⟩
    change ¬ u = v at hc
    exact hpos _ hp (lt_of_le_of_ne hp.2.1 hc)
  · rintro ⟨u, v⟩ ⟨hp, hc⟩
    change u = v at hc
    subst hc
    have ht : u ∈ Icc a b := ⟨hp.1, hp.2.2⟩
    have hr2 : ContDiffOn ℝ 2 r (centreTriangle a b) := hs.2.2.2.1.of_le (by norm_num)
    have hrd : DifferentiableWithinAt ℝ r (centreTriangle a b) (u, u) :=
      hr2.differentiableOn (by norm_num) _ hp
    have hdiag : UniqueDiffWithinAt ℝ {s : ℝ | ((s, s) : ℝ × ℝ) ∈ centreTriangle a b} u := by
      rw [centreTriangle_diag]
      exact uniqueDiffOn_Icc hab u ht
    have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal (c := 0) hrd
      (fun s hs' => hr0 s ⟨hs'.1, hs'.2.2⟩) hdiag (hs.2.1 _ hp) hp
    rw [hv u ht] at htan
    have hU : partialU (centreTriangle a b) r (u, u) = -(1 / 2) := by linarith
    simp only [hawkingMass, hU, hv u ht, hΩ u ht, hr0 u ht]
    norm_num

/-- Graph node BNC-04, steps 1–2: two `C²` double-null solutions on
a closed centre triangle `Δ(a,b)` with `r > 0` off `Γ`, centre conditions `r = 0`,
`∂_v r = 1/2`, `Ω² = 1` and the same scalar centre trace coincide on `Δ(a,b)`. The derived
centre data are GT-CT-14's (landed `C3Gauge.loc4Gauge_classUJ`), and GT-CT-14's step-8
uniqueness (landed `GtCt14.gtCt14_uniqueness`) applies for every triangle size. -/
theorem bnc04_centreTriangle_eq {Λ a b : ℝ} (hΛ : Λ < 0) (hab : a < b)
    {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω₂ r₂ φ₂)
    (hpos₁ : ∀ p ∈ centreTriangle a b, p.1 < p.2 → 0 < r₁ p)
    (hpos₂ : ∀ p ∈ centreTriangle a b, p.1 < p.2 → 0 < r₂ p)
    (hr₁ : ∀ t ∈ Icc a b, r₁ (t, t) = 0) (hr₂ : ∀ t ∈ Icc a b, r₂ (t, t) = 0)
    (hv₁ : ∀ t ∈ Icc a b, partialV (centreTriangle a b) r₁ (t, t) = 1 / 2)
    (hv₂ : ∀ t ∈ Icc a b, partialV (centreTriangle a b) r₂ (t, t) = 1 / 2)
    (hΩ₁ : ∀ t ∈ Icc a b, Ω₁ (t, t) = 1) (hΩ₂ : ∀ t ∈ Icc a b, Ω₂ (t, t) = 1)
    (hφ : ∀ t ∈ Icc a b, φ₁ (t, t) = φ₂ (t, t)) :
    EqOn Ω₁ Ω₂ (centreTriangle a b) ∧ EqOn r₁ r₂ (centreTriangle a b) ∧
      EqOn φ₁ φ₂ (centreTriangle a b) := by
  have hc₁ := bnc04_hasRegularCentre hab h₁ hpos₁ hr₁ hv₁ hΩ₁
  have hc₂ := bnc04_hasRegularCentre hab h₂ hpos₂ hr₂ hv₂ hΩ₂
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ, 0 < δ ∧ b = a + δ := ⟨b - a, by linarith, by ring⟩
  obtain ⟨-, hX₁⟩ := C3Gauge.loc4Gauge_classUJ hΛ hδ h₁ hc₁ hv₁ hΩ₁
  obtain ⟨-, hX₂⟩ := C3Gauge.loc4Gauge_classUJ hΛ hδ h₂ hc₂ hv₂ hΩ₂
  have hX₁' := classUJ_congr_datum (G := fun t => φ₂ (t, t)) hφ hX₁
  obtain ⟨e1, e2, e3⟩ := GtCt14.gtCt14_uniqueness hδ hX₁' hX₂
  have hmem : ∀ p ∈ centreTriangle a (a + δ), rhoTMap p ∈ Loc4.deltaJ a δ := by
    intro p hp
    rw [← C3Gauge.loc4Gauge_deltaJ]
    change rhoTInv (rhoTMap p) ∈ centreTriangle a (a + δ)
    rw [rhoTInv_rhoTMap]
    exact hp
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have h := e2 (hmem p hp)
    simp only [pullbackRhoT_apply, rhoTInv_rhoTMap] at h
    have hp₁ := h₁.2.2.2.2.2.1 p hp
    have hp₂ := h₂.2.2.2.2.2.1 p hp
    rw [← Real.exp_log hp₁, ← Real.exp_log hp₂, h]
  · have h := e1 (hmem p hp)
    simpa only [pullbackRhoT_apply, rhoTInv_rhoTMap] using h
  · have h := e3 (hmem p hp)
    simpa only [pullbackRhoT_apply, rhoTInv_rhoTMap] using h

/-- Graph node BNC-04, step 4: on a nondegenerate closed rectangle
inside the domain on which both radii are positive, two `C^k` double-null solutions with the same
`(Ω², r, φ)` on two characteristic edges coincide (landed GT-17, with the uniform lower bound
`r ≥ r₀ > 0` obtained by compactness). -/
theorem bnc04_rectangle_eq {k : ℕ} {Λ u₀ u₁ v₀ v₁ : ℝ} {K : Set (ℝ × ℝ)}
    {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (h₁ : IsDoubleNullSolution k Λ K Ω₁ r₁ φ₁) (h₂ : IsDoubleNullSolution k Λ K Ω₂ r₂ φ₂)
    (hRK : uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ ⊆ K)
    (hpos₁ : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < r₁ p)
    (hpos₂ : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < r₂ p)
    (hL : ∀ v ∈ uIcc v₀ v₁,
      Ω₁ (u₀, v) = Ω₂ (u₀, v) ∧ r₁ (u₀, v) = r₂ (u₀, v) ∧ φ₁ (u₀, v) = φ₂ (u₀, v))
    (hB : ∀ u ∈ uIcc u₀ u₁,
      Ω₁ (u, v₀) = Ω₂ (u, v₀) ∧ r₁ (u, v₀) = r₂ (u, v₀) ∧ φ₁ (u, v₀) = φ₂ (u, v₀)) :
    ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, Ω₁ p = Ω₂ p ∧ r₁ p = r₂ p ∧ φ₁ p = φ₂ p := by
  set R := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ with hR
  have hRc : IsCompact R := isCompact_uIcc.prod isCompact_uIcc
  have hRne : R.Nonempty := ⟨(u₀, v₀), left_mem_uIcc, left_mem_uIcc⟩
  have hQ : UniqueDiffOn ℝ R :=
    (Goursat.uniqueDiffOn_uIcc_of_ne hu).prod (Goursat.uniqueDiffOn_uIcc_of_ne hv)
  obtain ⟨p₁, hp₁, hmin₁⟩ := hRc.exists_isMinOn hRne (h₁.2.2.2.1.continuousOn.mono hRK)
  obtain ⟨p₂, hp₂, hmin₂⟩ := hRc.exists_isMinOn hRne (h₂.2.2.2.1.continuousOn.mono hRK)
  have hr₀ : 0 < min (r₁ p₁) (r₂ p₂) := lt_min (hpos₁ p₁ hp₁) (hpos₂ p₂ hp₂)
  exact Goursat.gt17_uniqueness_doubleNull hr₀ (Model2.isDoubleNullSolution_mono h₁ hRK hQ)
    (Model2.isDoubleNullSolution_mono h₂ hRK hQ)
    (fun p hp => (min_le_left _ _).trans (hmin₁ hp))
    (fun p hp => (min_le_right _ _).trans (hmin₂ hp)) hL hB

/-- Graph node BNC-04 ( with L.81): `∂_ξ r > 0` together with `r = 0` at
the centre gives `r > 0` at every later point of a characteristic segment `{u} × [u, v]` inside
the domain. This is the only use of `∂_ξ r > 0` (F-4). -/
theorem bnc04_pos_of_partialV_pos {K : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r K) {u v : ℝ} (huv : u < v)
    (hseg : ∀ s ∈ Icc u v, ((u, s) : ℝ × ℝ) ∈ K) (h0 : r (u, u) = 0)
    (hder : ∀ s ∈ Icc u v, 0 < partialV K r (u, s)) : 0 < r (u, v) := by
  have hg : ∀ s, HasDerivAt (fun s : ℝ => ((u, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) s :=
    fun s => (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
  have hcont : ContinuousOn (fun s => r (u, s)) (Icc u v) :=
    hr.continuousOn.comp (Continuous.continuousOn (by fun_prop)) (fun s hs => hseg s hs)
  have hderiv : ∀ s ∈ Ioo u v, 0 < deriv (fun s => r (u, s)) s := by
    intro s hs
    have hsI : s ∈ Icc u v := Ioo_subset_Icc_self hs
    have hdw : DifferentiableWithinAt ℝ r K (u, s) :=
      hr.differentiableOn (by norm_num) _ (hseg s hsI)
    have h := hdw.hasFDerivWithinAt.comp_hasDerivWithinAt s (hg s).hasDerivWithinAt
      (fun t ht => hseg t ht)
    have h' : HasDerivAt (fun s => r (u, s)) (partialV K r (u, s)) s :=
      (h.hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    rw [h'.deriv]
    exact hder s hsI
  exact LocBnc149.bnc04_positiveAfterCentre hcont hderiv h0 ⟨huv.le, le_rfl⟩ huv

end CriticalCollapse.Bnc181
