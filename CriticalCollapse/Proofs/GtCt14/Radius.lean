module

public import CriticalCollapse.Proofs.SmallSet2.Uniqueness
public import CriticalCollapse.Proofs.LocPos.Positivity

/-!
# GT-CT-14: `r ≥ ρ/2` ( and L.325)

Step 1 (L.343): on the ball, `|R − 1| ≤ 𝐌δ² ≤ ½` and `r ≥ ρ/2`; the only ball information used is
the bound `𝐌` on the third radial derivative of `r` together with the centre jet
`r = 0, r_ρ = 1, r_ρρ = 0` on `Γ`.
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Abel Loc4 Loc4b SmallSet2.Unique

/-- One-dimensional third-order Taylor bound on `[0,ρ]`. -/
theorem taylor3_lower {g g1 g2 g3 : ℝ → ℝ} {ρ M : ℝ} (hρ : 0 ≤ ρ)
    (hg : ∀ x ∈ Icc 0 ρ, HasDerivWithinAt g (g1 x) (Icc 0 ρ) x)
    (hg1 : ∀ x ∈ Icc 0 ρ, HasDerivWithinAt g1 (g2 x) (Icc 0 ρ) x)
    (hg2 : ∀ x ∈ Icc 0 ρ, HasDerivWithinAt g2 (g3 x) (Icc 0 ρ) x)
    (h0 : g 0 = 0) (h1 : g1 0 = 1) (h2 : g2 0 = 0) (hM : ∀ x ∈ Icc 0 ρ, |g3 x| ≤ M) :
    ρ - M * ρ ^ 3 ≤ g ρ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, hρ⟩)
  have b2 : ∀ x ∈ Icc 0 ρ, |g2 x| ≤ M * ρ := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hg2
      (fun x hx => by simpa [Real.norm_eq_abs] using hM x (Ico_subset_Icc_self hx))
    intro x hx
    have hx' := h x hx
    simp only [Real.norm_eq_abs, h2, sub_zero] at hx'
    nlinarith [hx.1, hx.2]
  have b1 : ∀ x ∈ Icc 0 ρ, |g1 x - 1| ≤ M * ρ * ρ := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hg1
      (fun x hx => by simpa [Real.norm_eq_abs] using b2 x (Ico_subset_Icc_self hx))
    intro x hx
    have hx' := h x hx
    simp only [Real.norm_eq_abs, h1, sub_zero] at hx'
    have : M * ρ * x ≤ M * ρ * ρ := mul_le_mul_of_nonneg_left hx.2 (by positivity)
    linarith
  have hd : ∀ x ∈ Icc 0 ρ, HasDerivWithinAt (fun y => g y - y) (g1 x - 1) (Icc 0 ρ) x :=
    fun x hx => (hg x hx).sub (hasDerivWithinAt_id x _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun x hx => by simpa [Real.norm_eq_abs] using b1 x (Ico_subset_Icc_self hx)) ρ ⟨hρ, le_rfl⟩
  simp only [Real.norm_eq_abs, h0, sub_zero] at h
  have := (abs_le.mp h).1
  nlinarith

/--: a `C³(Δ_J)` radius with centre jet `r = 0`, `r_ρ = 1`,
`r_ρρ = 0` on `Γ` and `|∂_ρ³ r| ≤ M` on `Δ_J` satisfies `r ≥ ρ − Mρ³`; hence `r ≥ ρ/2` when
`Mδ² ≤ 2`. -/
theorem radius_ge_half {t₀ δ M : ℝ} (hδ : 0 < δ) {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (deltaJ t₀ δ))
    (h0 : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → r (0, t) = 0 ∧
      partialU (deltaJ t₀ δ) r (0, t) = 1 ∧
      partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) r) (0, t) = 0)
    (hM : ∀ p ∈ deltaJ t₀ δ,
      |partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) r)) p| ≤ M)
    (hMδ : M * δ ^ 2 ≤ 2) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) : p.1 / 2 ≤ r p := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hline : ∀ s ∈ Icc 0 p.1, ((s, p.2) : ℝ × ℝ) ∈ D := by
    intro s hs
    exact ⟨hs.1, hs.2.trans hp.2.1, by linarith [hs.2, hp.2.2.1], by linarith [hs.2, hp.2.2.2]⟩
  have hr1 : ContDiffOn ℝ 2 (partialU D r) D := contDiffOn_dirD hu hr
  have hr2 : ContDiffOn ℝ 1 (partialU D (partialU D r)) D := contDiffOn_dirD hu hr1
  have hq0 : ((0 : ℝ), p.2) ∈ D := hline 0 ⟨le_rfl, hp.1⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM p hp)
  have hT := taylor3_lower (g := fun s => r (s, p.2)) (g1 := fun s => partialU D r (s, p.2))
    (g2 := fun s => partialU D (partialU D r) (s, p.2))
    (g3 := fun s => partialU D (partialU D (partialU D r)) (s, p.2)) (M := M) hp.1
    (fun x hx => LocPos.hasDerivWithinAt_sliceU
      ((hr.differentiableOn (by norm_num)) _ (hline x hx)) hline)
    (fun x hx => LocPos.hasDerivWithinAt_sliceU
      ((hr1.differentiableOn (by norm_num)) _ (hline x hx)) hline)
    (fun x hx => LocPos.hasDerivWithinAt_sliceU
      ((hr2.differentiableOn (by norm_num)) _ (hline x hx)) hline)
    (h0 p.2 hq0).1 (h0 p.2 hq0).2.1 (h0 p.2 hq0).2.2 (fun x hx => hM _ (hline x hx))
  have hρδ : p.1 ≤ δ / 2 := hp.2.1
  have hsq : M * p.1 ^ 2 ≤ 1 / 2 := by
    have : p.1 ^ 2 ≤ δ ^ 2 / 4 := by nlinarith [hp.1]
    nlinarith
  have : M * p.1 ^ 3 ≤ p.1 / 2 := by nlinarith [hp.1]
  linarith

/-- Graph node GT-CT-14 (clause `r ≥ ρ/2`; proof L.343): a solution
in `classUJ` whose third radial derivative of the radius is bounded by `M` (the ball bound of
step 1) satisfies `r ≥ ρ/2` on `Δ_J` as soon as `Mδ² ≤ 2`. -/
theorem gtCt14_radius_ge_half {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ)
    (hM : ∀ p ∈ deltaJ t₀ δ,
      |partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.1)) p| ≤ M)
    (hMδ : M * δ ^ 2 ≤ 2) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) : p.1 / 2 ≤ X.1 p := by
  rcases hX with ⟨hr, _hω, _hφ, _hpos, _hφeq, hreq, _hωeq, hc⟩
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  refine radius_ge_half hδ hr ?_ hM hMδ hp
  intro t ht
  obtain ⟨c1, c2, -, -, -, -⟩ := hc (0, t) ⟨ht, rfl⟩
  refine ⟨c1, c2, ?_⟩
  -- on Γ, `r_tt = 0` (the centre trace of `r` and of `r_t` vanish) and `r = 0`, so (ρt 2) gives
  -- `r_ρρ = 0`
  have hrV1 : ContDiffOn ℝ 2 (partialV D X.1) D := contDiffOn_dirD hu hr
  have hVt : ∀ t', ((0 : ℝ), t') ∈ D → partialV D X.1 (0, t') = 0 := fun t' ht' =>
    gtCt14Uniqueness_centreConstant hδ (hr.of_le (by norm_num))
      (fun s hs => (hc (0, s) ⟨hs, rfl⟩).1) ht'
  have hVV : partialV D (partialV D X.1) (0, t) = 0 :=
    gtCt14Uniqueness_centreConstant hδ (hrV1.of_le (by norm_num)) hVt ht
  have he := hreq (0, t) ht
  rw [hVV, c1] at he
  linarith [he]

end CriticalCollapse.GtCt14
