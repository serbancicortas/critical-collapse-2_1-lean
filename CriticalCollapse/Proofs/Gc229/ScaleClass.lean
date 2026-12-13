module

public import CriticalCollapse.Proofs.Gc229.Scale

@[expose] public section

/-!
# CTX-GC(d), level two: width-free normalised `Z₂` finiteness

The forward direction of CTX-GC(d) (L.692) uses the class `𝒰_J`
(`Loc4.classUJ`). The theorem `Cext206.ctxNear_geometry_finite_of_scalar`
(finite scalar `⟨φ⟩₂` ⇒ finite `Z₂`, through the representation equations, C3X-DS/C3X-H2)
is stated for width `δ ≤ 1`. The class is dilation covariant
(`X ↦ (s⁻¹ r(s·), ω(s·), φ(s·))`, `Λ ↦ s²Λ`, `F ↦ F(s·)`), and the `Z` sizes change by finite
factors (`Gc229.zTop_scale`), so the finiteness holds for every width `δ > 0`.
-/

namespace CriticalCollapse.Gc229

open Set ZClass Loc4 Loc4b ReadyD179 Flat Znorm186
open scoped ENNReal

/-- Graph node CTX-GC(d), dilation covariance of the class `𝒰_J`
: if `X ∈ 𝒰_{[st₀, st₀+sδ]}` for `(Λ, F)` and `s > 0`, then
`(s⁻¹ r(s·), ω(s·), φ(s·)) ∈ 𝒰_{[t₀,t₀+δ]}` for `(s²Λ, F(s·))`. -/
theorem classUJ_scale {Λ s t₀ δ : ℝ} {F : ℝ → ℝ} {X : GtCt14.Triple} (hs : 0 < s) (hδ : 0 < δ)
    (hX : X ∈ classUJ Λ F (s * t₀) (s * δ)) :
    ((fun q => s⁻¹ * X.1 (s • q)), (fun q => 1 * X.2.1 (s • q)), (fun q => 1 * X.2.2 (s • q))) ∈
      classUJ (s ^ 2 * Λ) (fun t => F (s * t)) t₀ δ := by
  obtain ⟨hr, hω, hφ, hpos, hwave, hreq, hωeq, hΓ⟩ := hX
  set D := deltaJ (s * t₀) (s * δ) with hDdef
  set D' := deltaJ t₀ δ with hD'def
  have hpre : ∀ q, q ∈ D' ↔ s • q ∈ D := fun q => deltaJ_smul_iff hs t₀ δ q
  have hD' : UniqueDiffOn ℝ D' := uniqueDiffOn_deltaJ t₀ hδ
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ _ (mul_pos hs hδ)
  have hmaps : MapsTo (fun q : ℝ × ℝ => s • q) D' D := fun q hq => (hpre q).1 hq
  have hlin : ∀ n : ℕ, ContDiffOn ℝ n (fun q : ℝ × ℝ => s • q) D' := fun n =>
    (contDiff_id.const_smul s).contDiffOn
  -- first and second partials of dilated fields
  have P1 : ∀ (g : ℝ × ℝ → ℝ) (κ : ℝ) (b : Bool), ∀ p ∈ D',
      pd D' b (fun q => κ * g (s • q)) p = (κ * s) * pd D b g (s • p) :=
    fun g κ b p hp => pd_scale hs hpre hD' hD g b hp
  have P2 : ∀ (g : ℝ × ℝ → ℝ) (κ : ℝ) (a b : Bool), ∀ p ∈ D',
      pd D' a (pd D' b (fun q => κ * g (s • q))) p = (κ * s * s) * pd D a (pd D b g) (s • p) :=
    fun g κ a b p hp => pd2_scale hs hpre hD' hD g a b hp
  have U1 : ∀ (g : ℝ × ℝ → ℝ) (κ : ℝ), ∀ p ∈ D',
      partialU D' (fun q => κ * g (s • q)) p = (κ * s) * partialU D g (s • p) :=
    fun g κ p hp => P1 g κ true p hp
  have V1 : ∀ (g : ℝ × ℝ → ℝ) (κ : ℝ), ∀ p ∈ D',
      partialV D' (fun q => κ * g (s • q)) p = (κ * s) * partialV D g (s • p) :=
    fun g κ p hp => P1 g κ false p hp
  have U2 : ∀ (g : ℝ × ℝ → ℝ) (κ : ℝ), ∀ p ∈ D',
      partialU D' (partialU D' (fun q => κ * g (s • q))) p =
        (κ * s * s) * partialU D (partialU D g) (s • p) :=
    fun g κ p hp => P2 g κ true true p hp
  have V2 : ∀ (g : ℝ × ℝ → ℝ) (κ : ℝ), ∀ p ∈ D',
      partialV D' (partialV D' (fun q => κ * g (s • q))) p =
        (κ * s * s) * partialV D (partialV D g) (s • p) :=
    fun g κ p hp => P2 g κ false false p hp
  have hsne : s ≠ 0 := hs.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiffOn_const.mul (hr.comp (hlin 3) hmaps)
  · exact contDiffOn_const.mul (hω.comp (hlin 2) hmaps)
  · exact contDiffOn_const.mul (hφ.comp (hlin 2) hmaps)
  · rintro p ⟨hp, hpΓ⟩
    have hsp : s • p ∈ D \ centreGamma := by
      refine ⟨(hpre p).1 hp, fun h => hpΓ ?_⟩
      change (s • p).1 = 0 at h
      change p.1 = 0
      simp only [Prod.smul_fst, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hsne
    have := hpos _ hsp
    dsimp only
    positivity
  · rintro p ⟨hp, hpΓ⟩
    have hsp : s • p ∈ D \ centreGamma := by
      refine ⟨(hpre p).1 hp, fun h => hpΓ ?_⟩
      change (s • p).1 = 0 at h
      change p.1 = 0
      simp only [Prod.smul_fst, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hsne
    have hr0 : X.1 (s • p) ≠ 0 := (hpos _ hsp).ne'
    have orig := hwave _ hsp
    dsimp only
    rw [U2 _ _ p hp, V2 _ _ p hp, U1 _ _ p hp, V1 _ _ p hp, U1 _ _ p hp, V1 _ _ p hp]
    have e1 : s⁻¹ * s * partialU D X.1 (s • p) / (s⁻¹ * X.1 (s • p)) *
        (1 * s * partialU D X.2.2 (s • p)) =
        s ^ 2 * (partialU D X.1 (s • p) / X.1 (s • p) * partialU D X.2.2 (s • p)) := by
      field_simp
    have e2 : s⁻¹ * s * partialV D X.1 (s • p) / (s⁻¹ * X.1 (s • p)) *
        (1 * s * partialV D X.2.2 (s • p)) =
        s ^ 2 * (partialV D X.1 (s • p) / X.1 (s • p) * partialV D X.2.2 (s • p)) := by
      field_simp
    rw [e1, e2]
    linear_combination s ^ 2 * orig
  · intro p hp
    have orig := hreq _ ((hpre p).1 hp)
    dsimp only
    rw [U2 _ _ p hp, V2 _ _ p hp, abs_mul, abs_of_nonneg (sq_nonneg s)]
    simp only [one_mul]
    have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hsne
    linear_combination s * orig + (s * (partialU D (partialU D X.1) (s • p) -
      partialV D (partialV D X.1) (s • p)) - 2 * s * |Λ| * Real.exp (X.2.1 (s • p)) * X.1 (s • p)) * hss
  · intro p hp
    have orig := hωeq _ ((hpre p).1 hp)
    dsimp only
    rw [U2 _ _ p hp, V2 _ _ p hp, U1 _ _ p hp, V1 _ _ p hp, abs_mul, abs_of_nonneg (sq_nonneg s)]
    simp only [one_mul]
    linear_combination s ^ 2 * orig
  · rintro p ⟨hp, hpΓ⟩
    have hsp : s • p ∈ D ∩ centreGamma := by
      refine ⟨(hpre p).1 hp, ?_⟩
      change (s • p).1 = 0
      change p.1 = 0 at hpΓ
      simp only [Prod.smul_fst, smul_eq_mul, hpΓ, mul_zero]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hΓ _ hsp
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1, mul_zero]
    · rw [U1 _ _ p hp, h2]; field_simp
    · rw [h3, mul_zero]
    · rw [U1 _ _ p hp, h4, mul_zero]
    · rw [h5]; simp only [Prod.smul_snd, smul_eq_mul, one_mul]
    · rw [U1 _ _ p hp, h6, mul_zero]

/-- Graph node CTX-GC(d), forward direction, geometry part, for every width:
if `X ∈ 𝒰_J`, `J = [c,c+δ]`, `δ > 0` (no `δ ≤ 1`), `1/2 < α < 1`, and the scalar size
`⟨φ⟩₂` on `Δ_J` is finite, then `Z₂(X) < ∞` on `Δ_J`. Proof: dilate by `s = δ` to width `1`,
apply the `Cext206.ctxNear_geometry_finite_of_scalar`, and dilate back. -/
theorem zTwo_finite_of_scalar {Λ c δ α : ℝ} {F : ℝ → ℝ} {X : GtCt14.Triple}
    (hδ : 0 < δ) (hα : 1/2 < α) (hα1 : α < 1) (hX : X ∈ classUJ Λ F c δ)
    (hφ : zTop 2 α (deltaJ c δ) X.2.2 < ⊤) :
    zTwo α (deltaJ c δ) X < ⊤ := by
  have hc : δ * (c / δ) = c := by field_simp
  have hd : δ * 1 = δ := mul_one δ
  have hX1 : X ∈ classUJ Λ F (δ * (c / δ)) (δ * 1) := by rw [hc, hd]; exact hX
  have hX' := classUJ_scale hδ one_pos hX1
  set X' : GtCt14.Triple :=
    ((fun q => δ⁻¹ * X.1 (δ • q)), (fun q => 1 * X.2.1 (δ • q)), (fun q => 1 * X.2.2 (δ • q)))
    with hX'def
  have hpre : ∀ q, q ∈ deltaJ (c / δ) 1 ↔ δ • q ∈ deltaJ c δ := fun q => by
    rw [deltaJ_smul_iff hδ (c / δ) 1 q, hc, hd]
  have hD' : UniqueDiffOn ℝ (deltaJ (c / δ) 1) := uniqueDiffOn_deltaJ _ one_pos
  have hD : UniqueDiffOn ℝ (deltaJ c δ) := uniqueDiffOn_deltaJ _ hδ
  have hφ' : zTop 2 α (deltaJ (c / δ) 1) X'.2.2 < ⊤ :=
    (zTop_scale 2 hδ hpre hD' hD X.2.2 1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ)
  have hz' := (Cext206.ctxNear_geometry_finite_of_scalar one_pos le_rfl hα hα1 hX' hφ').2.2
  -- dilate back by `δ⁻¹`
  have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hpre' : ∀ q, q ∈ deltaJ c δ ↔ δ⁻¹ • q ∈ deltaJ (c / δ) 1 := fun q => by
    have h1 : δ⁻¹ * c = c / δ := by field_simp
    have h2 : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ.ne'
    rw [deltaJ_smul_iff hδi c δ q, h1, h2]
  have hback : ∀ q : ℝ × ℝ, δ • δ⁻¹ • q = q := fun q => by
    rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  have er : X.1 = fun q => δ * X'.1 (δ⁻¹ • q) := by
    funext q; simp only [hX'def, hback]; field_simp
  have eω : X.2.1 = fun q => 1 * X'.2.1 (δ⁻¹ • q) := by
    funext q; simp only [hX'def, hback, one_mul]
  have eφ : X.2.2 = fun q => 1 * X'.2.2 (δ⁻¹ • q) := by
    funext q; simp only [hX'def, hback, one_mul]
  unfold zTwo at hz' ⊢
  obtain ⟨hz12, hz3⟩ := ENNReal.add_lt_top.mp hz'
  obtain ⟨hz1, hz2⟩ := ENNReal.add_lt_top.mp hz12
  have k1 : zTop 3 α (deltaJ c δ) X.1 < ⊤ := by
    rw [er]
    exact (zTop_scale 3 hδi hpre' hD hD' X'.1 δ).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz1)
  have k2 : zTop 2 α (deltaJ c δ) X.2.1 < ⊤ := by
    rw [eω]
    exact (zTop_scale 2 hδi hpre' hD hD' X'.2.1 1).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz2)
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨k1, k2⟩, hφ⟩

end CriticalCollapse.Gc229
