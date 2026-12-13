module

public import CriticalCollapse.Proofs.GtCt14d.RadiusLower

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Loc4 Loc4b S0R

/-- Graph node GT-CT-14 (proof L.343): partial of a radial averaging operator. -/
theorem pd_avgI {t₀ δ : ℝ} (hδ : 0 < δ) (a : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ)) (d : Bool) :
    EqOn (pd (deltaJ t₀ δ) d (avgI a f))
      (avgI (if d then a + 1 else a) (pd (deltaJ t₀ δ) d f)) (deltaJ t₀ δ) := by
  cases d
  · exact partialV_avgI (isCompact_deltaJ t₀ δ) (convex_deltaJ t₀ δ)
      (rhoStar_deltaJ t₀ δ) (uniqueDiffOn_deltaJ t₀ hδ) a hf
  · exact partialU_avgI (isCompact_deltaJ t₀ δ) (convex_deltaJ t₀ δ)
      (rhoStar_deltaJ t₀ δ) (uniqueDiffOn_deltaJ t₀ hδ) a hf

/-- Graph node GT-CT-14 (proof L.343): both first partials of `R` vanish on Γ. -/
theorem ball_R_pd_gamma {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (d : Bool) {t : ℝ}
    (ht : ((0 : ℝ), t) ∈ deltaJ t₀ δ) :
    pd (deltaJ t₀ δ) d (loc4R t₀ δ X.1) (0, t) = 0 := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hc : ContDiffOn ℝ 1 (partialU (deltaJ t₀ δ) X.1) (deltaJ t₀ δ) :=
    (pd_contDiffOn hu hX.1.1 true).of_le (by norm_num)
  rw [loc4R_eq_avgI, pd_avgI hδ 0 hc d ht]
  unfold avgI
  have he : (fun s : ℝ => s ^ (if d then 0 + 1 else 0) *
      pd (deltaJ t₀ δ) d (partialU (deltaJ t₀ δ) X.1) (scaleRho s (0, t))) = fun _ => 0 := by
    funext s
    simp only [scaleRho, mul_zero]
    rw [show pd (deltaJ t₀ δ) d (partialU (deltaJ t₀ δ) X.1) (0, t) = 0 from
      ball_radius_pd2_gamma hδ hX d true ht, mul_zero]
  rw [he, intervalIntegral.integral_zero]

/-- Graph node GT-CT-14 (proof L.343): every ordered second partial of `R` is bounded by `M`. -/
theorem ball_R_pd2 {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (d₁ d₂ : Bool) {p : ℝ × ℝ}
    (hp : p ∈ deltaJ t₀ δ) :
    |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (loc4R t₀ δ X.1)) p| ≤ M := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hc : ContDiffOn ℝ 2 (partialU (deltaJ t₀ δ) X.1) (deltaJ t₀ δ) :=
    pd_contDiffOn hu hX.1.1 true
  rw [loc4R_eq_avgI, pd_congr d₁ (pd_avgI hδ 0 (hc.of_le (by norm_num)) d₂) hp,
    pd_avgI hδ _ (pd_contDiffOn hu hc d₂) d₁ hp]
  exact abs_avgI_le (rhoStar_deltaJ t₀ δ) _
    (fun q hq => hX.2.2.1 q hq d₁ d₂ true) hp

/-- Graph node GT-CT-14 (proof L.343–347): `|∂R| ≤ Mρ`. -/
theorem ball_R_pd {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (d : Bool) {p : ℝ × ℝ}
    (hp : p ∈ deltaJ t₀ δ) :
    |pd (deltaJ t₀ δ) d (loc4R t₀ δ X.1) p| ≤ M * p.1 := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hc := (loc4Prod_R t₀ hδ 2 hX.1.1).1
  exact radial_bound hδ (pd_contDiffOn hu hc d)
    (fun t ht => ball_R_pd_gamma hδ hX d ht) (fun q hq => ball_R_pd2 hδ hX true d hq) hp

/-- Graph node GT-CT-14 (proof L.343): the regularized radius is at least one half. -/
theorem ball_R_ge_half {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hMδ : M * δ ^ 2 ≤ 2) {X : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M)
    {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) : 1 / 2 ≤ loc4R t₀ δ X.1 p := by
  rcases eq_or_lt_of_le hp.1 with h0 | hpos
  · have ep : p = (0, p.2) := Prod.ext h0.symm rfl
    have hq : ((0 : ℝ), p.2) ∈ deltaJ t₀ δ := ep ▸ hp
    rw [ep, loc4R_centre, (hX.2.1 p.2 hq).2.1]
    norm_num
  · have hh := radius_ge_half hδ hX.1.1
      (fun t ht => ⟨(hX.2.1 t ht).1, (hX.2.1 t ht).2.1, (hX.2.1 t ht).2.2.1⟩)
      (fun q hq => hX.2.2.1 q hq true true true) hMδ hp
    have hf : X.1 p = p.1 * loc4R t₀ δ X.1 p := by
      rw [loc4R_eq_avgI]
      exact radial_primitive hδ (hX.1.1.of_le (by norm_num)) (fun t ht => (hX.2.1 t ht).1) hp
    rw [hf] at hh
    nlinarith

/-- Graph node GT-CT-14 (proof L.347): the inverse regularized radius is bounded by two. -/
theorem ball_R_inv_abs {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hMδ : M * δ ^ 2 ≤ 2) {X : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M)
    {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) : |(loc4R t₀ δ X.1 p)⁻¹| ≤ 2 := by
  have hh := ball_R_ge_half hδ hMδ hX hp
  have hpos : 0 < loc4R t₀ δ X.1 p := by linarith
  rw [abs_of_pos (inv_pos.mpr hpos)]
  calc _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hh
    _ = 2 := by norm_num

end CriticalCollapse.GtCt14
