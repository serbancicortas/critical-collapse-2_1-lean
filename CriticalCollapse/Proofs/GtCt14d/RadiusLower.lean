module

public import CriticalCollapse.Proofs.GtCt14d.Calculus

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Loc4 Loc4b S0R

/-- Graph node GT-CT-14 (proof L.338–343): all second radius partials vanish on Γ. -/
theorem ball_radius_pd2_gamma {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (d₁ d₂ : Bool) {t : ℝ}
    (ht : ((0 : ℝ), t) ∈ deltaJ t₀ δ) :
    pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.1) (0, t) = 0 := by
  set D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hr := hX.1.1
  have hU : ContDiffOn ℝ 2 (partialU D X.1) D := Calc.contDiffOn_partialU hu hr
  have hV : ContDiffOn ℝ 2 (partialV D X.1) D := Calc.contDiffOn_partialV hu hr
  have hV0 : ∀ s, ((0 : ℝ), s) ∈ D → partialV D X.1 (0, s) = 0 :=
    fun s hs => centre_tangent_zero hδ (hr.differentiableOn (by norm_num))
      (fun s' hs' => (hX.2.1 s' hs').1) hs
  have hVU : partialV D (partialU D X.1) (0, t) = 0 :=
    SmallSet2.Unique.gtCt14Uniqueness_centreConstant hδ (hU.of_le (by norm_num))
      (fun s hs => (hX.2.1 s hs).2.1) ht
  cases d₁ <;> cases d₂
  · exact centre_tangent_zero hδ (hV.differentiableOn two_ne_zero) hV0 ht
  · exact hVU
  · simpa [pd, D] using (Calc.partialV_partialU_comm hu
      (subset_closure_interior_deltaJ t₀ hδ) (hr.of_le (by norm_num)) ht).symm.trans hVU
  · exact (hX.2.1 t ht).2.2.1

/-- Graph node GT-CT-14 (proof L.341–343): `|∂²r| ≤ Mρ` on the ball. -/
theorem ball_radius_pd2 {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (d₁ d₂ : Bool) {p : ℝ × ℝ}
    (hp : p ∈ deltaJ t₀ δ) :
    |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.1) p| ≤ M * p.1 := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  exact radial_bound hδ (pd_contDiffOn hu (pd_contDiffOn hu hX.1.1 d₂) d₁)
    (fun t ht => ball_radius_pd2_gamma hδ hX d₁ d₂ ht)
    (fun q hq => hX.2.2.1 q hq true d₁ d₂) hp

/-- Graph node GT-CT-14 (proof L.341–343): the first radius partial differs from its
flat value by at most `M(δ/2)ρ`. -/
theorem ball_radius_pd_sub {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (d : Bool) {p : ℝ × ℝ}
    (hp : p ∈ deltaJ t₀ δ) :
    |pd (deltaJ t₀ δ) d X.1 p - (if d then 1 else 0)| ≤ M * (δ / 2) * p.1 := by
  set D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hc : ContDiffOn ℝ 2 (pd D d X.1) D := pd_contDiffOn hu hX.1.1 d
  have hM := ball_M_nonneg hδ hX
  apply radial_bound hδ ((hc.sub contDiffOn_const).of_le (by norm_num))
  · intro t ht
    cases d
    · have h := centre_tangent_zero hδ (hX.1.1.differentiableOn (by norm_num))
        (fun s hs => (hX.2.1 s hs).1) ht
      change partialV D X.1 (0, t) - 0 = 0
      exact sub_eq_zero.mpr h
    · simpa [pd, D] using sub_eq_zero.mpr (hX.2.1 t ht).2.1
  · intro q hq
    rw [partialU_sub hu (hc.differentiableOn two_ne_zero) (differentiableOn_const _) hq]
    have hz : partialU (deltaJ t₀ δ) (fun _ => if d then (1 : ℝ) else 0) q = 0 := by
      cases d <;> simp [partialU]
    dsimp only
    rw [hz, sub_zero]
    exact (ball_radius_pd2 hδ hX true d hq).trans
      (mul_le_mul_of_nonneg_left hq.2.1 hM)
  · exact hp

/-- Graph node GT-CT-14 (proof L.343,355): `|∂r| ≤ 1 + Mδ²/4`. -/
theorem ball_radius_pd {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (d : Bool) {p : ℝ × ℝ}
    (hp : p ∈ deltaJ t₀ δ) :
    |pd (deltaJ t₀ δ) d X.1 p| ≤ 1 + M * δ ^ 2 / 4 := by
  have h := ball_radius_pd_sub hδ hX d hp
  have hM := ball_M_nonneg hδ hX
  have hb : M * (δ / 2) * p.1 ≤ M * δ ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_left hp.2.1 (mul_nonneg hM (by linarith : 0 ≤ δ / 2))
    nlinarith
  have ha := abs_sub_abs_le_abs_sub (pd (deltaJ t₀ δ) d X.1 p) (if d then 1 else 0)
  cases d <;> norm_num at h ha <;> linarith

/-- Graph node GT-CT-14 (proof L.343,355): `|r| ≤ (1 + Mδ²/4)ρ`. -/
theorem ball_radius_abs {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) {p : ℝ × ℝ}
    (hp : p ∈ deltaJ t₀ δ) : |X.1 p| ≤ (1 + M * δ ^ 2 / 4) * p.1 := by
  exact radial_bound hδ (hX.1.1.of_le (by norm_num)) (fun t ht => (hX.2.1 t ht).1)
    (fun q hq => ball_radius_pd hδ hX true hq) hp

end CriticalCollapse.GtCt14
