module

public import CriticalCollapse.Proofs.Rii283.Preliminary

@[expose] public section

namespace CriticalCollapse.Rii283

open Set

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1553–1554): the curve-floor inequality in the bootstrap carrier is already
part of Region II membership, giving the minimal set formula used by consumers. -/
lemma regionIIUVRect_eq_sourceSet (c Λ uIn u v : ℝ) :
    regionIIUVRect c Λ uIn u v =
      {p | p ∈ regionII c Λ uIn ∧ u ≤ p.1 ∧ p.1 ≤ uCurve c Λ v ∧ p.2 ≤ v} := by
  ext p
  constructor
  · rintro ⟨hp, hu, huc, _, hv⟩
    exact ⟨hp, hu, huc, hv⟩
  · rintro ⟨hp, hu, huc, hv⟩
    exact ⟨hp, hu, huc, hp.2.2.1, hv⟩

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1604–1615): a common comparison constant for all eight inequalities consumed
by the next Region II bootstrap steps. The source data constant is fixed first, and all
constants precede the sign of `c`, the domain, the solution and the bootstrap corner. -/
theorem preliminaryBoundsII_bootstrapInput (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      ∀ u v : ℝ, (u, v) ∈ regionII c Λ uIn →
      regionIIUVRect c Λ uIn u v ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ regionIIUVRect c Λ uIn u v,
        |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) *
            (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ))⁻¹ ∧
        |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) *
            (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ p ∈ regionIIUVRect c Λ uIn u v,
        C⁻¹ * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ))⁻¹ ≤ Ω2 p / partialV D r p ∧
        Ω2 p / partialV D r p ≤ C * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ))⁻¹ ∧
        C⁻¹ * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ≤ partialV D r p ∧
        partialV D r p ≤ C * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ∧
        C⁻¹ * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ≤ Ω2 p ∧
        Ω2 p ≤ C * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ∧
        |r p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
        |partialU D r p + 1 / 2| ≤ C * |p.1| ^ (2 : ℕ) := by
  obtain ⟨U, hU, gl, hgl, gh, hgh, dl, hdl, dh, hdh, Cr, hCr, Cu, hCu, H⟩ :=
    preliminaryBoundsII_of_curveData n hn Λ hΛ A hA
  let C := 1 + gl⁻¹ + gh + dl⁻¹ + dh + (gl * dl)⁻¹ + gh * dh + Cr + Cu
  have hCi : 0 < C := by dsimp [C]; positivity
  have higi : 0 < gl⁻¹ := inv_pos.mpr hgl
  have hidi : 0 < dl⁻¹ := inv_pos.mpr hdl
  have hio : 0 < (gl * dl)⁻¹ := inv_pos.mpr (mul_pos hgl hdl)
  have hho : 0 < gh * dh := mul_pos hgh hdh
  have hgC : gh ≤ C := by dsimp [C]; linarith
  have hdC : dh ≤ C := by dsimp [C]; linarith
  have hoC : gh * dh ≤ C := by dsimp [C]; linarith
  have hrC : Cr ≤ C := by dsimp [C]; linarith
  have huC : Cu ≤ C := by dsimp [C]; linarith
  have hlg : C⁻¹ ≤ gl := by
    have hh : gl⁻¹ ≤ C := by dsimp [C]; linarith
    simpa only [inv_inv] using inv_anti₀ higi hh
  have hld : C⁻¹ ≤ dl := by
    have hh : dl⁻¹ ≤ C := by dsimp [C]; linarith
    simpa only [inv_inv] using inv_anti₀ hidi hh
  have hlo : C⁻¹ ≤ gl * dl := by
    have hh : (gl * dl)⁻¹ ≤ C := by dsimp [C]; linarith
    simpa only [inv_inv] using inv_anti₀ hio hh
  refine ⟨U, hU, C, hCi, ?_⟩
  intro c hc uIn huIn D Ω2 r φ u v hcorner hsub hsol hdata hboot p hp
  obtain ⟨hg, hd, hΩ, hr, hdu, hint⟩ := H c hc uIn huIn u v hcorner D Ω2 r φ hsub hsol hdata
    (fun p hp => by simpa only [Real.rpow_two] using (hboot p hp).1)
    (fun p hp => (hboot p hp).2) p hp
  simp only [Real.rpow_two] at hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hlg (by positivity)).trans hg.1
  · exact hg.2.trans (mul_le_mul_of_nonneg_right hgC (by positivity))
  · exact (mul_le_mul_of_nonneg_right hld (by positivity)).trans hd.1
  · exact hd.2.trans (mul_le_mul_of_nonneg_right hdC (by positivity))
  · exact (mul_le_mul_of_nonneg_right hlo (by positivity)).trans hΩ.2.1
  · exact hΩ.2.2.trans (mul_le_mul_of_nonneg_right hoC (by positivity))
  · have hh := hr.trans (mul_le_mul_of_nonneg_right hrC (Real.rpow_nonneg (abs_nonneg p.1) _))
    simpa only [neg_div, sub_neg_eq_add] using hh
  · exact (hdu.trans hint).trans (mul_le_mul_of_nonneg_right huC (by positivity))

end CriticalCollapse.Rii283
