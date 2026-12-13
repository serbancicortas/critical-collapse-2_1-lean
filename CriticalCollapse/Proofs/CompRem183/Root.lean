module

public import Mathlib
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Proofs.CompRem183.Slice3

@[expose] public section

namespace CriticalCollapse.CompRem183

open Set MeasureTheory RiiX2

/-- Geometry of `ℛ^II` (arXiv v1 L.1279–1281): for `v < 0` the point `(u, v)` is in `ℛ^II` iff
`u_in ≤ u ≤ u_C(v)`, where `u_C(v) = curveU |Λ| c² v = -(|v|/K)^(1/(c²+2))` is the inverse
of the curve `v = -K |u|^{c²+2}` (`K = 4^z |Λ|^{1/c²}`, `1 + α/c² = c² + 2`). -/
theorem mem_regionII_iff {c Λ uIn u v : ℝ} (hΛ : Λ < 0) (hc0 : 0 < c ^ 2) (hv : v < 0) :
    (u, v) ∈ regionII c Λ uIn ↔ uIn ≤ u ∧ u ≤ curveU |Λ| (c ^ 2) v := by
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK := curveK_pos (q := c ^ 2) hL
  have hp : 0 < c ^ 2 + 2 := by positivity
  have hexp : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
    have h : alphaC c / c ^ 2 = c ^ 2 + 1 := by
      unfold alphaC; exact mul_div_cancel_left₀ _ hc0.ne'
    rw [h]; ring
  have hKeq : (4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) = curveK |Λ| (c ^ 2) := by
    unfold zC curveK; rfl
  have hvabs : |v| = -v := abs_of_neg hv
  have hw : 0 ≤ (|v| / curveK |Λ| (c ^ 2)) := div_nonneg (abs_nonneg _) hK.le
  have key : u < 0 → (-(curveK |Λ| (c ^ 2) * |u| ^ (c ^ 2 + 2)) ≤ v ↔
      u ≤ curveU |Λ| (c ^ 2) v) := by
    intro hu
    have hua : |u| = -u := abs_of_neg hu
    have h1 : (-(curveK |Λ| (c ^ 2) * |u| ^ (c ^ 2 + 2)) ≤ v) ↔
        |v| / curveK |Λ| (c ^ 2) ≤ |u| ^ (c ^ 2 + 2) := by
      rw [neg_le, ← hvabs, div_le_iff₀ hK, mul_comm]
    have h2 : |v| / curveK |Λ| (c ^ 2) ≤ |u| ^ (c ^ 2 + 2) ↔
        (|v| / curveK |Λ| (c ^ 2)) ^ (1 / (c ^ 2 + 2)) ≤ |u| := by
      rw [one_div]
      exact (Real.rpow_inv_le_iff_of_pos hw (abs_nonneg u) hp).symm
    have h3 : u ≤ curveU |Λ| (c ^ 2) v ↔
        (|v| / curveK |Λ| (c ^ 2)) ^ (1 / (c ^ 2 + 2)) ≤ |u| := by
      unfold curveU
      rw [hua, le_neg]
    rw [h1, h2, h3]
  simp only [regionII, mem_ofPred_eq, hexp, hKeq]
  constructor
  · rintro ⟨h1, h2, h3, _⟩
    exact ⟨h1, (key h2).1 h3⟩
  · rintro ⟨h1, h2⟩
    have h2' : u < 0 := h2.trans_lt (curveU_neg hL hv)
    exact ⟨h1, h2', (key h2').2 h2, hv⟩

/-- Graph node `P:computation-remark` (arXiv v1 L.1449-1461, Remark 4.2). Let `q = c²`,
`α = alphaC c = c²(c²+1)`, `u_C(v) = curveU |Λ| c² v`, `γ_{C,a}(u) = (4/|Λ|)|u|^{-α}`
(`curveGamma`), and `J(u,v) = ∫_u^{u_C(v)} I(u',v) du'`. Let `f, I : ℝ×ℝ → ℝ` satisfy, on
`ℛ^II` (`regionII c Λ u_in`), `∂_u f = |u|⁻¹ f ((f-1)|u|^{2-α} - c² - α - |u| I)` (as a
derivative along the `u`-slice of `ℛ^II`), `f = 1` on the curve `C` (where it meets `ℛ^II`), and
let `I(·,v)` be integrable on each `u`-slice of `ℛ^II` (so that `J` exists). Then for every
`(u,v) ∈ ℛ^II`: (1) the displayed formula for `1/(f γ_{C,a})`, and (2)
`(Λ/4) f γ_{C,a} |u| = ∂_u log G(·,v)` (derivative along the slice) for the displayed `G`.
Positivity of `f` and `G` is derived, not assumed. -/
theorem computationRemark {Λ c uIn : ℝ} {I f : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc0 : 0 < c ^ 2) (hc1 : c ^ 2 < 1)
    (hode : ∀ p ∈ regionII c Λ uIn, HasDerivWithinAt (fun t => f (t, p.2))
      (|p.1|⁻¹ * f p * ((f p - 1) * |p.1| ^ (2 - alphaC c) - c ^ 2 - alphaC c -
        |p.1| * I p))
      {t | (t, p.2) ∈ regionII c Λ uIn} p.1)
    (hC : ∀ v, (curveU |Λ| (c ^ 2) v, v) ∈ regionII c Λ uIn →
      f (curveU |Λ| (c ^ 2) v, v) = 1)
    (hint : ∀ p ∈ regionII c Λ uIn,
      IntegrableOn (fun t => I (t, p.2)) {t | (t, p.2) ∈ regionII c Λ uIn}) :
    ∀ p ∈ regionII c Λ uIn,
      (f p * curveGamma |Λ| (alphaC c) p.1)⁻¹ =
        (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * (|p.2| ^ (c ^ 2) / |p.1| ^ (c ^ 2)) *
          Real.exp ((|curveU |Λ| (c ^ 2) p.2| ^ (2 - alphaC c) -
            |p.1| ^ (2 - alphaC c)) / (2 - alphaC c) -
            ∫ t in p.1..curveU |Λ| (c ^ 2) p.2, I (t, p.2)) -
        |Λ| / 4 * ∫ t in curveU |Λ| (c ^ 2) p.2..p.1,
          (|t| ^ (c ^ 2 + 1) / |p.1| ^ (c ^ 2)) *
            Real.exp ((|t| ^ (2 - alphaC c) - |p.1| ^ (2 - alphaC c)) / (2 - alphaC c) +
              (∫ s in t..curveU |Λ| (c ^ 2) p.2, I (s, p.2)) -
              (∫ s in p.1..curveU |Λ| (c ^ 2) p.2, I (s, p.2))) ∧
      HasDerivWithinAt (fun t => Real.log
          ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) *
            Real.exp (|curveU |Λ| (c ^ 2) p.2| ^ (2 - alphaC c) / (2 - alphaC c)) -
            |Λ| / 4 * ∫ x in curveU |Λ| (c ^ 2) p.2..t,
              |x| ^ (c ^ 2 + 1) * Real.exp (|x| ^ (2 - alphaC c) / (2 - alphaC c) +
                ∫ s in x..curveU |Λ| (c ^ 2) p.2, I (s, p.2))))
        (Λ / 4 * f p * curveGamma |Λ| (alphaC c) p.1 * |p.1|)
        {t | (t, p.2) ∈ regionII c Λ uIn} p.1 := by
  rintro ⟨u, v⟩ hp
  have hv : v < 0 := hp.2.2.2
  have hslice : {t | (t, v) ∈ regionII c Λ uIn} = Icc uIn (curveU |Λ| (c ^ 2) v) := by
    ext t
    exact mem_regionII_iff hΛ hc0 hv
  have hpI := (mem_regionII_iff hΛ hc0 hv).1 hp
  have hGF : ∀ t ∈ Icc uIn (curveU |Λ| (c ^ 2) v), HasDerivWithinAt (fun t => f (t, v))
      (gfCoefficient (c ^ 2) (regionAlpha (c ^ 2)) (fun t => I (t, v)) (fun t => f (t, v)) t *
        f (t, v)) (Icc uIn (curveU |Λ| (c ^ 2) v)) t := by
    intro t ht
    have h := hode (t, v) ((mem_regionII_iff hΛ hc0 hv).2 ht)
    dsimp only at h
    rw [hslice] at h
    convert h using 1
    simp only [gfCoefficient, regionAlpha, alphaC]
    ring
  have hint' : IntegrableOn (fun t => I (t, v)) (Icc uIn (curveU |Λ| (c ^ 2) v)) := by
    have h := hint (u, v) hp
    dsimp only at h
    rwa [hslice] at h
  have h₁ : f (curveU |Λ| (c ^ 2) v, v) = 1 :=
    hC v ((mem_regionII_iff hΛ hc0 hv).2 ⟨hpI.1.trans hpI.2, le_rfl⟩)
  have := sliceFormulas (Λ := Λ) (q := c ^ 2) (v := v) (a := uIn)
    (I := fun t => I (t, v)) (f := fun t => f (t, v)) hΛ hc0 hc1 hv hint' hGF h₁ hpI
  dsimp only
  rw [hslice]
  exact this

end CriticalCollapse.CompRem183
