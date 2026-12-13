module

public import CriticalCollapse.Proofs.Loc4b.AvgR
public import CriticalCollapse.Proofs.GtCt14.Gamma
public import CriticalCollapse.Proofs.S0R.Core

@[expose] public section

namespace CriticalCollapse.LocexW168

open Set Loc4 Loc4b CriticalCollapse.GtCt14
open CriticalCollapse.S0R
open CriticalCollapse.Abel
open scoped ContDiff

/-- Graph node LOCEX-W (W-b, finite regularity): on the closed sideways trapezoid, the LOC4 radial average
`R = ∫₀¹ r_ρ(sρ,t) ds` is `C^(k+1)`, equals one on the centre, and factors
`r = ρR`. The finite centre traces are included with exactly the regularity
range `i ≤ k+2` for `r` and `j ≤ k+1` for `R`.-/
theorem locexW_radiusFactorRegularity {t₀ δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (k + 2 : ℕ) r (deltaJ t₀ δ))
    (hr0 : ∀ t ∈ Icc t₀ (t₀ + δ), r (0, t) = 0)
    (hr1 : ∀ t ∈ Icc t₀ (t₀ + δ),
      partialU (deltaJ t₀ δ) r (0, t) = 1) :
    ContDiffOn ℝ (k + 1 : ℕ) (loc4R t₀ δ r) (deltaJ t₀ δ) ∧
      (∀ t ∈ Icc t₀ (t₀ + δ), loc4R t₀ δ r (0, t) = 1) ∧
      (∀ p ∈ deltaJ t₀ δ, r p = p.1 * loc4R t₀ δ r p) := by
  have hR : ContDiffOn ℝ (k + 1 : ℕ) (loc4R t₀ δ r) (deltaJ t₀ δ) :=
    (loc4Prod_R t₀ hδ (k + 1) hr).1
  have hcentre : ∀ t ∈ Icc t₀ (t₀ + δ), loc4R t₀ δ r (0, t) = 1 := by
    intro t ht
    rw [loc4R_centre]
    exact hr1 t ht
  have hfactor : ∀ p ∈ deltaJ t₀ δ, r p = p.1 * loc4R t₀ δ r p := by
    intro p hp
    have hDom : sideTriangle t₀ δ = deltaJ t₀ δ := by rfl
    have hr' : ContDiffOn ℝ 1 r (sideTriangle t₀ δ) := by
      rw [hDom]
      exact hr.of_le (by exact_mod_cast (by omega : 1 ≤ k + 2))
    have hz : ∀ t, (0, t) ∈ sideTriangle t₀ δ → r (0, t) = 0 := by
      intro t ht
      apply hr0 t
      exact ⟨by simpa [sideTriangle] using ht.2.2.1,
        by simpa [sideTriangle] using ht.2.2.2⟩
    have hp' : p ∈ sideTriangle t₀ δ := by
      rw [hDom]
      exact hp
    have hprim := radial_primitive hδ hr' hz hp'
    rw [loc4R_eq_avgI]
    rw [hDom] at hprim
    exact hprim
  exact ⟨hR, hcentre, hfactor⟩

/-- Graph node LOCEX-W (W-b): the regularized radius
is positive on the closed triangle when the radius is
positive off the centre: on Γ it equals one, and away from Γ this follows from
`r = ρR`. This is the positivity consequence used with LOCEX-POS. -/
theorem locexW_regularizedRadiusPositive {t₀ δ : ℝ}
    {r R : ℝ × ℝ → ℝ}
    (hcentre : ∀ t ∈ Icc t₀ (t₀ + δ), R (0, t) = 1)
    (hfactor : ∀ p ∈ deltaJ t₀ δ, r p = p.1 * R p)
    (hrpos : ∀ p ∈ deltaJ t₀ δ, 0 < p.1 → 0 < r p) :
    ∀ p ∈ deltaJ t₀ δ, 0 < R p := by
  intro p hp
  rcases eq_or_lt_of_le hp.1 with hzero | hpositive
  · have hpt : p = (0, p.2) := Prod.ext hzero.symm rfl
    have ht : p.2 ∈ Icc t₀ (t₀ + δ) := by
      constructor
      · linarith [hp.2.2.1, hzero]
      · linarith [hp.2.2.2, hzero]
    rw [hpt, hcentre p.2 ht]
    norm_num
  · by_contra hRnot
    have hle : R p ≤ 0 := le_of_not_gt hRnot
    have hproduct : p.1 * R p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.1 hle
    rw [← hfactor p hp] at hproduct
    exact (not_le_of_gt (hrpos p hp hpositive)) hproduct

end CriticalCollapse.LocexW168
