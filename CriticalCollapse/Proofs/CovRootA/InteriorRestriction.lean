module

public import CriticalCollapse.Proofs.CovRootA.Restriction
public import CriticalCollapse.Proofs.CovRootA.In41Full
public import CriticalCollapse.Section3.GarfinkleGamma

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0 Elem

/-- Graph node COV-RESTRICT-BG(e) (arXiv v1 L.1118-1127,
L.1608-1609, L.1685-1687, L.2351-2358): the explicitly cited interior
pointwise estimates persist with their original constants. The lapse ratios
use the restricted within-domain radial derivatives. -/
theorem covRestrictBg_interior_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ C δ2 δ3 uIn u1 : ℝ} {Ωp rp Ω2 r : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hu1 : u1 ∈ Ico uIn 0)
    (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1)
    (hIN31r : ContDiffOn ℝ 1 rp (B0.regionI n Λ uIn))
    (hIN41r : ContDiffOn ℝ 1 r (toUV n '' regionII n Λ uIn))
    (hRegionI :
      let γ := fun p => Ωp p / partialV (B0.regionI n Λ uIn) rp p
      ∀ p ∈ B0.regionI n Λ uIn,
        |γ p - garfinkleGamma (b0c n) p| ≤ C * |p.1| ^ δ2 * |garfinkleGamma (b0c n) p| ∧
        C⁻¹ * |garfinkleGamma (b0c n) p| ≤ |γ p| ∧
        |γ p| ≤ C * |garfinkleGamma (b0c n) p| ∧
        |rp p - (p.2 - p.1) / 2| ≤ C * |p.1| ^ δ3 * |p.2 - p.1| ∧
        C⁻¹ * (|p.1| - |p.2|) ≤ rp p ∧ rp p ≤ C * (|p.1| - |p.2|) ∧
        |partialV (B0.regionI n Λ uIn) rp p - 1 / 2| ≤
          C * (rp p) ^ 2 * |p.1 / p.2| ^ (b0c n ^ 2) ∧
        (rp p) ^ 2 * |p.1 / p.2| ^ (b0c n ^ 2) ≤ C * |p.1| ^ (2 - b0alpha n))
    (hRegionII :
      let R := toUV n '' regionII n Λ uIn
      let γ := fun p => Ω2 p / partialV R r p
      let γa := fun p : ℝ × ℝ =>
        ((4 : ℝ) ^ (2 * b0c n ^ 2 - 1 / 2) * |p.2| ^ (2 * n - 1) * |p.1| ^ (-b0c n ^ 2) +
          |Λ| / (4 * (b0c n ^ 2 + 2)) * |p.1| ^ (2 : ℕ))⁻¹
      ∀ p ∈ R,
        |γ p - γa p| ≤ C * |γa p| * |p.1| ^ (2 - b0alpha n) ∧
        C⁻¹ * |p.1| ≤ r p ∧ r p ≤ C * |p.1| ∧
        C⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * n - 1) * |p.1| ^ (-b0c n ^ 2))⁻¹ ≤ γ p ∧
        γ p ≤ C * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * n - 1) * |p.1| ^ (-b0c n ^ 2))⁻¹ ∧
        C⁻¹ * (|p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * n - 1)) ≤ partialV R r p ∧
        partialV R r p ≤ C * (|p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * n - 1)) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1| ^ (b0c n ^ 2)) :
    (      let γ := fun p => Ωp p / partialV (B0.regionI n Λ u1) rp p
      ∀ p ∈ B0.regionI n Λ u1,
        |γ p - garfinkleGamma (b0c n) p| ≤ C * |p.1| ^ δ2 * |garfinkleGamma (b0c n) p| ∧
        C⁻¹ * |garfinkleGamma (b0c n) p| ≤ |γ p| ∧
        |γ p| ≤ C * |garfinkleGamma (b0c n) p| ∧
        |rp p - (p.2 - p.1) / 2| ≤ C * |p.1| ^ δ3 * |p.2 - p.1| ∧
        C⁻¹ * (|p.1| - |p.2|) ≤ rp p ∧ rp p ≤ C * (|p.1| - |p.2|) ∧
        |partialV (B0.regionI n Λ u1) rp p - 1 / 2| ≤
          C * (rp p) ^ 2 * |p.1 / p.2| ^ (b0c n ^ 2) ∧
        (rp p) ^ 2 * |p.1 / p.2| ^ (b0c n ^ 2) ≤ C * |p.1| ^ (2 - b0alpha n)) ∧
    (      let R := toUV n '' regionII n Λ u1
      let γ := fun p => Ω2 p / partialV R r p
      let γa := fun p : ℝ × ℝ =>
        ((4 : ℝ) ^ (2 * b0c n ^ 2 - 1 / 2) * |p.2| ^ (2 * n - 1) * |p.1| ^ (-b0c n ^ 2) +
          |Λ| / (4 * (b0c n ^ 2 + 2)) * |p.1| ^ (2 : ℕ))⁻¹
      ∀ p ∈ R,
        |γ p - γa p| ≤ C * |γa p| * |p.1| ^ (2 - b0alpha n) ∧
        C⁻¹ * |p.1| ≤ r p ∧ r p ≤ C * |p.1| ∧
        C⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * n - 1) * |p.1| ^ (-b0c n ^ 2))⁻¹ ≤ γ p ∧
        γ p ≤ C * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * n - 1) * |p.1| ^ (-b0c n ^ 2))⁻¹ ∧
        C⁻¹ * (|p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * n - 1)) ≤ partialV R r p ∧
        partialV R r p ≤ C * (|p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * n - 1)) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1| ^ (b0c n ^ 2)) := by
  have hI : B0.regionI n Λ u1 ⊆ B0.regionI n Λ uIn := fun p hp => ⟨hu1.1.trans hp.1, hp.2⟩
  have hII : toUV n '' regionII n Λ u1 ⊆ toUV n '' regionII n Λ uIn := by
    apply image_mono
    rw [regionII_restrict hu1.1]
    exact inter_subset_left
  have habs : |u1| ≤ |uIn| := by
    rw [abs_of_neg hu1.2, abs_of_neg (hu1.1.trans_lt hu1.2)]
    linarith [hu1.1]
  have hP1' : b0K n Λ * |u1| ^ (b0c n ^ 2 + 1) < 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) habs (by positivity))
      (b0K_pos n hΛ).le).trans_lt hP1
  have hQI : UniqueDiffOn ℝ (B0.regionI n Λ u1) := by
    rw [B0in286.b0RegionI_eq_regionI hn,
      Ria279.regionI_eq_regionK (sq_pos_of_pos (b0Par_c_pos n hn))]
    exact Riabc272.riaBc_region_uniqueDiff (sq_nonneg _) (b0K_pos n hΛ) hu1.2 hP1'
  have hQII := (B0x287.s1Region_domain hn (uIn := u1) hΛ).unique
  constructor
  · dsimp only
    intro p hp
    rw [Model2.partialV_subset hI hQI hp
      (hIN31r.differentiableOn (by norm_num) p (hI hp))]
    exact hRegionI p (hI hp)
  · dsimp only
    intro p hp
    rw [Model2.partialV_subset hII hQII hp
      (hIN41r.differentiableOn (by norm_num) p (hII hp))]
    exact hRegionII p (hII hp)

/-- Graph node COV-RESTRICT-BG(e) (
section 2): nonnegative source integrals starting at the initial cone can only
decrease when the initial cone is moved forward. The original upper bound is
retained. This also applies to a source integrand that is itself an integral. -/
theorem covRestrictBg_integral {uIn u1 u B : ℝ} {F : ℝ → ℝ}
    (h1 : uIn ≤ u1) (hu : u1 ≤ u)
    (hF : IntervalIntegrable F MeasureTheory.volume uIn u)
    (hpos : ∀ t ∈ Ioc uIn u, 0 ≤ F t)
    (hbound : (∫ t in uIn..u, F t) ≤ B) :
    (∫ t in u1..u, F t) ≤ B := by
  exact (intervalIntegral.integral_mono_interval h1 hu le_rfl
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (MeasureTheory.ae_of_all _ hpos)) hF).trans hbound

end CriticalCollapse.CovRootA
