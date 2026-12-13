module

public import CriticalCollapse.Proofs.LocRi191.Quotients

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set DoubleNull CentreExt GarfExact

/-- Graph node RIA-IE: division of a linearly
vanishing C¹ quantity by a regular positive radius is bounded on the
punctured compact triangle. The bound is derived by compactness. -/
theorem riaIe_first_quotient_bounded {D : Set (ℝ × ℝ)} {u v : ℝ} (huv : u ≤ v)
    {r f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 1 r D) (hf : ContDiffOn ℝ 1 f D)
    (hsub : centreTriangle u v ⊆ D)
    (hz : ∀ t ∈ Icc u v, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2)
    (hfz : ∀ t ∈ Icc u v, f (t,t) = 0)
    (hpos : ∀ p ∈ centreTriangle u v, p.1 < p.2 → 0 < r p) :
    ∃ M ≥ 0, ∀ p ∈ centreTriangle u v, p.1 < p.2 → |f p|/r p ≤ M := by
  obtain ⟨κ,hκ,hlower⟩ := riaIe_radius_lower huv hD hr hsub hz hpos
  obtain ⟨H,hH,hHeq,-⟩ := riaIe_factor_first hD hf hsub hfz
  obtain ⟨B,hB⟩ := (riaIe_triangle_compact u v).exists_bound_of_continuousOn hH.continuousOn
  refine ⟨|B|/κ,by positivity,fun p hp hoff => ?_⟩
  have hgap : 0 ≤ p.2-p.1 := sub_nonneg.mpr hp.2.1
  have hHb : |H p| ≤ |B| := by
    have hh : |H p| ≤ B := by simpa only [Real.norm_eq_abs] using hB p hp
    exact hh.trans (le_abs_self B)
  apply (div_le_iff₀ (hpos p hp hoff)).mpr
  rw [hHeq p hp,abs_mul,abs_of_nonneg hgap]
  calc
    (p.2-p.1)*|H p| ≤ |B| *(p.2-p.1) := by nlinarith [hHb]
    _ = (|B|/κ)*(κ*(p.2-p.1)) := by field_simp
    _ ≤ (|B|/κ)*r p := mul_le_mul_of_nonneg_left (hlower p hp) (by positivity)

/-- Graph node RIA-IE: division of a quadratically
vanishing C² quantity by r*r_G is bounded on the punctured triangle. -/
theorem riaIe_second_quotient_bounded {D : Set (ℝ × ℝ)} {u v : ℝ} (huv : u ≤ v)
    {r f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 1 r D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : centreTriangle u v ⊆ D)
    (hz : ∀ t ∈ Icc u v, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2)
    (hfz : ∀ t ∈ Icc u v, f (t,t) = 0 ∧ partialV D f (t,t) = 0)
    (hpos : ∀ p ∈ centreTriangle u v, p.1 < p.2 → 0 < r p) :
    ∃ M ≥ 0, ∀ p ∈ centreTriangle u v, p.1 < p.2 → |f p|/(r p*radius p) ≤ M := by
  obtain ⟨κ,hκ,hlower⟩ := riaIe_radius_lower huv hD hr hsub hz hpos
  obtain ⟨H,hH,hHeq⟩ := riaIe_factor_second hD hf hsub hfz
  obtain ⟨B,hB⟩ := (riaIe_triangle_compact u v).exists_bound_of_continuousOn hH.continuousOn
  refine ⟨2*|B|/κ,by positivity,fun p hp hoff => ?_⟩
  have hgap : 0 < p.2-p.1 := sub_pos.mpr hoff
  have hrg : 0 < radius p := by change 0 < (p.2-p.1)/2; positivity
  have hHb : |H p| ≤ |B| := by
    have hh : |H p| ≤ B := by simpa only [Real.norm_eq_abs] using hB p hp
    exact hh.trans (le_abs_self B)
  apply (div_le_iff₀ (mul_pos (hpos p hp hoff) hrg)).mpr
  rw [hHeq p hp,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hh := mul_le_mul_of_nonneg_right (hlower p hp) hrg.le
  have hscale := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*|B|/κ by positivity)
  have he : (2*|B|/κ)*(κ*(p.2-p.1)*radius p) = (p.2-p.1)^2*|B| := by
    unfold radius
    field_simp
  rw [he] at hscale
  exact (mul_le_mul_of_nonneg_left hHb (sq_nonneg _)).trans hscale

end CriticalCollapse.LocRi191
