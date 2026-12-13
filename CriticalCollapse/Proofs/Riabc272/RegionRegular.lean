module

public import CriticalCollapse.Proofs.Riabc272.Threshold

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set CentreExt Ri211

/-- Graph node RIA-BC, standing condition P1: (c1) makes the upper Region I boundary lie strictly above its centre. -/
theorem riaBc_threshold_p1 {Λ d K uIn : ℝ} (hΛ : Λ < 0)
    (hd : 3/4 ≤ d) (hd1 : d < 1) (hK : 0 < K) (_huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ d K) :
    K*|uIn|^(d+1) < 1 := by
  have hA : 0 < d+1 := by linarith
  have hbound := (riaBc_threshold_conditions hΛ hd hd1 hK (abs_nonneg uIn) hcut).1
  have hxy : |uIn| < K^(-1/(d+1)) := by
    have hpos := Real.rpow_pos_of_pos hK (-1/(d+1))
    have hh := hbound.trans (min_le_right _ _)
    linarith
  have hp := Real.rpow_lt_rpow (abs_nonneg uIn) hxy hA
  have hpow : (K^(-1/(d+1)))^(d+1) = K⁻¹ := by
    rw [← Real.rpow_mul hK.le]
    have he : (-1/(d+1))*(d+1) = -1 := by field_simp
    rw [he,Real.rpow_neg_one]
  rw [hpow] at hp
  have hh := mul_lt_mul_of_pos_left hp hK
  simpa only [mul_inv_cancel₀ hK.ne'] using hh

/-- Graph node RIA-BC, triangle cover: Region I is covered by nondegenerate centre triangles, including on
Gamma, the initial cone, and the curved outer edge. Every point lies in
a nondegenerate centre triangle contained in Region I. -/
theorem riaBc_region_triangle_cover {d K uIn : ℝ} (hd : 0 ≤ d) (hK : 0 < K)
    (huIn : uIn < 0) (hP1 : K*|uIn|^(d+1) < 1) :
    ∀ p ∈ regionK d K uIn, ∃ a b : ℝ, a < b ∧
      p ∈ centreTriangle a b ∧ centreTriangle a b ⊆ regionK d K uIn := by
  intro p hp
  by_cases he : p.1 = p.2
  · have hU : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
    have habs : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hp.2.1,abs_of_neg huIn]
      linarith only [hp.1]
    have hsmall : K*|p.1|^(d+1) < 1 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) habs (by positivity)) hK.le).trans_lt hP1
    let b := -(K*|p.1|^(d+2))
    have hmul : K*|p.1|^(d+2) < |p.1| := by
      have hh := mul_lt_mul_of_pos_right hsmall hU
      have hex : |p.1|^(d+2) = |p.1|^(d+1)*|p.1| := by
        rw [show d+2 = (d+1)+1 by ring,Real.rpow_add hU,Real.rpow_one]
      rw [hex]
      nlinarith only [hh]
    have hpb : p.1 < b := by
      dsimp [b]
      have hab := abs_of_neg hp.2.1
      linarith only [hmul,hab]
    have hq : (p.1,b) ∈ regionK d K uIn := ⟨hp.1,hp.2.1,hpb.le,le_rfl⟩
    have htri := riaEs_region_triangle hd hK hq
    exact ⟨p.1,b,hpb,⟨le_rfl,he.le,by rw [← he]; exact hpb.le⟩,htri⟩
  · have hlt : p.1 < p.2 := lt_of_le_of_ne hp.2.2.1 he
    exact ⟨p.1,p.2,hlt,⟨le_rfl,hlt.le,le_rfl⟩,riaEs_region_triangle hd hK hp⟩

/-- Graph node RIA-BC, within-domain geometry:
the nondegenerate centre-triangle cover supplies unique within-domain
derivatives at every Region I boundary point. -/
theorem riaBc_region_uniqueDiff {d K uIn : ℝ} (hd : 0 ≤ d) (hK : 0 < K)
    (huIn : uIn < 0) (hP1 : K*|uIn|^(d+1) < 1) :
    UniqueDiffOn ℝ (regionK d K uIn) := by
  intro p hp
  obtain ⟨a,b,hab,hpT,hTR⟩ := riaBc_region_triangle_cover hd hK huIn hP1 p hp
  exact (uniqueDiffOn_centreTriangle hab p hpT).mono hTR

end CriticalCollapse.Riabc272
