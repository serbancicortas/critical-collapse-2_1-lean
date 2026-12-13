module

public import CriticalCollapse.Proofs.Bnc04d.FlatProfiles
public import CriticalCollapse.Proofs.Bnc04d.PositiveRows

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Filter Topology MeasureTheory Real Bnc04b Bnc04c

/-- Graph node BNC09-04: the flat radius x+y is
strictly positive at every point of the punctured source quadrant. -/
theorem bnc0904_punctured_gap {uEdge η : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ bncPuncturedQuadrant uEdge η) : 0 < p.2-p.1 := by
  have hle : p.1 ≤ p.2 := hp.1.1.2.trans hp.1.2.1
  apply sub_pos.mpr
  by_contra hn
  have hge : p.2 ≤ p.1 := le_of_not_gt hn
  have hx : p.1=uEdge := by linarith [hp.1.1.2,hp.1.2.1]
  have hy : p.2=uEdge := by linarith [hp.1.1.2,hp.1.2.1]
  exact hp.2 (Prod.ext hx hy)

/-- Graph node BNC09-04: actual normalized
vertical loop kernels are dominated by rho^3 times their flat kernels. -/
theorem bnc0904_characteristicKernel23_flat {uEdge η m M : ℝ}
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (p : bncPuncturedQuadrant uEdge η) {t : ℝ}
    (ht : t ∈ Ioo 0 (characteristicLength uEdge true p)) :
    characteristicKernel uEdge η r true p 5 1 t ≤
      (M/m)^3*flatKernel (uEdge-p.val.1) (p.val.2-uEdge) 5 1 t := by
  let z := characteristicPoint uEdge true p t
  have hz := bnc0904_characteristicPoint_punctured true p.property.1 ht
  have hs := bnc0904_characteristic_slopes g true p.property.1 (Ioo_subset_Icc_self ht)
  have hMM := (g.slopes p p.property.1).1.trans (g.slopes p p.property.1).2.1
  have hgp := bnc0904_punctured_gap p.property
  have hgz := bnc0904_punctured_gap hz
  have hrp := bnc0904_radius_positive g p.property
  have hrz := bnc0904_radius_positive g hz
  have hcomp := bnc0904_kernel23_flat g.lower_pos hMM (g.lower_pos.le.trans hs.2.2.1) hs.2.2.2
    hgp hgz.le (bnc0904_radius_comparison g p.property.1).1 hrz.le
    (bnc0904_radius_comparison g hz.1).2
  have hleft : characteristicKernel uEdge η r true p 5 1 t =
      characteristicCoefficient uEdge η true r p t*r z*sqrt (r z)/(2*(r p)^2*sqrt (r p)) := by
    dsimp only [characteristicKernel]
    rw [show (5/2:ℝ)-1=3/2 by norm_num,(bnc0904_half_powers hrz.le).2.1,(bnc0904_half_powers hrp.le).1]
    dsimp [z]
    field_simp [(sqrt_pos.mpr hgz).ne']
  have hright : flatKernel (uEdge-p.val.1) (p.val.2-uEdge) 5 1 t =
      (z.2-z.1)*sqrt (z.2-z.1)/(2*(p.val.2-p.val.1)^2*sqrt (p.val.2-p.val.1)) := by
    have he : (uEdge-p.val.1)+(p.val.2-uEdge)=p.val.2-p.val.1 := by ring
    have hi : (uEdge-p.val.1)+t=z.2-z.1 := by dsimp [z,characteristicPoint]; ring
    dsimp [flatKernel]
    rw [he,hi,show (5/2:ℝ)-1=3/2 by norm_num,(bnc0904_half_powers hgz.le).2.1,(bnc0904_half_powers hgp.le).1]
    dsimp only [z]
    field_simp [(sqrt_pos.mpr hgz).ne']
  rw [hleft,hright]
  exact hcomp

/-- Graph node BNC09-04: actual normalized
horizontal loop kernels are dominated by rho times their flat kernels. -/
theorem bnc0904_characteristicKernel32_flat {uEdge η m M : ℝ}
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (p : bncPuncturedQuadrant uEdge η) {t : ℝ}
    (ht : t ∈ Ioo 0 (characteristicLength uEdge false p)) :
    characteristicKernel uEdge η r false p 1 5 t ≤
      (M/m)*flatKernel (p.val.2-uEdge) (uEdge-p.val.1) 1 5 t := by
  let z := characteristicPoint uEdge false p t
  have hz := bnc0904_characteristicPoint_punctured false p.property.1 ht
  have hs := bnc0904_characteristic_slopes g false p.property.1 (Ioo_subset_Icc_self ht)
  have hgp := bnc0904_punctured_gap p.property
  have hgz := bnc0904_punctured_gap hz
  have hrp := bnc0904_radius_positive g p.property
  have hrz := bnc0904_radius_positive g hz
  have hcomp := bnc0904_kernel32_flat g.lower_pos (g.lower_pos.le.trans hs.2.2.1) hs.2.2.2
    hgp hgz (bnc0904_radius_comparison g p.property.1).1 (bnc0904_radius_comparison g hz.1).1
  have hleft : characteristicKernel uEdge η r false p 1 5 t =
      5*(characteristicCoefficient uEdge η false r p t/(2*sqrt (r p)*sqrt (r z))) := by
    dsimp only [characteristicKernel]
    rw [show (1/2:ℝ)-1= -(1/2) by norm_num,(bnc0904_half_powers hrz.le).2.2,← Real.sqrt_eq_rpow]
    dsimp [z]
    field_simp [(sqrt_pos.mpr hgz).ne']
  have hright : flatKernel (p.val.2-uEdge) (uEdge-p.val.1) 1 5 t =
      5*(1/(2*sqrt (p.val.2-p.val.1)*sqrt (z.2-z.1))) := by
    have he : (p.val.2-uEdge)+(uEdge-p.val.1)=p.val.2-p.val.1 := by ring
    have hi : (p.val.2-uEdge)+t=z.2-z.1 := by dsimp [z,characteristicPoint]; ring
    dsimp [flatKernel]
    rw [he,hi,show (1/2:ℝ)-1= -(1/2) by norm_num,(bnc0904_half_powers hgz.le).2.2,← Real.sqrt_eq_rpow]
    dsimp only [z]
    field_simp [(sqrt_pos.mpr hgz).ne']
  rw [hleft,hright]
  nlinarith only [mul_le_mul_of_nonneg_left hcomp (show (0:ℝ)≤5 by norm_num)]

end CriticalCollapse.Bnc04d
