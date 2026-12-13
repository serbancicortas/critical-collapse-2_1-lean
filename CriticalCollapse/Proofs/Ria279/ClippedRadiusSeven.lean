module

public import CriticalCollapse.Proofs.Ria279.ClippedFactorSeven
public import CriticalCollapse.Proofs.Ri211.EnergyGeometry

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191

/-- R63B-3-SRC-CLIPPED, RR-63B-STEPS L143,L157: the source
first-crossing radius comparison on Delta. No radius comparison is assumed;
only the second pointwise radius-error weight and local smallness are used. -/
theorem r63b3srcClipped_radiusUpper7 {D : Set (ℝ × ℝ)} {u v seam Λ c C : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hC : 0 ≤ C) (hsmall : C*|u|^2 ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ)
    (hsub : clippedDelta7 u v seam ⊆ D)
    (hrr : ∀ p ∈ clippedDelta7 u v seam, |r p-radius p| ≤ C*(r p)^2*|p.1|) :
    ∀ p ∈ clippedDelta7 u v seam, r p ≤ p.2-p.1 := by
  have hcen : ∀ t ∈ Icc u (min v seam), r (t,t) = 0 := fun t ht =>
    (hdata.1 _ (hsub ⟨ht.1,le_min le_rfl (ht.2.trans (min_le_right _ _)),ht.2.trans (min_le_left _ _)⟩)).2.mpr rfl
  obtain ⟨H,hH,hEq,hCen⟩ := r63b3srcClipped_factorFirst7 hs.2.1
    (hs.2.2.2.1.of_le (by norm_num)) hsub hcen
  have hHc : ∀ t ∈ Icc u (min v seam), H (t,t) = 1/2 := by
    intro t ht
    rw [hCen t ht]
    exact (hdata.2 _ (hsub ⟨ht.1,le_min le_rfl (ht.2.trans (min_le_right _ _)),ht.2.trans (min_le_left _ _)⟩) rfl).1
  intro p hp
  by_contra hbad
  have hbad' : p.2-p.1 < r p := lt_of_not_ge hbad
  have hdiag : p.1 ≠ p.2 := by
    intro he
    have hpEq : p = (p.1,p.1) := Prod.ext rfl he.symm
    rw [hpEq,hcen p.1 ⟨hp.1,le_min ((le_min_iff.mp hp.2.1).1.trans hp.2.2) (le_min_iff.mp hp.2.1).2⟩] at hbad'
    dsimp only at hbad'
    linarith
  have hgap : 0 < p.2-p.1 := sub_pos.mpr (lt_of_le_of_ne (le_min_iff.mp hp.2.1).1 hdiag)
  have hHp : 1 < H p := by rw [hEq p hp] at hbad'; nlinarith only [hbad',hgap]
  have hpath : ContinuousOn (fun t => H (p.1,t)) (Icc p.1 p.2) :=
    hH.continuousOn.comp (by fun_prop) (fun _ _ => mem_univ _)
  have hstart := hHc p.1 ⟨hp.1,le_min ((le_min_iff.mp hp.2.1).1.trans hp.2.2) (le_min_iff.mp hp.2.1).2⟩
  obtain ⟨t,ht,hHt⟩ := intermediate_value_Icc (le_min_iff.mp hp.2.1).1 hpath
    (show (1:ℝ) ∈ Icc (H (p.1,p.1)) (H (p.1,p.2)) by
      rw [hstart]; exact ⟨by norm_num,hHp.le⟩)
  dsimp only at hHt
  have htD : (p.1,t) ∈ clippedDelta7 u v seam := ⟨hp.1,le_min ht.1 (le_min_iff.mp hp.2.1).2,ht.2.trans hp.2.2⟩
  have htneq : p.1 ≠ t := by
    intro he
    rw [← he,hstart] at hHt
    norm_num at hHt
  have hgt : 0 < t-p.1 := sub_pos.mpr (lt_of_le_of_ne ht.1 htneq)
  have hrEq : r (p.1,t) = t-p.1 := by rw [hEq _ htD,hHt,mul_one]
  have hh := hrr _ htD
  rw [hrEq] at hh
  have hR : radius (p.1,t) = (t-p.1)/2 := rfl
  rw [hR,abs_of_nonneg (by linarith only [hgt])] at hh
  have hu : u < 0 := huv.trans_lt hv
  have hp0 : p.1 < 0 := ((le_min_iff.mp hp.2.1).1.trans hp.2.2).trans_lt hv
  have ht0 : t < 0 := (ht.2.trans hp.2.2).trans_lt hv
  have hU : |p.1| ≤ |u| := by rw [abs_of_neg hp0,abs_of_neg hu]; linarith only [hp.1]
  have hlen : t-p.1 ≤ |p.1| := by rw [abs_of_neg hp0]; linarith only [ht0]
  have hprod : (t-p.1)*|p.1| ≤ |u|^2 := by
    have hh := mul_le_mul_of_nonneg_right hlen (abs_nonneg p.1)
    nlinarith only [hh,hU,sq_abs p.1,sq_abs u,abs_nonneg p.1,abs_nonneg u]
  have hm := mul_le_mul_of_nonneg_left hprod (mul_nonneg hC hgt.le)
  have hsml := mul_le_mul_of_nonneg_right hsmall hgt.le
  dsimp only at hh
  nlinarith only [hh,hm,hsml,hgt]

end CriticalCollapse.Ria279
