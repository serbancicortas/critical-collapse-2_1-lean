module

public import CriticalCollapse.Proofs.Remainder.TransportCalculus
public import CriticalCollapse.Proofs.B0.Regions
public import CriticalCollapse.Section4.VCurve

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull

/-- R1F-INIT (REGION-I-FOURTH L250,L296): the matching curve
lies in Region I and in the literal transport region under R1F-U. -/
theorem init_cone_geometry {Λ c uIn u : ℝ} (hΛ : Λ < 0)
    (hc₁ : 3/4 ≤ c^2) (hc₂ : c^2 < 1)
    (huIn : uIn ∈ Ico (-R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂) 0)
    (hu : u ∈ Ico uIn 0) :
    (u,vCurve c Λ u) ∈ regionI c Λ uIn ∧ u < vCurve c Λ u ∧
      vCurve c Λ u < 0 ∧ vCurve c Λ u/u ≤ 1-Strip294.r1fDeltaS := by
  let K := R1fu287.r1fK c |Λ|
  have hK : 0 < K := R1fu287.r1fK_pos (abs_pos.mpr hΛ.ne)
  have hc : 0 < c^2 := by linarith only [hc₁]
  have he : vCurve c Λ u = -(K*|u|^(c^2+2)) := by
    unfold vCurve K R1fu287.r1fK
    rw [show 1+alphaC c/c^2 = c^2+2 by rw [alphaC,mul_div_cancel_left₀ _ hc.ne']; ring]
  have hU : 0 < |u| := abs_pos.mpr hu.2.ne
  have hv : vCurve c Λ u < 0 := by rw [he]; exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos hU _))
  have hUin : |u| ≤ |uIn| := by rw [abs_of_neg hu.2,abs_of_neg huIn.2]; linarith only [hu.1]
  have hmem := R1fu287.r1fU_mem_prop31Thresholds hΛ hc₁ hc₂ huIn
  have hsmall : K*|u|^(c^2+1) ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hUin (by positivity)) hK.le).trans hmem.2.2.1
  have hratio : vCurve c Λ u/u = K*|u|^(c^2+1) := by
    rw [he, show c^2+2 = (c^2+1)+1 by ring,Real.rpow_add_one hU.ne',abs_of_neg hu.2]
    field_simp [hu.2.ne]
  have hlt : u < vCurve c Λ u := by
    have H : vCurve c Λ u/u < 1 := by rw [hratio]; linarith only [hsmall]
    have H' := (div_lt_iff_of_neg hu.2).mp H
    linarith only [H']
  refine ⟨?_,hlt,hv,?_⟩
  · rw [R1fu287.regionI_eq_regionK_r1fK hc]
    exact ⟨hu.1,hu.2,hlt.le,he.le⟩
  · rw [hratio]
    have hd := Strip294.r1fDelta_bounds.2.2.2
    linarith only [hd,hsmall]

/-- R1F-INIT (REGION-I-FOURTH L303): the polynomial and
real-power inverse chart agree, including both closed-slice endpoints. -/
theorem init_chart_interval (n : ℕ) (hn : 4 ≤ n) {s t : ℝ} (hst : s < t) (ht : t < 0) :
    let v := fun x : ℝ => -(x^(2*n))
    let I := Icc (B0.b0Vchart n s) (B0.b0Vchart n t)
    s < 0 ∧ B0.b0Vchart n s < B0.b0Vchart n t ∧
    B0.b0Vchart n t < 0 ∧ v (B0.b0Vchart n t) = t ∧
    UniqueDiffOn ℝ I ∧ MapsTo v I (Icc s t) := by
  intro v I
  have hs : s < 0 := hst.trans ht
  have hn1 : 1 ≤ n := by omega
  have hchart : B0.b0Vchart n s < B0.b0Vchart n t :=
    (B0.b0Vchart_lt_iff hn1 hs ht).mpr hst
  have hepoly (x : ℝ) : v x = B0.b0vOfV n x := by
    dsimp only [v,B0.b0vOfV]
    rw [show 2*(n:ℝ) = ((2*n:ℕ):ℝ) by push_cast; ring,
      Real.rpow_natCast,pow_abs_two_mul]
  have hinv (w : ℝ) (hw : w < 0) : v (B0.b0Vchart n w) = w := by
    rw [hepoly]
    dsimp only [B0.b0vOfV,B0.b0Vchart]
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg w) _),
      ← Real.rpow_mul (abs_nonneg w),show (1/(2*(n:ℝ)))*(2*(n:ℝ)) = 1 by
        have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        field_simp,
      Real.rpow_one,abs_of_neg hw,neg_neg]
  refine ⟨hs,hchart,B0.b0Vchart_neg ht,hinv t ht,uniqueDiffOn_Icc hchart,?_⟩
  intro x hx
  have hx0 : x < 0 := hx.2.trans_lt (B0.b0Vchart_neg ht)
  have hvx : v x < 0 := by rw [hepoly]; exact B0.b0vOfV_neg hx0
  have hix : B0.b0Vchart n (v x) = x := by
    rw [hepoly]; exact B0.b0Vchart_b0vOfV hn1 hx0
  refine ⟨(B0.b0Vchart_le_iff hn1 hs hvx).mp ?_,(B0.b0Vchart_le_iff hn1 hvx ht).mp ?_⟩
  · rw [hix]; exact hx.1
  · rw [hix]; exact hx.2

end CriticalCollapse.Remainder
