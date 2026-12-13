module

public import Mathlib
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Calc.Schwarz
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BOOT, EXTE-CLOSE §3.2: all three terminal-cone data
bounds follow directly from the two actual source-size rows. The log
offset cancels by subtracting the terminal corner value. The raw bounds
are uniform before the terminal endpoint and require no chart-error
or small-Jacobian premise. -/
theorem exterior_boot_terminal_data {a b W β ε S Λ : ℝ}
    (hab : a < b) (hW : W ∈ Ioc (0:ℝ) 1) (hε : ε ∈ Icc 0 1)
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) Ω r φ)
    (he : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) ΩE rE φE) :
    let Q := Icc a b ×ˢ Icc 0 W
    (∀ v ∈ Icc 0 W,
      |partialV Q φ (b,v)| ≤ S*|b|^β ∧ |partialV Q φE (b,v)| ≤ S*|b|^β ∧
      |partialV Q r (b,v)| ≤ S*|b|^(β+1) ∧ |partialV Q rE (b,v)| ≤ S*|b|^(β+1) ∧
      |partialV Q (fun p => Real.log (Ω p)) (b,v)| ≤ S*|b|^β ∧
      |partialV Q (fun p => Real.log (ΩE p)) (b,v)| ≤ S*|b|^β) →
    ∀ v ∈ Icc 0 W,
      |partialV Q φE (b,v)-(1-ε)*partialV Q φ (b,v)| ≤ 2*S*|b|^β ∧
      |partialV Q rE (b,v)-partialV Q r (b,v)| ≤ 2*S*|b|^(β+1) ∧
      |(Real.log (ΩE (b,v))-Real.log (Ω (b,v)))-
        (Real.log (ΩE (b,0))-Real.log (Ω (b,0)))| ≤ 2*S*|b|^β := by
  intro Q hsize v hv
  have ht : |1-ε| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [hε.2])]
    linarith only [hε.1]
  have hlog : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) Q :=
    h.2.2.1.log (fun p hp => (h.2.2.2.2.2.1 p hp).ne')
  have hlogE : ContDiffOn ℝ 2 (fun p => Real.log (ΩE p)) Q :=
    he.2.2.1.log (fun p hp => (he.2.2.2.2.2.1 p hp).ne')
  have hder : ∀ z ∈ Icc 0 W, HasDerivWithinAt
      (fun z => Real.log (ΩE (b,z))-Real.log (Ω (b,z)))
      (partialV Q (fun p => Real.log (ΩE p)) (b,z)-
        partialV Q (fun p => Real.log (Ω p)) (b,z)) (Icc 0 W) z := by
    intro z hz
    exact (Calc.hasDerivWithinAt_slice_partialV (p := (b,z)) (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)
      (hlogE.differentiableOn (by norm_num) (b,z) ⟨⟨hab.le,le_rfl⟩,hz⟩)).sub
      (Calc.hasDerivWithinAt_slice_partialV (p := (b,z)) (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)
        (hlog.differentiableOn (by norm_num) (b,z) ⟨⟨hab.le,le_rfl⟩,hz⟩))
  have hbound : ∀ z ∈ Ico 0 W,
      ‖partialV Q (fun p => Real.log (ΩE p)) (b,z)-
        partialV Q (fun p => Real.log (Ω p)) (b,z)‖ ≤ 2*S*|b|^β := by
    intro z hz
    obtain ⟨_,_,_,_,h1,h2⟩ := hsize z (Ico_subset_Icc_self hz)
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add h2 h1).trans_eq (by ring))
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound v hv
  simp only [Real.norm_eq_abs,sub_zero] at H
  obtain ⟨hφ,hφE,hr,hrE,_,_⟩ := hsize v hv
  have hφ' : |(1-ε)*partialV Q φ (b,v)| ≤ S*|b|^β := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans (by simpa only [one_mul] using hφ)
  have hn : 0 ≤ 2*S*|b|^β := by
    nlinarith only [hφ,abs_nonneg (partialV Q φ (b,v))]
  refine ⟨(abs_sub _ _).trans ((add_le_add hφE hφ').trans_eq (by ring)),
    (abs_sub _ _).trans ((add_le_add hrE hr).trans_eq (by ring)),?_⟩
  exact H.trans (by nlinarith only [hv.2.trans hW.2,hn])

/-- EXT-BOOT, EXTE-CLOSE §3.2, C0-r: exact corner matching
and the incoming-radius boundary derivative imply its full radius
bound. The integration is along the closed incoming edge, including
both endpoints; the weaker q+2 weight is derived rather than assumed. -/
theorem exterior_boot_radius_boundary {a b W q η ε CD Λ : ℝ}
    (hb : b < 0) (ha : -1 ≤ a) (hW : 0 < W)
    (hη : η ≤ 2) (hq : q ≤ 1) (hε : 0 ≤ ε) (hCD : 0 ≤ CD)
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) Ω r φ)
    (he : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) ΩE rE φE)
    (hcorner : rE (b,0) = r (b,0)) :
    let Q := Icc a b ×ˢ Icc 0 W
    (∀ u ∈ Icc a b, |partialU Q rE (u,0)-partialU Q r (u,0)| ≤ CD*ε*|u|^(2-η)) →
    ∀ u ∈ Icc a b,
      |rE (u,0)-r (u,0)| ≤ CD*ε*|u|^(3-η) ∧
      |rE (u,0)-r (u,0)| ≤ CD*ε*|u|^(q+2-η) := by
  intro Q hzero u hu
  have hder : ∀ z ∈ Icc a b, HasDerivWithinAt (fun z => rE (z,0)-r (z,0))
      (partialU Q rE (z,0)-partialU Q r (z,0)) (Icc a b) z := by
    intro z hz
    exact (Calc.hasDerivWithinAt_slice_partialU (p := (z,0))
      (show (0:ℝ) ∈ Icc 0 W from ⟨le_rfl,hW.le⟩)
      (he.2.2.2.1.differentiableOn (by norm_num) (z,0) ⟨hz,le_rfl,hW.le⟩)).sub
      (Calc.hasDerivWithinAt_slice_partialU (p := (z,0))
        (show (0:ℝ) ∈ Icc 0 W from ⟨le_rfl,hW.le⟩)
        (h.2.2.2.1.differentiableOn (by norm_num) (z,0) ⟨hz,le_rfl,hW.le⟩))
  have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt hb).ne
  have hD : ∀ z ∈ Icc u b, HasDerivWithinAt (fun z => rE (z,0)-r (z,0))
      (partialU Q rE (z,0)-partialU Q r (z,0)) (Icc u b) z := by
    intro z hz
    exact (hder z ⟨hu.1.trans hz.1,hz.2⟩).mono (Icc_subset_Icc hu.1 le_rfl)
  have hbound : ∀ z ∈ Ico u b, ‖partialU Q rE (z,0)-partialU Q r (z,0)‖ ≤ CD*ε*|u|^(2-η) := by
    intro z hz
    have hzu : |z| ≤ |u| := by
      rw [abs_of_neg (hz.2.trans hb),abs_of_neg (hu.2.trans_lt hb)]
      linarith only [hz.1]
    rw [Real.norm_eq_abs]
    exact (hzero z ⟨hu.1.trans hz.1,hz.2.le⟩).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hzu (by linarith only [hη]))
        (mul_nonneg hCD hε))
  have HM := norm_image_sub_le_of_norm_deriv_le_segment' hD hbound b ⟨hu.2,le_rfl⟩
  rw [Real.norm_eq_abs,hcorner,sub_self,zero_sub,abs_neg] at HM
  have hlen : b-u ≤ |u| := by rw [abs_of_neg (hu.2.trans_lt hb)]; linarith only [hb]
  have hr : |rE (u,0)-r (u,0)| ≤ CD*ε*|u|^(3-η) := by
    calc
      _ ≤ (CD*ε*|u|^(2-η))*(b-u) := HM
      _ ≤ (CD*ε*|u|^(2-η))*|u| := by gcongr
      _ = _ := by
        calc
          _ = CD*ε*(|u|^(2-η)*|u|^(1:ℝ)) := by rw [Real.rpow_one]; ring
          _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  refine ⟨hr,hr.trans ?_⟩
  have hx1 : |u| ≤ 1 := by rw [abs_of_neg (hu.2.trans_lt hb)]; linarith only [ha,hu.1]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith only [hq])) (mul_nonneg hCD hε)

end CriticalCollapse.Remainder
