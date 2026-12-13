module

public import CriticalCollapse.Proofs.C3xH2_198.Root
public import CriticalCollapse.Proofs.C3xH3Fix205.Root

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set Filter Topology Abel Loc4 Loc4b GtCt14 Flat ZClass ReadyD179 Znorm186 Loc4Tame157
open scoped ENNReal

/--: the affine top-order forcing constant A3. -/
noncomputable def aThree (Λ α κ₂ η₂ κ₃ η₃ : ℝ) : ℝ :=
  κ₃+cA α*η₃+570*bigL2 Λ κ₂^5+1100*smallL3 Λ α κ₂ η₂^6

/-- Graph node C3-X, invariance step: the source
delta3X threshold makes the affine top-order multiplier at most one half. -/
theorem c3x_halfMultiplier {Λ α κ η δ : ℝ} (hα1 : α < 1) (hκ : 1 ≤ κ)
    (hη : 0 ≤ η) (hδ : 0 < δ) (hwidth : δ ≤ delta3X Λ α κ η) :
    4300*smallL3 Λ α κ η^5*δ^(1-(α-1/2)) ≤ 1/2 := by
  let l := smallL3 Λ α κ η
  have hl : 0 < l := by
    have hh := (C3xH3_200.smallL3_bounds (Λ := Λ) hκ hα1 hη).1
    dsimp [l]
    linarith
  have hb : 0 < 1-(α-1/2) := by linarith
  have hc : 0 < 8600*l^5 := by positivity
  have hp : δ^(1-(α-1/2)) ≤ 1/(8600*l^5) := by
    calc
      _ ≤ ((8600*l^5)^(-(1/(1-(α-1/2)))))^(1-(α-1/2)) :=
        Real.rpow_le_rpow hδ.le (hwidth.trans (min_le_right _ _)) hb.le
      _ = (8600*l^5)^(-(1/(1-(α-1/2)))*(1-(α-1/2))) := (Real.rpow_mul hc.le _ _).symm
      _ = _ := by
        rw [show -(1/(1-(α-1/2)))*(1-(α-1/2)) = -1 by
          rw [neg_mul,one_div,inv_mul_cancel₀ hb.ne'],Real.rpow_neg_one,one_div]
  calc
    _ ≤ 4300*l^5*(1/(8600*l^5)) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 1/2 := by field_simp; ring

/-- Graph node C3-X, invariance step: the actual
Phi map preserves the high-order conditions and the joint T3 sublevel.
The numerical sublevel R is arbitrary once it dominates twice A3. -/
theorem c3x_highInvariant {Λ α t₀ δ R : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hFH2 : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    (hwidth : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))
    (hR : 2*aThree Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
      (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) ≤ R)
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hr : ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ))
    (hw : ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ))
    (hp : ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ))
    (hz2 : zTwo α (deltaJ t₀ δ) X ≤
      ENNReal.ofReal (z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)))
    (hz3 : zThree α (deltaJ t₀ δ) X < ⊤)
    (ht : topTripleNorm 3 (deltaJ t₀ δ) X+(zThree α (deltaJ t₀ δ) X).toReal ≤ R) :
    ContDiffOn ℝ 4 (gtCt14Map Λ t₀ δ F X).1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 3 (gtCt14Map Λ t₀ δ F X).2.1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 3 (gtCt14Map Λ t₀ δ F X).2.2 (deltaJ t₀ δ) ∧
    zTwo α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) ≤
      ENNReal.ofReal (z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) ∧
    zThree α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) < ⊤ ∧
    topTripleNorm 3 (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X)+
      (zThree α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X)).toReal ≤ R := by
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)) := hF.of_le (by norm_num)
  have hκ1 : 1 ≤ kappa2 t₀ δ F := le_max_left _ _
  have hκ2 : fC2Norm t₀ δ F ≤ kappa2 t₀ δ F := le_max_right _ _
  have hM : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ bigM2 Λ (kappa2 t₀ δ F) := by
    have h0 := fC2Norm_nonneg t₀ δ F
    dsimp [bigM2]
    nlinarith
  have hdH := hwidth.trans (min_le_left _ _)
  have hd1 : δ ≤ 1 := hdH.trans (min_le_left _ _)
  have hdsqrt : δ ≤ (Real.sqrt (2*bigM2 Λ (kappa2 t₀ δ F)))⁻¹ :=
    hdH.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hreg := loc4Tame_regular hΛ hF2 hM (le_min hd1 hdsqrt) (by norm_num : 3 ≤ 3) hX hr hw hp
  have h2 := C3xH2_198.c3xH2_phiInvariant hΛ hα hα1 hδ hF2 hFH2 hκ1 hκ2 le_rfl hdH hX hz2
  have h3 := C3xH3Fix205.c3xH3_root hΛ hα hα1 hδ hF hFH hwidth hX hr hw hp hz2 hz3.ne
  refine ⟨hreg.1,hreg.2.1,hreg.2.2,h2,h3.2.1.trans_lt ENNReal.ofReal_lt_top,?_⟩
  have hhalf := c3x_halfMultiplier hα1 hκ1 ENNReal.toReal_nonneg hδ hwidth
  change 4300*smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)^5*δ^(1-(α-1/2)) ≤ 1/2 at hhalf
  have hT0 : 0 ≤ topTripleNorm 3 (deltaJ t₀ δ) X+(zThree α (deltaJ t₀ δ) X).toReal :=
    add_nonneg (topTripleNorm_nonneg _ _ _) ENNReal.toReal_nonneg
  have hh := mul_le_mul_of_nonneg_right hhalf hT0
  dsimp [aThree] at hR
  nlinarith [h3.2.2]

end CriticalCollapse.C3xCont212
