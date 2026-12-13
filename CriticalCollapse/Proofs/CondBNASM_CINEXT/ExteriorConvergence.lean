module

public import CriticalCollapse.Proofs.Skel.BNASM_CINEXT
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_bondi_c2_differences_exterior
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c_in_convergence
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition_c_in_convergence
import CriticalCollapse.Proofs.BnChainE.EqualRadius
import CriticalCollapse.Proofs.RrChainB.SourceRadial

public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- Exterior common-radius convergence. The target interface already supplies
the paired exterior estimates and each of the three preceding derivative
bounds on the same radial profile. -/
theorem BNASM_CINEXT_of_skel
    (h_P_exterior_region_epsilon_proposition_bondi_c2_differences_exterior :
      Skel.P_exterior_region_epsilon_proposition_bondi_c2_differences_exterior)
    (h_P_exterior_region_epsilon_proposition_c1_differences_exterior :
      Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior)
    (h_P_region_i_epsilon_proposition_c_in_convergence :
      Skel.P_region_i_epsilon_proposition_c_in_convergence)
    (h_P_region_ii_epsilon_part_1_proposition_c_in_convergence :
      Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence)
    (h_P_region_ii_epsilon_part_2_proposition_c_in_convergence :
      Skel.P_region_ii_epsilon_part_2_proposition_c_in_convergence) :
    Skel.BNASM_CINEXT := by
  intro n hn Λ hΛ c η hη
  refine ⟨1, zero_lt_one, le_rfl, ?_⟩
  intro uIn hu x Cbg hCbg Cext hCext CBD hCBD CI hCI CS₁ hCS₁ CS₂ hCS₂
  let Bρ := Cext * x^(c^2 + 2 - 2 * η)
  let A := CBD * (x^(-(1 : ℝ) - 2 * η) + x^(-(2 : ℝ) - 2 * η))
  let CE := A + Cbg * Bρ + Cbg
  let C₁ := CI + CS₁ + CS₂ + CE
  let C₀ := |phiCenterLog c uIn| + (Cbg * x) * C₁
  have hx : 0 < x := abs_pos.mpr hu.2.ne
  have hBρ : 0 ≤ Bρ := mul_nonneg hCext.le (Real.rpow_nonneg hx.le _)
  have hA : 0 ≤ A := mul_nonneg hCBD.le
    (add_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _))
  have hCE : 0 < CE := add_pos_of_nonneg_of_pos (add_nonneg hA
    (mul_nonneg hCbg.le hBρ)) hCbg
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hCEleC₁ : CE ≤ C₁ := by dsimp only [C₁]; linarith
  have hC₀ : 0 ≤ C₀ := add_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg hCbg.le hx.le) hC₁.le)
  refine ⟨C₁ + C₀, add_pos_of_pos_of_nonneg hC₁ hC₀, ?_⟩
  intro V₀ hV₀ VSharp hVSharp Ωb rb φb DB hb _ hbV J f hf hf0 hfBound hrbBound
    hrb0 hMargin εI _ εS₁ _ εS₂ _ εE _ B εMargin εCone ε hε t T VCut a₀
    _ _ _ _ K XL _ _ dev _ I R Jε fε _ _ hfε hfε0 F ρI ρS ρE JI JS₁ JS₂ JE
    hρI hρS hρE hρTop RE hRE hRadius hI hS₁ hS₂ hPaired
  have hε1 : ε ≤ 1 :=
    (hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hεMargin : ε < εMargin :=
    hε.2.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hSeg : ∀ V ∈ Icc 0 V₀, (uIn,V) ∈ DB := by
    intro V hV
    exact ⟨le_rfl, hu.2, (b0Vchart_neg (n := n) hu.2).le.trans hV.1, hV.2⟩
  have hMono := (RrChainB.rr63F_sourceRadialImage
    (hb.2.2.2.1.of_le (by norm_num)) hSeg hbV).1.monotoneOn
  have hVSharp₀ : VSharp ∈ Icc 0 V₀ := ⟨hVSharp.1.le, hVSharp.2.le⟩
  have hJpos : 0 < rb (uIn, V₀) :=
    (hrb0.trans_le (hMono ⟨le_rfl, hV₀.1.le⟩ hVSharp₀ hVSharp.1.le)).trans hMargin
  -- Both members of every exterior pair lie in the fixed background interval.
  have hMarginError : Bρ * ε < rb (uIn, V₀) - rb (uIn, VSharp) := by
    have hDen : 0 < 2 * (Bρ + 1) := by positivity
    have h := (lt_div_iff₀ hDen).mp (show
      ε < (rb (uIn, V₀) - rb (uIn, VSharp)) / (2 * (Bρ + 1)) from hεMargin)
    calc
      Bρ * ε ≤ 2 * (Bρ + 1) * ε :=
        mul_le_mul_of_nonneg_right (by linarith) hε.1.le
      _ < _ := by rwa [mul_comm]
  have hImage : RE '' Icc 0 VSharp = JE := hRE.image_eq
  have hRadii V (hV : V ∈ Icc 0 VSharp) : rb (uIn, V) ∈ J ∧ RE V ∈ J := by
    have hV' : V ∈ Icc 0 V₀ := ⟨hV.1, hV.2.trans hVSharp.2.le⟩
    have hbgLower := hMono ⟨le_rfl, hV₀.1.le⟩ hV' hV.1
    have hbgUpper := hMono hV' hVSharp₀ hV.2
    have hεLower := (hRE.mapsTo hV).1
    have hShift : RE V - rb (uIn,V) ≤ Bρ * ε :=
      (le_abs_self _).trans (hRadius V hV)
    exact ⟨⟨hrb0.le.trans hbgLower, hbgUpper.trans hMargin.le⟩,
      ⟨(hρI.trans (hρS.trans hρE)).le.trans hεLower,
        by linarith only [hbgUpper, hMarginError, hShift]⟩⟩
  have hTopJ : R (K VCut) ∈ J := by
    have hTop : R (K VCut) ∈ JE := ⟨hρTop.le, le_rfl⟩
    obtain ⟨V, hV, hREv⟩ := hRE.surjOn hTop
    exact hREv ▸ (hRadii V hV).2
  have hTop : 0 < R (K VCut) := hρI.trans (hρS.trans (hρE.trans hρTop))
  have hFull : Jε ⊆ J := fun _ hρ => ⟨hρ.1, hρ.2.trans hTopJ.2⟩
  have hExt : JE ⊆ Jε := fun _ hρ => ⟨(hρI.trans (hρS.trans hρE)).le.trans hρ.1, hρ.2⟩
  have hPairedUniform : ∀ V ∈ Icc 0 VSharp, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      |iteratedDerivWithin j fε JE (RE V) -
        (1 - ε)^1 * iteratedDerivWithin j f J (rb (uIn,V))| ≤ A * ε := by
    intro V hV j hj hj₂
    rw [pow_one]
    have h := hPaired V hV j ⟨hj, hj₂⟩
    have hWeight : CBD * x^(-(j : ℝ) - 2 * η) ≤ A := by
      have hjCases : j = 1 ∨ j = 2 := by omega
      apply mul_le_mul_of_nonneg_left _ hCBD.le
      rcases hjCases with rfl | rfl
      · simpa only [Nat.cast_one] using
          le_add_of_nonneg_right (Real.rpow_nonneg (x := x) hx.le (-(2 : ℝ) - 2 * η))
      · simpa only [Nat.cast_ofNat] using
          le_add_of_nonneg_left (Real.rpow_nonneg (x := x) hx.le (-(1 : ℝ) - 2 * η))
    exact h.trans (by
      rw [mul_right_comm CBD ε]
      exact mul_le_mul_of_nonneg_right hWeight hε.1.le)
  have hExtDeriv : ∀ ρ ∈ JE, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      |iteratedDerivWithin j fε JE ρ - iteratedDerivWithin j f J ρ| ≤ CE * ε := by
    intro ρ hρ
    exact BnChainE.bnasmEqr hJpos hε.1.le hε1 (Or.inr rfl)
      hf hPairedUniform hRadius hRadii hfBound ρ (hImage.symm ▸ hρ)
  have hExtFirst : ∀ ρ ∈ JE, |derivWithin fε JE ρ - derivWithin f J ρ| ≤ CE * ε := by
    intro ρ hρ
    simpa only [iteratedDerivWithin_one] using hExtDeriv ρ hρ 1 le_rfl (by decide)
  -- Restricting the derivative to each nondegenerate piece preserves its values at the seams.
  have hPiece {a b M : ℝ} (hab : a < b) (hsub : Icc a b ⊆ Jε) (hM : M ≤ C₁)
      (hd : ∀ ρ ∈ Icc a b, |derivWithin fε (Icc a b) ρ - derivWithin f J ρ| ≤ M * ε)
      (ρ : ℝ) (hρ : ρ ∈ Icc a b) :
      |derivWithin fε Jε ρ - derivWithin f J ρ| ≤ C₁ * ε := by
    rw [← derivWithin_subset hsub (uniqueDiffOn_Icc hab ρ hρ)
      (hfε.differentiableOn (by norm_num) ρ (hsub hρ))]
    exact (hd ρ hρ).trans (mul_le_mul_of_nonneg_right hM hε.1.le)
  have hGlobal : ∀ ρ ∈ Jε, |derivWithin fε Jε ρ - derivWithin f J ρ| ≤ C₁ * ε := by
    intro ρ hρ
    rcases le_or_gt ρ ρI with h | h
    · exact hPiece hρI (Icc_subset_Icc le_rfl (hρS.trans (hρE.trans hρTop)).le)
        (by dsimp only [C₁]; linarith) hI ρ ⟨hρ.1, h⟩
    rcases le_or_gt ρ ρS with h' | h'
    · exact hPiece hρS (Icc_subset_Icc hρI.le (hρE.trans hρTop).le)
        (by dsimp only [C₁]; linarith) hS₁ ρ ⟨h.le, h'⟩
    rcases le_or_gt ρ ρE with h'' | h''
    · exact hPiece hρE (Icc_subset_Icc (hρI.trans hρS).le hρTop.le)
        (by dsimp only [C₁]; linarith) hS₂ ρ ⟨h'.le, h''⟩
    · exact hPiece hρTop hExt hCEleC₁ hExtFirst ρ ⟨h''.le, hρ.2⟩
  have hGlobal' : ∀ ρ ∈ Jε, |derivWithin fε Jε ρ - derivWithin f Jε ρ| ≤ C₁ * ε := by
    intro ρ hρ
    rw [derivWithin_subset hFull (uniqueDiffOn_Icc hTop ρ hρ)
      (hf.differentiableOn (by norm_num) ρ (hFull hρ))]
    exact hGlobal ρ hρ
  have hZero := BnChainE.bnasmEqr0 hTop.le hε.1.le
    (hfε.of_le (by norm_num)) ((hf.mono hFull).of_le (by norm_num)) hfε0 hf0 hGlobal'
  refine ⟨hExt.trans hFull, ?_⟩
  intro ρ hρ j hj
  by_cases hj₀ : j = 0
  · subst j
    simp only [iteratedDerivWithin_zero]
    calc
      _ ≤ ε * (|phiCenterLog c uIn| + R (K VCut) * C₁) := hZero ρ (hExt hρ)
      _ ≤ ε * C₀ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (hTopJ.2.trans hrbBound) hC₁.le)) hε.1.le
      _ ≤ (C₁ + C₀) * ε := by
        rw [mul_comm ε C₀]
        exact mul_le_mul_of_nonneg_right (by linarith) hε.1.le
  · exact (hExtDeriv ρ hρ j (by omega) hj).trans
      (mul_le_mul_of_nonneg_right (hCEleC₁.trans (le_add_of_nonneg_right hC₀)) hε.1.le)

end CriticalCollapse.Cond
