module

public import CriticalCollapse.Proofs.Skel.BN_05d
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior
public import CriticalCollapse.Proofs.Skel.RIIE1_E

@[expose] public section

namespace CriticalCollapse.Cond

open Set NCData

set_option autoImplicit false

private theorem radial_jet_on_subinterval {H a b ρ : ℝ} {f : ℝ → ℝ} {j : ℕ}
    (hH : 0 < H) (hab : a < b) (hSub : Icc a b ⊆ Icc 0 H)
    (hReg : ContDiffOn ℝ 3 f (Icc 0 H)) (hj : j ≤ 3) (hρ : ρ ∈ Icc a b) :
    iteratedDerivWithin j f (Icc a b) ρ = iteratedDerivWithin j f (Icc 0 H) ρ := by
  have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_subset hSub (uniqueDiffOn_Icc hab)
    (uniqueDiffOn_Icc hH) (hReg.of_le hj') hρ]

set_option linter.unusedVariables false in
/-- Assemble the radial bounds supplied on the fixed cone. The `BN_05d` premises
give the first-strip radial bound and the exterior radius error on this same
cone. The seam transfer uses whole-cone radial `C³` regularity and strictly
ordered radial endpoints for every epsilon in the target's cutoff. The
exported theorem takes both registered predecessor parameters. -/
theorem BN_05d_of_skel
    (h_P_exterior_region_epsilon_proposition_c1_differences_exterior :
      Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior)
    (h_RIIE1_E : Skel.RIIE1_E) : Skel.BN_05d := by
  unfold Skel.BN_05d
  intro n hn Λ hΛ c η hη
  refine ⟨1, zero_lt_one, le_rfl, ?_⟩
  intro uIn huIn x Cbg hCbg CI hCI CS₁ hCS₁ CS₂ hCS₂ CE hCE Cext hCext c₀ hc₀
  have hx : 0 < x := abs_pos.mpr huIn.2.ne
  have hx₁ : x ≤ 1 := by
    dsimp [x]
    rw [abs_of_neg huIn.2]
    exact neg_le.mp huIn.1
  let M := CI + CS₁ + CS₂ * (x ^ (-3 : ℝ) + x ^ (-20 : ℝ)) + CE * x ^ (-3 : ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  let Rmax := Cbg * x
  let M₀ := |phiCenterLog c uIn|
  let C := M₀ + (Rmax + 1) * M
  refine ⟨C, by dsimp [C, M₀, Rmax]; positivity, ?_⟩
  intro V₀ hV₀ VSharp hSharp Ωb rb φb DB hBg hBgCenter hBgSlope hBgCap hGap
    εI hεI εS₁ hεS₁ εS₂ hεS₂ εE hεE B εMargin εCone ε hε
    t T VCut a₀ hu ht hCut hTCut K XL hK hKIncr dev I R Jε fε hDom hSlope
    hBij hReg hCenter F ρI ρS ρE JI JS₁ JS₂ JE h0I hIS hSE hEX
    RE hRE hRadius Wε hW hI hS₁ hS₂ hE
  have hε₁ : ε < 1 := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεMargin : ε < εMargin :=
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hB : 0 ≤ B := mul_nonneg hCext.le (Real.rpow_nonneg hx.le _)
  have hMargin := (lt_div_iff₀ (show 0 < 2 * (B + 1) by positivity)).mp hεMargin
  have hCap : R (K VCut) ≤ Rmax := by
    have hErr : |R (K VCut) - rb (uIn, VSharp)| ≤ B * ε :=
      hRadius VSharp ⟨hSharp.1.le, le_rfl⟩
    have hErr' := (le_abs_self (R (K VCut) - rb (uIn, VSharp))).trans hErr
    have hεB := mul_nonneg hε.1.le hB
    change R (K VCut) ≤ Cbg * x
    nlinarith [hBgCap]
  have hEnd : 0 < R (K VCut) := h0I.trans (hIS.trans (hSE.trans hEX))
  have hPower {j : ℕ} (hj : j ≤ 3) : x ^ (-(j : ℝ)) ≤ x ^ (-3 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_ge hx hx₁
    exact neg_le_neg (by exact_mod_cast hj)
  have hRoot : |Wε| ^ (1 / 2 : ℝ) ≤ 1 := by
    simpa using Real.rpow_le_rpow (abs_nonneg Wε) hW (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hDecay : |Wε| ^ (1 / 2 : ℝ) * x ^ (-20 : ℝ) ≤ x ^ (-20 : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hRoot (Real.rpow_nonneg hx.le _)
  have hS₂size (j : ℕ) (hj : j ∈ Icc (1 : ℕ) 3) (ρ : ℝ) (hρ : ρ ∈ JS₂) :
      |iteratedDerivWithin j fε JS₂ ρ| ≤ CS₂ * (x ^ (-3 : ℝ) + x ^ (-20 : ℝ)) :=
    (hS₂ j hj ρ hρ).trans (mul_le_mul_of_nonneg_left (add_le_add (hPower hj.2) hDecay) hCS₂.le)
  have hEsize (j : ℕ) (hj : j ∈ Icc (1 : ℕ) 3) (ρ : ℝ) (hρ : ρ ∈ JE) :
      |iteratedDerivWithin j fε JE ρ| ≤ CE * x ^ (-3 : ℝ) :=
    (hE j hj ρ hρ).trans (mul_le_mul_of_nonneg_left (hPower hj.2) hCE.le)
  have hM₁ : CI ≤ M ∧ CS₁ ≤ M ∧
      CS₂ * (x ^ (-3 : ℝ) + x ^ (-20 : ℝ)) ≤ M ∧ CE * x ^ (-3 : ℝ) ≤ M := by
    have hStrip : 0 ≤ CS₂ * (x ^ (-3 : ℝ) + x ^ (-20 : ℝ)) := by positivity
    have hExterior : 0 ≤ CE * x ^ (-3 : ℝ) := by positivity
    dsimp [M]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hCover : JI ∪ JS₁ ∪ JS₂ ∪ JE = Jε := by
    dsimp [JI, JS₁, JS₂, JE, Jε]
    rw [Icc_union_Icc_eq_Icc h0I.le hIS.le,
      Icc_union_Icc_eq_Icc (h0I.trans hIS).le hSE.le,
      Icc_union_Icc_eq_Icc (h0I.trans (hIS.trans hSE)).le hEX.le]
  have hPositive (j : ℕ) (hj : j ∈ Icc (1 : ℕ) 3) (ρ : ℝ) (hρ : ρ ∈ Jε) :
      |iteratedDerivWithin j fε Jε ρ| ≤ M := by
    have hTransfer {a b : ℝ} (hab : a < b) (hSub : Icc a b ⊆ Jε)
        (hMem : ρ ∈ Icc a b) := radial_jet_on_subinterval hEnd hab hSub hReg hj.2 hMem
    rw [← hCover] at hρ
    rcases hρ with ((hρ | hρ) | hρ) | hρ
    · rw [← hTransfer h0I (Icc_subset_Icc le_rfl (hIS.trans (hSE.trans hEX)).le) hρ]
      exact (hI j hj ρ hρ).trans hM₁.1
    · rw [← hTransfer hIS (Icc_subset_Icc h0I.le (hSE.trans hEX).le) hρ]
      exact (hS₁ j hj ρ hρ).trans hM₁.2.1
    · rw [← hTransfer hSE (Icc_subset_Icc (h0I.trans hIS).le hEX.le) hρ]
      exact (hS₂size j hj ρ hρ).trans hM₁.2.2.1
    · rw [← hTransfer hEX (Icc_subset_Icc (h0I.trans (hIS.trans hSE)).le le_rfl) hρ]
      exact (hEsize j hj ρ hρ).trans hM₁.2.2.2
  intro j hj ρ hρ
  by_cases hj₀ : j = 0
  · subst j
    rw [iteratedDerivWithin_zero]
    have hDeriv (s : ℝ) (hs : s ∈ Jε) : ‖derivWithin fε Jε s‖ ≤ M := by
      simpa only [iteratedDerivWithin_one, Real.norm_eq_abs] using
        hPositive 1 (by decide : 1 ∈ Icc (1 : ℕ) 3) s hs
    have hDiff := Convex.norm_image_sub_le_of_norm_derivWithin_le
      (hReg.differentiableOn (by norm_num)) hDeriv (convex_Icc 0 (R (K VCut)))
      (left_mem_Icc.mpr hEnd.le) hρ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hρ.1] at hDiff
    have hCenterBound : |fε 0| ≤ M₀ := by
      rw [hCenter, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε₁.le)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hε.1])
    calc
      |fε ρ| ≤ |fε ρ - fε 0| + |fε 0| := by
        simpa only [sub_add_cancel] using abs_add_le (fε ρ - fε 0) (fε 0)
      _ ≤ M * ρ + M₀ := add_le_add hDiff hCenterBound
      _ ≤ C := by
        have hρcap := hρ.2.trans hCap
        dsimp [C]
        nlinarith [mul_le_mul_of_nonneg_left hρcap hM.le]
  · have hRmax : 0 ≤ Rmax := mul_nonneg hCbg.le hx.le
    exact (hPositive j ⟨by omega, hj⟩ ρ hρ).trans
      (by dsimp [C]; nlinarith [abs_nonneg (phiCenterLog c uIn), mul_nonneg hRmax hM.le])

end CriticalCollapse.Cond
