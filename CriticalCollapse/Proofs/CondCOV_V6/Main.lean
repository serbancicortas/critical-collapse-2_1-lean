module

public import CriticalCollapse.Proofs.Skel.COV_V6
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition
import CriticalCollapse.Proofs.ExtOwnerD.FrozenOwner
import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
import CriticalCollapse.Proofs.B0.Mono
import CriticalCollapse.Proofs.FrontierCut.RestrictExterior
import CriticalCollapse.Proofs.LocRi191.RegionPast

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem LocRi191

set_option autoImplicit false

/-- The matching curve lies in the restricted paper chart below the shape threshold. -/
private theorem curveC_subset_b0D {n : ℕ} (hn : 4 ≤ n) {Λ a : ℝ} (hΛ : Λ < 0)
    (ha : a < 0) (hsmall : |a| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1)))) :
    CriticalCollapse.curveC (b0c n) Λ a ⊆ b0D a := by
  intro p hp
  obtain ⟨hu, hu0, hv⟩ := hp
  change p.2 = vCurve (b0c n) Λ p.1 at hv
  rw [← B0ChainA.hyp51_frozen_curve hn] at hv
  exact ⟨hu, hv ▸ ((b0Par_P1 n hn hΛ ha).2 hsmall p.1 ⟨hu, hu0⟩).le,
    hv ▸ b0vC_neg n hΛ hu0⟩

private theorem restrictCurveData {n : ℕ} {Λ a b CE : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hab : a ≤ b) (hb : b < 0)
    (hcurve : CriticalCollapse.curveC (b0c n) Λ b ⊆ b0D b)
    (hsol : IsDoubleNullSolution 2 Λ (b0D a) Ω r φ)
    (hdata : HasCurveCData (b0c n) Λ a (b0D a) CE Ω r φ) :
    HasCurveCData (b0c n) Λ b (b0D b) CE Ω r φ := by
  intro p hp
  have hsub : b0D b ⊆ b0D a := fun _ h => ⟨hab.trans h.1, h.2⟩
  have hpB := hcurve hp
  have hpA := hsub hpB
  have hdiff := uniqueDiffOn_b0D hb
  have hr := hsol.2.2.2.1.differentiableOn (by norm_num) p hpA
  have hφ := hsol.2.2.2.2.1.differentiableOn (by norm_num) p hpA
  simpa only [Model2.partialU_subset hsub hdiff hpB hr,
    Model2.partialV_subset hsub hdiff hpB hr,
    Model2.partialU_subset hsub hdiff hpB hφ,
    Model2.partialV_subset hsub hdiff hpB hφ] using
    hdata p ⟨hab.trans hp.1, hp.2⟩

/-- COVERING §0. The admissible width is fixed before moving the incoming cone.
Restrict the background on that width and retain the common-strip conclusions
of the exterior perturbation proposition. -/
theorem COV_V6_of_skel
    (h_P_exterior_region_epsilon_proposition : Skel.P_exterior_region_epsilon_proposition) :
    Skel.COV_V6 := by
  intro n hn Λ hΛ c q α κ η hη CE hCE κ₁
  obtain ⟨U, hU, hU1, W, hW, hW1, C, hC, hExterior⟩ :=
    h_P_exterior_region_epsilon_proposition n hn Λ hΛ η hη CE hCE
  have hCE0 : 0 < CE := zero_lt_one.trans_le hCE
  let UCurve := b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1))) / 2
  have hUCurve : 0 < UCurve := by
    exact div_pos (Real.rpow_pos_of_pos (b0K_pos n hΛ) _) (by norm_num)
  obtain ⟨URadius, hURadius, hRadius⟩ :=
    improveA3_small_rpow (2 * CE) (b0c n ^ 2 + 1) (by positivity) (by positivity)
  let U₆ := min U (min UCurve URadius)
  refine ⟨U₆, lt_min hU (lt_min hUCurve hURadius), (min_le_left _ _).trans hU1,
    W, hW, hW1, C, hC, ?_⟩
  intro U₅ W₅ _ _ uIn₀ huIn₀ V₀ hV₀ Ωb rb φb DB₀ hsol hpaper hcenter hcurve hrows V₆ VSharp
  have hV : V₀ ∈ Ioc 0 W := ⟨hV₀.1, hV₀.2.trans (min_le_right _ _)⟩
  have hκ : 0 < κ := by
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hΛ0 : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp only [κ, kappaLN]
    positivity
  have hfactor : (4 : ℝ) ^ (-(q + 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (neg_neg_of_pos (by dsimp only [q]; positivity))
  have hκ₁pos : 0 < κ₁ := mul_pos
    (lt_min zero_lt_one (div_pos hκ (by positivity)))
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hκ₁lt : κ₁ < 1 := calc
    κ₁ ≤ 1 * (4 : ℝ) ^ (-(q + 2)) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by norm_num) _)
    _ < 1 := by rw [one_mul]; exact hfactor
  have hWidth : κ₁ * V₀ / 2 ≤ V₀ := by
    have h := mul_le_mul_of_nonneg_right hκ₁lt.le hV₀.1.le
    linarith only [h, hV₀.1]
  have hSharp : VSharp = κ₁ * V₀ / 2 := min_eq_left hWidth
  have hSharpMem : VSharp ∈ Ioc 0 (min (κ₁ * V₀ / 2) V₀) :=
    ⟨hSharp.symm ▸ div_pos (mul_pos hκ₁pos hV₀.1) (by norm_num), le_rfl⟩
  refine ⟨hSharp, ?_⟩
  intro uIn huIn
  have huBound : |uIn| ≤ min U₅ U₆ := by
    rw [abs_of_neg huIn.2]
    linarith only [huIn₀.1, huIn.1]
  have hu₆ : |uIn| ≤ U₆ := huBound.trans (min_le_right _ _)
  have huExt : uIn ∈ Ico (-U) 0 := by
    have h := hu₆.trans (min_le_left U _)
    rw [abs_of_neg huIn.2] at h
    exact ⟨by linarith only [h], huIn.2⟩
  have huCurve : |uIn| ≤ UCurve := hu₆.trans
    ((min_le_right U _).trans (min_le_left UCurve URadius))
  have hcurveSub := curveC_subset_b0D hn hΛ huIn.2
    (huCurve.trans_lt (by dsimp only [UCurve] at hUCurve ⊢; linarith only [hUCurve]))
  have hPaperSub : b0D uIn ⊆ b0D uIn₀ := fun _ hp => ⟨huIn.1.trans hp.1, hp.2⟩
  have hGlobalSub : b0P n uIn V₀ ⊆ DB₀ := fun _ hp => ⟨huIn.1.trans hp.1, hp.2⟩
  have hBackground := Model2.isDoubleNullSolution_mono hsol hGlobalSub
    (CovRootA.uniqueDiffOn_b0P hn hV₀.1)
  have hPaper (k : ℕ) (hk : 2 ≤ k) :=
    Model2.isDoubleNullSolution_mono (hpaper k hk) hPaperSub (uniqueDiffOn_b0D huIn.2)
  have hCenter := hasCenterData_restrict (hpaper 2 le_rfl) hcenter
    hPaperSub (uniqueDiffOn_b0D huIn.2)
  have hCurve := restrictCurveData huIn.1 huIn.2 hcurveSub (hpaper 2 le_rfl) hcurve
  have hExtSub : regionExt uIn₀ V₀ ⊆ DB₀ := fun _ hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  have hExtSol := Model2.isDoubleNullSolution_mono hsol hExtSub
    (CovRootA.uniqueDiffOn_regionExt hV₀.1)
  have hRadiusNonzero (p : ℝ × ℝ) (hp : p ∈ regionExt uIn₀ V₀) : rb p ≠ 0 := by
    have hp0 : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
    have hpU : |p.1| ≤ min U₅ U₆ := by
      rw [abs_of_neg hp.2.1]
      linarith only [huIn₀.1, hp.1]
    have hpRadius := (hpU.trans (min_le_right _ _)).trans
      ((min_le_right U _).trans (min_le_right UCurve URadius))
    have hSmall := hRadius |p.1| ⟨hp0.le, hpRadius⟩
    have hQuarter : CE * |p.1| ^ (b0c n ^ 2 + 1) ≤ 1 / 4 := by
      nlinarith only [hSmall]
    have hSmallMul := mul_le_mul_of_nonneg_right hQuarter hp0.le
    have hError := (hrows p hp).2.2.2.2.2.2.1
    rw [show b0c n ^ 2 + 2 = (b0c n ^ 2 + 1) + 1 by ring,
      Real.rpow_add hp0, Real.rpow_one, ← mul_assoc] at hError
    have hLower := (abs_le.mp hError).1
    rw [abs_of_neg hp.2.1] at hSmallMul hLower hp0
    exact ne_of_gt (by linarith only [hSmallMul, hLower, hp0] : 0 < rb p)
  have hRestrictedRows := (FrontierCut.covRestrictExterior (n := n) (κ := κ) (C_E := CE)
    (Ωminus := Ωb) (rminus := rb) (φminus := φb) huIn hV₀.1 hRadiusNonzero
    ⟨hExtSol, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hrows⟩).2.2.2.2
  obtain ⟨εStar, hεStar, hεBound, _, _, hPerturb⟩ :=
    hExterior uIn huExt V₀ hV Ωb rb φb hBackground hPaper hCenter hCurve
      hRestrictedRows VSharp hSharpMem
  refine ⟨huBound, hV₀.2, εStar, hεStar, hεBound, ?_⟩
  intro ε hε t T a₀ K J XL hK hJ hKCurve dev hMax hData
  obtain ⟨hIncoming, ht, hT, hSharpPos, hSharpLt, hMargin, hDomain, hSubset,
    hSolution, _hInitial, _hNatural, _hBondi, hEnergy, hPointwise, _⟩ :=
    hPerturb ε hε K J XL hK hJ hKCurve dev hMax hData
  exact ⟨hIncoming, ht, hT, hSharpPos, hSharpLt, hMargin, hDomain, hSubset,
    hSolution, hEnergy, hPointwise⟩

end CriticalCollapse.Cond
