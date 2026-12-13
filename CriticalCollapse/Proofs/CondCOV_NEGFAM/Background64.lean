module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.IncomingData
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.RestrictedBackground
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenCarriers
import CriticalCollapse.Proofs.CovRootA.JetRestriction
import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry
import CriticalCollapse.Proofs.Rii283.UniformCurveData

@[expose] public section
namespace CriticalCollapse.Cond

open Set Elem B0 B0x287 DoubleNull FrontierBP

private theorem section3to5_on_given_cone (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ A > (0:ℝ), ∃ U > (0:ℝ), ∀ κ C CI : ℝ,
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ V₀ > (0:ℝ), ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ C CI uIn V₀ Ω r φ →
    IsSection3to5Background n (b0c n) Λ uIn V₀ (max A C)
      (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) Ω r φ := by
  obtain ⟨UD,hUD,domain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨UA,hUA,A,hA,curve⟩ := COV_NEGFAM_curve_data_domains n hn Λ hΛ
  refine ⟨A,hA,min UD UA,lt_min hUD hUA,?_⟩
  intro κ C CI uIn hu V₀ hV Ω r φ bg
  have hDom := domain _ (b0c_sq_eq n hn) uIn ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  change regionI (b0c n) Λ uIn ∪ CriticalCollapse.regionII (b0c n) Λ uIn = b0D uIn at hDom
  have hCurve := (curve uIn ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
    V₀ hV Ω r φ bg.1).2
  obtain ⟨hPaper,hCentre⟩ := NonColl.nonCollapsingDataDefinition_smoothPaperBackground
    hn hΛ hu.2 hV bg.1
  have hκ := NegativeCut.background_coefficient hn hΛ hu.2 hV bg
  subst κ
  obtain ⟨hSol,hMono,hExtPos,hRPos,_,hCI,hC,hTable,hExterior⟩ := bg
  let R := toUV n '' B0.regionII n Λ uIn
  let E := regionExt uIn V₀
  let P := R ∪ E
  have hR : R = regionIIV n (b0c n) Λ uIn :=
    (B0ChainA.hyp51_frozen_chart hn Λ uIn).1
  have hRsub : R ⊆ b0P n uIn V₀ := by
    rintro p ⟨q, hq, rfl⟩
    have hqR := B0ChainA.hyp51_frozen_region hn Λ uIn ▸ hq
    have hqD : q ∈ b0D uIn := hDom ▸ Or.inr hqR
    have hqU := hqD.2.1.trans_lt hqD.2.2
    exact ⟨hqD.1, hqU, (b0Vchart_le_iff (by omega) hqU hqD.2.2).mpr hqD.2.1,
      (b0Vchart_neg hqD.2.2).le.trans hV.le⟩
  have hEsub : E ⊆ b0P n uIn V₀ := fun p hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  have hPsub : P ⊆ b0P n uIn V₀ := union_subset hRsub hEsub
  have hRD : UniqueDiffOn ℝ R := (s1Region_domain hn hΛ).unique
  have hED : UniqueDiffOn ℝ E := CovRootA.uniqueDiffOn_regionExt hV
  have hPD : UniqueDiffOn ℝ P := by
    intro p hp
    rcases hp with hp | hp
    · exact (hRD p hp).mono subset_union_left
    · exact (hED p hp).mono subset_union_right
  have hs := Model2.isDoubleNullSolution_mono hSol.1 hPsub hPD
  have hRadius : ∀ p ∈ P, 0 < r p ∧ 0 < partialV P r p := by
    intro p hp
    rw [Model2.partialV_subset hPsub hPD hp
      (hSol.1.2.2.2.1.differentiableOn (by norm_num) _ (hPsub hp))]
    rcases hp with hp | hp
    · have hU : p.1 < 0 := by obtain ⟨q, hq, rfl⟩ := hp; exact hq.2.1
      have H := hTable.1 p hp
      have hCInv := inv_pos.mpr hCI
      have hPow := Real.rpow_pos_of_pos (abs_pos.mpr hU.ne) (b0c n ^ 2 + 2)
      have hVNonneg := Real.rpow_nonneg (abs_nonneg p.2) (2 * (n : ℝ) - 1)
      have hv := (mul_pos hCInv (add_pos_of_pos_of_nonneg hPow hVNonneg)).trans_le H.2.2.2.2.1
      rw [Model2.partialV_subset hRsub hRD hp
        (hSol.1.2.2.2.1.differentiableOn (by norm_num) _ (hRsub hp))] at hv
      exact ⟨(mul_pos hCInv (abs_pos.mpr hU.ne)).trans_le H.1, hv⟩
    · have h := hExtPos p hp
      have hv := h.2.trans_le h.1
      rw [Model2.partialV_subset hEsub hED hp
        (hSol.1.2.2.2.1.differentiableOn (by norm_num) _ (hEsub hp))] at hv
      have hr := hRPos.2 p hp
      exact ⟨hr.2.2.trans_le (hr.2.1.trans hr.1), hv⟩
  unfold IsSection3to5Background
  dsimp only
  rw [hDom, ← hR]
  refine ⟨hPaper,hCentre,Rii283.hasCurveCData_mono (le_max_left A C) hCurve,hs,?_,
    fun p hp => (by norm_num : (0:ℝ) < 1/2).trans_le (hMono p hp).2.1,hRadius,?_⟩
  · intro p hp
    have hJ := (CovRootA.centreChartJacobian hn hp.2.2.2).1
    refine ⟨rfl, rfl, ?_⟩
    change Ω (toUV n p) = _ * (Ω (toUV n p) / _)
    exact (mul_div_cancel₀ (Ω (toUV n p)) hJ.ne').symm
  · intro p hp
    obtain ⟨hφl, hφu, hφul, hφuu, hφv, hφm, hr0, hru0, hrv0, hrv, hru, hrm,
      hΩl, hΩu, hΩu', hLv, hLm⟩ := hExterior p hp
    let L : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
    have hLog : ContDiffOn ℝ 3 L P :=
      hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
    have ⟨hMixφ, hMixR, hMixL⟩ := CovRootA.mixedJetRegularity hs
      (fun p hp => (hRadius p hp).1.ne')
    have he : E ⊆ P := subset_union_right
    have pure_eq {f : ℝ × ℝ → ℝ} (j : ℕ) (hf : ContDiffOn ℝ j f P) :
        ((partialV E)^[j] f) p = ((partialV P)^[j] f) p :=
      CovRootA.iteratePartialV_subset he hPD hED j hf hp
    have mixed_eq {f : ℝ × ℝ → ℝ} (j : ℕ) (hf : ContDiffOn ℝ 2 f P)
        (hm : ContDiffOn ℝ j (partialU P (partialV P f)) P) :
        ((partialV E)^[j] (partialU E (partialV E f))) p =
          ((partialV P)^[j] (partialU P (partialV P f))) p :=
      CovRootA.mixedIteratePartialV_subset he hPD hED j hf hm hp
    have u_eq {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f P) :
        partialU E f p = partialU P f p :=
      Model2.partialU_subset he hED hp (hf.differentiableOn (by norm_num) _ (he hp))
    have widen {x w : ℝ} (h : x ≤ C * w) (hw : 0 ≤ w) : x ≤ max A C * w :=
      h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)
    have lower {x w : ℝ} (h : C⁻¹ * w ≤ x) (hw : 0 ≤ w) : (max A C)⁻¹ * w ≤ x :=
      (mul_le_mul_of_nonneg_right (inv_anti₀ hC (le_max_right _ _)) hw).trans h
    have hF := hs.2.2.2.2.1
    have hrad := hs.2.2.2.1
    have hO := hs.2.2.1
    have hα : b0alpha n = alphaC (b0c n) := rfl
    have hExp : (b0c n) ^ 2 + 1 + 1 = (b0c n) ^ 2 + 2 := by ring
    have hru' : partialU E r p = partialU P r p := u_eq (hrad.of_le (by norm_num))
    have hrv' : partialV E r p = partialV P r p := pure_eq 1 (hrad.of_le (by norm_num))
    have hφ1 := hφv 1 (by decide) (by decide)
    have hφ2 := hφv 2 (by decide) (by decide)
    have hφ3 := hφv 3 (by decide) (by decide)
    have hφm1 := hφm 1 (by decide) (by decide)
    have hφm2 := hφm 2 (by decide) (by decide)
    have hφm3 := hφm 3 (by decide) (by decide)
    have hr1 := hrv 1 (by decide)
    have hr2 := hrv 2 (by decide)
    have hr3 := hrv 3 (by decide)
    have hr4 := hrv 4 (by decide)
    have hrVal := hrv 0 (by decide)
    have hrm1 := hrm 1 (by decide) (by decide)
    have hrm2 := hrm 2 (by decide) (by decide)
    have hrm3 := hrm 3 (by decide) (by decide)
    have hrm4 := hrm 4 (by decide) (by decide)
    have hL1 := hLv 1 (by decide) (by decide)
    have hL2 := hLv 2 (by decide) (by decide)
    have hL3 := hLv 3 (by decide) (by decide)
    have hLm1 := hLm 1 (by decide) (by decide)
    have hLm2 := hLm 2 (by decide) (by decide)
    have hLm3 := hLm 3 (by decide) (by decide)
    rw [pure_eq 1 (hF.of_le (by norm_num))] at hφ1
    rw [pure_eq 2 (hF.of_le (by norm_num))] at hφ2
    rw [pure_eq 3 hF] at hφ3
    rw [show 1 - 1 = (0 : ℕ) from rfl, mixed_eq 0 (hF.of_le (by norm_num))
      (hMixφ.of_le (by norm_num))] at hφm1
    rw [show 2 - 1 = (1 : ℕ) from rfl, mixed_eq 1 (hF.of_le (by norm_num))
      (hMixφ.of_le (by norm_num))] at hφm2
    rw [show 3 - 1 = (2 : ℕ) from rfl, mixed_eq 2 (hF.of_le (by norm_num)) hMixφ] at hφm3
    rw [pure_eq 1 (hrad.of_le (by norm_num))] at hr1
    rw [pure_eq 2 (hrad.of_le (by norm_num))] at hr2
    rw [pure_eq 3 (hrad.of_le (by norm_num))] at hr3
    rw [pure_eq 4 hrad] at hr4
    rw [show 1 - 1 = (0 : ℕ) from rfl, mixed_eq 0 (hrad.of_le (by norm_num))
      (hMixR.of_le (by norm_num))] at hrm1
    rw [show 2 - 1 = (1 : ℕ) from rfl, mixed_eq 1 (hrad.of_le (by norm_num))
      (hMixR.of_le (by norm_num))] at hrm2
    rw [show 3 - 1 = (2 : ℕ) from rfl, mixed_eq 2 (hrad.of_le (by norm_num))
      (hMixR.of_le (by norm_num))] at hrm3
    rw [show 4 - 1 = (3 : ℕ) from rfl, mixed_eq 3 (hrad.of_le (by norm_num)) hMixR] at hrm4
    change _ ≤ _ at hL1 hL2 hL3 hLm1 hLm2 hLm3
    rw [pure_eq 1 (hLog.of_le (by norm_num))] at hL1
    rw [pure_eq 2 (hLog.of_le (by norm_num))] at hL2
    rw [pure_eq 3 hLog] at hL3
    rw [show 1 - 1 = (0 : ℕ) from rfl, mixed_eq 0 (hLog.of_le (by norm_num))
      (hMixL.of_le (by norm_num))] at hLm1
    rw [show 2 - 1 = (1 : ℕ) from rfl, mixed_eq 1 (hLog.of_le (by norm_num))
      (hMixL.of_le (by norm_num))] at hLm2
    rw [show 3 - 1 = (2 : ℕ) from rfl, mixed_eq 2 (hLog.of_le (by norm_num)) hMixL] at hLm3
    rw [hru'] at hru0 hru
    rw [hrv', hα] at hrv0
    rw [u_eq (hF.of_le (by norm_num))] at hφul hφuu
    rw [u_eq (hO.of_le (by norm_num))] at hΩu'
    norm_num [Function.iterate_succ_apply', Real.rpow_one, hExp] at hφ1 hφ2 hφ3 hφm1 hφm2 hφm3
    norm_num [Function.iterate_succ_apply', Real.rpow_one, hExp] at hrVal hr1 hr2 hr3 hr4 hrm1 hrm2 hrm3 hrm4
    norm_num [Function.iterate_succ_apply', Real.rpow_one, hExp] at hL1 hL2 hL3 hLm1 hLm2 hLm3
    have hExpMixed : (b0c n) ^ 2 + 1 - 1 = (b0c n) ^ 2 := add_sub_cancel_right _ _
    rw [← hExpMixed] at hφm1 hLm1
    exact ⟨lower hφl (by positivity), widen hφu (by positivity), lower hφul (by positivity),
      widen hφuu (by positivity), widen hφ1 (by positivity), widen hφ2 (by positivity),
      widen hφ3 (by positivity), widen hφm1 (by positivity), widen hφm2 (by positivity),
      widen hφm3 (by positivity), widen (by simpa only [sub_neg_eq_add, neg_div] using hr0) (by positivity),
      widen hru0 (by positivity), widen hrv0 (by positivity),
      widen hrVal (by positivity), widen hr1 (by positivity), widen hr2 (by positivity),
      widen hr3 (by positivity), widen hr4 (by positivity), hru.trans (le_max_right _ _),
      widen hrm1 (by positivity), widen hrm2 (by positivity), widen hrm3 (by positivity),
      widen hrm4 (by positivity), lower hΩl (by positivity), widen hΩu (by positivity),
      widen hΩu' (by positivity), widen hL1 (by positivity), widen hL2 (by positivity),
      widen hL3 (by positivity), widen hLm1 (by positivity), widen hLm2 (by positivity),
      widen hLm3 (by positivity)⟩

/-- The original standing fields satisfy the Proposition 6.4 background on every
later incoming cone, including the original cone. Both the curve coefficient
and the admissible cone cutoff depend only on `n` and `Λ`. -/
theorem COV_NEGFAM_restricted_section3to5_background
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ A > (0 : ℝ), ∃ U ∈ Ioo (0 : ℝ) 1, ∀ κ CE CI : ℝ,
    ∀ a ∈ Ico (-U) 0, ∀ V₀ > (0 : ℝ), ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ω r φ →
    ∀ u₁ ∈ Ico a 0, IsSection3to5Background n (b0c n) Λ u₁ V₀ (max A CE)
      (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) Ω r φ := by
  obtain ⟨A, hA, U, hU, bridge⟩ := section3to5_on_given_cone n hn Λ hΛ
  obtain ⟨V, hV, restrictBg⟩ := NegativeCut.admissible_cone n hn Λ hΛ
  refine ⟨A, hA, min U V, ⟨lt_min hU hV.1, (min_le_right _ _).trans_lt hV.2⟩, ?_⟩
  intro κ CE CI a ha V₀ hV₀ Ω r φ bg u₁ hu
  have huU : u₁ ∈ Ico (-U) 0 :=
    ⟨((neg_le_neg (min_le_left _ _)).trans ha.1).trans hu.1, hu.2⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hau
  · exact bridge κ CE CI _ huU V₀ hV₀ Ω r φ bg
  · have haV : a ∈ Ico (-V) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans ha.1, ha.2⟩
    exact bridge _ CE CI u₁ huU V₀ hV₀ Ω r φ (restrictBg haV ⟨hau, hu.2⟩ hV₀ bg).2

/-- The background required by Proposition 6.4 in its paper and old-V charts. -/
theorem COV_NEGFAM_section3to5_background (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ κ C CI : ℝ, ∃ Cbg > (0:ℝ), ∃ U > (0:ℝ),
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ V₀ > (0:ℝ), ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ C CI uIn V₀ Ω r φ →
    IsSection3to5Background n (b0c n) Λ uIn V₀ Cbg
      (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) Ω r φ := by
  obtain ⟨A, hA, U, hU, bridge⟩ := COV_NEGFAM_restricted_section3to5_background n hn Λ hΛ
  intro κ C CI
  refine ⟨max A C, hA.trans_le (le_max_left _ _), U, hU.1, ?_⟩
  intro u hu V₀ hV Ω r φ bg
  exact bridge κ C CI u hu V₀ hV Ω r φ bg u ⟨le_rfl, hu.2⟩

end CriticalCollapse.Cond
