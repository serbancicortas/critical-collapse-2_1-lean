module

public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition
public import CriticalCollapse.Proofs.CovRootA.PaperSolution
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry
public import CriticalCollapse.Proofs.Phia285.TraceExport

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem

set_option autoImplicit false

/-- The owner background gives the centre normalization used by the prescribed
mixed development. The outgoing slope is transferred from the paper chart,
and the incoming slope follows by differentiating the vanishing centre trace. -/
theorem regionIIEpsilonPart2_backgroundCentre {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V₀ : ℝ} (huIn : uIn < 0) (hV₀ : 0 < V₀)
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb)
    (hCentre : HasCenterData (b0D uIn) (phiCenterLog (b0c n))
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n)) :
    ∀ u ∈ Ico uIn 0,
      rb (u, b0VGamma n u) = 0 ∧
      hawkingMass Λ (b0P n uIn V₀) Ωb rb (u, b0VGamma n u) = 0 ∧
      φb (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
      partialV (b0P n uIn V₀) rb (u, b0VGamma n u) /
        (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2 := by
  let P := b0P n uIn V₀
  let Γ := fun u : ℝ => (u, b0VGamma n u)
  have hMaps : MapsTo Γ (Ico uIn 0) P := fun u hu =>
    ⟨hu.1, hu.2, le_rfl, (b0Vchart_neg hu.2).le.trans hV₀.le⟩
  have hZero (u : ℝ) (hu : u ∈ Ico uIn 0) : rb (Γ u) = 0 :=
    (hCentre.1 (u, u) ⟨hu.1, le_rfl, hu.2⟩).2.mpr rfl
  intro u hu
  let J := 2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)
  let g' := deriv (b0VGamma n) u
  obtain ⟨hJ, hChart, hJac⟩ := CovRootA.centreChartJacobian hn hu.2
  have hDiag := hCentre.2 (u, u) ⟨hu.1, le_rfl, hu.2⟩ rfl
  have hSlope := (CovRootA.covPaperChart_solutionAndPartialV hn huIn hV₀ hSol).2
    (u, u) ⟨hu.1, le_rfl, hu.2⟩
  have hV : partialV P rb (Γ u) / J = 1 / 2 := hSlope.symm.trans hDiag.1
  have hLapse : Ωb (Γ u) = J := (div_eq_one_iff_eq hJ.ne').mp hDiag.2.2.2.2.1
  have hTrace : HasDerivWithinAt (fun w => rb (Γ w)) 0 (Ico uIn 0) u :=
    (hasDerivWithinAt_const u (Ico uIn 0) (0 : ℝ)).congr hZero (hZero u hu)
  have hΓ : HasDerivWithinAt Γ ((1 : ℝ), g') (Ico uIn 0) u :=
    (hasDerivWithinAt_id u _).prodMk hChart.hasDerivWithinAt
  have hDiff := hSol.2.2.2.1.differentiableOn (by norm_num) _ (hMaps hu)
  have hComp := hDiff.hasFDerivWithinAt.comp_hasDerivWithinAt u hΓ hMaps
  have hSum := (uniqueDiffOn_Ico uIn 0 u hu).eq_deriv _ hComp hTrace
  have hLinear : fderivWithin ℝ rb P (Γ u) (1, g') =
      partialU P rb (Γ u) + g' * partialV P rb (Γ u) := by
    rw [show ((1 : ℝ), g') = (1, 0) + g' • ((0 : ℝ), 1) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul, partialU, partialV]
  rw [hLinear] at hSum
  have hV' : partialV P rb (Γ u) = J / 2 := by
    linarith only [(div_eq_iff hJ.ne').mp hV]
  have hU' : partialU P rb (Γ u) = -(1 / 2) := by
    rw [hV'] at hSum
    change J * g' = 1 at hJac
    nlinarith only [hSum, hJac]
  refine ⟨hZero u hu, ?_, hDiag.2.1, hV⟩
  change hawkingMass Λ P Ωb rb (Γ u) = 0
  rw [hawkingMass, hZero u hu, hU', hV', hLapse]
  have hJ' : J ≠ 0 := hJ.ne'
  calc
    _ = 1 - J * J⁻¹ := by ring
    _ = 0 := by rw [mul_inv_cancel₀ hJ', sub_self]

/-- Transfer the curve data and the exterior lower bound to the within-domain
derivatives used by the landed strip-two estimates. -/
theorem regionIIEpsilonPart2_backgroundData (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (Cbg : ℝ) (hCbg : 0 < Cbg) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    let c := b0c n
    let Ω := paperLapse n Ωb
    let r := rb ∘ toUV n
    let φ := φb ∘ toUV n
    IsSection3to5Background n c Λ uIn V₀ Cbg Ω r φ Ωb rb φb →
    IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
    (∀ k : ℕ, ContDiffOn ℝ k Ω (b0D uIn) ∧ ContDiffOn ℝ k r (b0D uIn) ∧
      ContDiffOn ℝ k φ (b0D uIn)) ∧
    (∀ u ∈ Ico uIn 0,
      rb (u, b0VGamma n u) = 0 ∧
      hawkingMass Λ (b0P n uIn V₀) Ωb rb (u, b0VGamma n u) = 0 ∧
      φb (u, b0VGamma n u) = -c * Real.log (-u) ∧
      partialV (b0P n uIn V₀) rb (u, b0VGamma n u) /
        (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    HasCurveCData c Λ uIn (CriticalCollapse.regionI c Λ uIn) Cbg Ω r φ ∧
    (∀ p ∈ regionExt uIn V₀,
      kappaLN n c Λ / 4 * |p.1| ^ (c ^ 2 + 2) ≤ partialV (regionExt uIn V₀) rb p ∧
      0 < kappaLN n c Λ / 4 * |p.1| ^ (c ^ 2 + 2)) := by
  let c := b0c n
  let L := Riid288.curveK c Λ
  let δ := 2 - alphaC c
  have hcn := b0c_sq_eq n hn
  obtain ⟨hc4, hc1, _⟩ := Phia285.canonicalParameter_bounds hn hcn
  have hδ : 0 < δ := by dsimp [δ, alphaC]; nlinarith only [hc4, hc1, sq_nonneg (c ^ 2 - 1)]
  have hL := Riid288.curveK_pos c hΛ
  let U₁ := Riabc272.bootstrapThreshold Λ (c ^ 2) L
  let U₂ := (1 / (2 * Cbg)) ^ δ⁻¹
  obtain ⟨U₀, hU₀, hDomain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  have hU₁ := Riabc272.riaBc_threshold_positive hΛ hc4 hc1 hL
  have hU₂ : 0 < U₂ := by dsimp [U₂]; positivity
  let U := min U₀ (min U₁ U₂)
  refine ⟨U, lt_min hU₀ (lt_min hU₁ hU₂), ?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb _ Ω r φ hBg hSol
  have hCut {s : ℝ} (hs : U ≤ s) : uIn ∈ Ico (-s) 0 :=
    ⟨(neg_le_neg hs).trans hu.1, hu.2⟩
  have hDom : CriticalCollapse.regionI c Λ uIn ∪ CriticalCollapse.regionII c Λ uIn =
      b0D uIn := hDomain c hcn uIn (hCut (min_le_left _ _))
  have hu₁ := hCut ((min_le_right U₀ _).trans (min_le_left U₁ U₂))
  have hMemCurve {p : ℝ × ℝ} (hp : p ∈ curveC c Λ uIn) :=
    Riid288.curveC_mem_regionI hΛ hc4 hc1 hu₁ hp
  have hSmall : L * |uIn| ^ (c ^ 2 + 1) < 1 := by
    have h := (hMemCurve (Riid288.mem_curveC_iff_vCurve.mpr
      ⟨⟨le_rfl, hu.2⟩, rfl⟩ : (uIn, vCurve c Λ uIn) ∈ curveC c Λ uIn)).2.1
    exact h.trans_lt (by norm_num)
  have hSub : CriticalCollapse.regionI c Λ uIn ⊆ b0D uIn := hDom ▸ subset_union_left
  have hDiff : UniqueDiffOn ℝ (CriticalCollapse.regionI c Λ uIn) := by
    rw [Ria279.regionI_eq_regionK (sq_pos_of_pos (b0Par_c_pos n hn))]
    exact Riabc272.riaBc_region_uniqueDiff (sq_nonneg _) hL hu.2 hSmall
  unfold IsSection3to5Background at hBg
  dsimp only at hBg
  rw [hDom] at hBg
  obtain ⟨hPaper, hCentre, hCurve, hBar, _, _, _, hExt⟩ := hBg
  refine ⟨fun k => ⟨(hPaper (max 2 k) (le_max_left _ _)).2.2.1.of_le (by exact_mod_cast le_max_right 2 k),
    (hPaper (max 2 k) (le_max_left _ _)).2.2.2.1.of_le
      (by exact_mod_cast (le_max_right 2 k).trans (Nat.le_succ _)),
    (hPaper (max 2 k) (le_max_left _ _)).2.2.2.2.1.of_le (by exact_mod_cast le_max_right 2 k)⟩,
    regionIIEpsilonPart2_backgroundCentre hn hu.2 hV₀ hSol hCentre, ?_, ?_⟩
  · unfold HasCurveCData at hCurve ⊢
    dsimp only at hCurve ⊢
    intro p hp
    have hI := (hMemCurve hp).2.2.2.2.2.2.1
    have hR := (hPaper 2 le_rfl).2.2.2.1.differentiableOn (by norm_num) p (hSub hI)
    have hF := (hPaper 2 le_rfl).2.2.2.2.1.differentiableOn (by norm_num) p (hSub hI)
    rw [Model2.partialU_subset hSub hDiff hI hR,
      Model2.partialV_subset hSub hDiff hI hR,
      Model2.partialU_subset hSub hDiff hI hF,
      Model2.partialV_subset hSub hDiff hI hF]
    exact hCurve p hp
  · intro p hp
    have hExc := hExt p hp
    have hShift : |partialV (regionIIV n c Λ uIn ∪ regionExt uIn V₀) rb p -
        kappaLN n c Λ / 2 * |p.1| ^ (c ^ 2 + 2)| ≤
        Cbg * (|kappaLN n c Λ / 2 * |p.1| ^ (c ^ 2 + 2)| * |p.1| ^ δ) :=
      hExc.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hDeriv := Model2.partialV_subset
      (subset_union_right : regionExt uIn V₀ ⊆ _ ∪ regionExt uIn V₀)
      (CovRootA.uniqueDiffOn_regionExt hV₀) hp
      (hBar.2.2.2.1.differentiableOn (by norm_num) p (Or.inr hp))
    rw [← hDeriv] at hShift
    have hx : |p.1| ≤ U₂ := by
      have hpu := abs_of_neg hp.2.1
      have hi := (hCut ((min_le_right U₀ _).trans (min_le_right U₁ U₂))).1
      rw [hpu]
      linarith only [hp.1, hi]
    have hxPow : |p.1| ^ δ ≤ 1 / (2 * Cbg) := by
      calc
        _ ≤ U₂ ^ δ := Real.rpow_le_rpow (abs_nonneg _) hx hδ.le
        _ = _ := by
          dsimp only [U₂]
          rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / (2 * Cbg)),
            inv_mul_cancel₀ hδ.ne', Real.rpow_one]
    have hκ : 0 < kappaLN n c Λ := by
      unfold kappaLN
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hΛ' := abs_pos.mpr hΛ.ne
      positivity
    let A := kappaLN n c Λ / 2 * |p.1| ^ (c ^ 2 + 2)
    have hA : 0 < A := by
      dsimp only [A]
      exact mul_pos (half_pos hκ) (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)
    change |partialV (regionExt uIn V₀) rb p - A| ≤ Cbg * (|A| * |p.1| ^ δ) at hShift
    have hProd : Cbg * |p.1| ^ δ ≤ 1 / 2 := by
      calc
        _ ≤ Cbg * (1 / (2 * Cbg)) := mul_le_mul_of_nonneg_left hxPow hCbg.le
        _ = _ := by field_simp
    have hBound : |partialV (regionExt uIn V₀) rb p - A| ≤ A / 2 := by
      rw [abs_of_pos hA, mul_left_comm] at hShift
      exact hShift.trans (by linarith [mul_le_mul_of_nonneg_left hProd hA.le])
    constructor
    · calc
        _ = A / 2 := by dsimp only [A]; ring
        _ ≤ _ := by linarith only [(abs_le.mp hBound).1]
    · calc
        _ < A / 2 := half_pos hA
        _ = _ := by dsimp only [A]; ring

end CriticalCollapse.Cond
