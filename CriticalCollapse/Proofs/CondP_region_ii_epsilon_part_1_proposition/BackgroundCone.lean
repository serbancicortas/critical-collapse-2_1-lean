module

public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.B0ChainB.SourceExports
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility
public import CriticalCollapse.Proofs.RiiOwnerA.SmoothSource
public import CriticalCollapse.Proofs.RiiEps.BackgroundNode
public import CriticalCollapse.Proofs.RiiEps.RadialChart
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.PhiCenterLog

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem GammaCe LocRi191
open scoped ContDiff

set_option autoImplicit false

/-- Centre normalization controls the negative half of the incoming cone
for the actual background fields, with a compact scalar-slope bound
through the seam. -/
theorem firstStrip_backgroundNegativeCone {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V₀ : ℝ} (hΛ : Λ < 0) (hu : uIn < 0) (hV₀ : 0 < V₀)
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hSolution : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb)
    (hCenter : HasCenterData (b0D uIn) (phiCenterLog (b0c n))
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n)) :
    ∃ B > 0, ∀ v ∈ Icc (uIn / 2) 0,
      |uIn| / 4 ≤ rb (uIn, b0Vchart n v) ∧
      rb (uIn, b0Vchart n v) ≤ rb (uIn, 0) ∧
      (v < 0 → 0 < partialV (b0P n uIn V₀) rb (uIn, b0Vchart n v)) ∧
      |partialV (b0P n uIn V₀) φb (uIn, b0Vchart n v)| ≤ B := by
  obtain ⟨hPaper, hSlope⟩ := B0ChainB.paperChart_solutionAndPartialV hn hu hV₀ hSolution
  have hMono := b0Mono hΛ (hPaper.2.2.2.1.of_le (by norm_num))
    hPaper.2.2.2.2.2.1 (fun p hp => (hPaper.2.2.2.2.2.2 p hp).2.1)
    (fun u hu => (hCenter.1 (u,u) ⟨hu.1,le_rfl,hu.2⟩).2.mpr rfl)
    (fun u hu => (hCenter.2 (u,u) ⟨hu.1,le_rfl,hu.2⟩ rfl).1)
  have hRadius := RiiEps.background_physical_radius_range_of_smooth (by omega : 1 ≤ n)
    hu hV₀.le hSolution (hPaper.2.2.2.1.of_le (by norm_num))
    (fun p hp => (hMono p hp).2)
  have hn₁ : 1 ≤ n := by omega
  have hChart0 : b0Vchart n 0 = 0 := by
    unfold b0Vchart
    rw [abs_zero, Real.zero_rpow (chartExp_pos hn₁).ne', neg_zero]
  have hMap : MapsTo (fun v : ℝ => (uIn, b0Vchart n v)) (Icc (uIn/2) 0)
      (b0P n uIn V₀) := by
    intro v hv
    rcases hv.2.lt_or_eq with hvNeg | rfl
    · exact ⟨le_rfl, hu, (b0Vchart_le_iff hn₁ hu hvNeg).2 (by linarith [hv.1]),
        (b0Vchart_neg hvNeg).le.trans hV₀.le⟩
    · refine ⟨le_rfl, hu, ?_, ?_⟩
      · change b0Vchart n uIn ≤ b0Vchart n 0
        rw [hChart0]
        exact (b0Vchart_neg hu).le
      · change b0Vchart n 0 ≤ V₀
        rw [hChart0]
        exact hV₀.le
  have hScalar : ContinuousOn (partialV (b0P n uIn V₀) φb) (b0P n uIn V₀) :=
    (DoubleNull.contDiffOn_partialV (n := 2) hSolution.2.2.2.2.1 hSolution.2.1).continuousOn
  have hChart : Continuous (b0Vchart n) :=
    (continuous_abs.rpow_const (fun _ => Or.inr (chartExp_pos hn₁).le)).neg
  have hBound := isCompact_Icc.exists_bound_of_continuousOn
    (hScalar.comp (continuous_const.prodMk hChart).continuousOn hMap)
  obtain ⟨B, hB⟩ := hBound
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro v hv
  refine ⟨(hRadius v hv).1, (hRadius v hv).2, ?_, ?_⟩
  · intro hvNeg
    have hp : (uIn, v) ∈ b0D uIn := ⟨le_rfl, by linarith [hv.1], hvNeg⟩
    have hDenom : 0 < 2 * (n : ℝ) * |b0VGamma n v| ^ (2 * (n : ℝ) - 1) :=
      mul_pos (by have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
                  positivity)
        (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg (n := n) hvNeg).ne) _)
    have h := ((hMono (uIn, v) hp).2.1).trans_lt' (by norm_num : (0:ℝ) < 1/2)
    rw [hSlope (uIn, v) hp] at h
    exact (div_pos_iff_of_pos_right hDenom).mp h
  · exact (by simpa only [Function.comp_apply, Real.norm_eq_abs] using hB v hv :
      |partialV (b0P n uIn V₀) φb (uIn, b0Vchart n v)| ≤ B).trans
        (by linarith [le_abs_self B])

/-- The prescribed centre data identify the negative incoming trace with
the constructed background. Its strictly positive radius slope at the seam
therefore transfers to the supplied solution and persists on an exterior
interval whose width can depend on that solution. -/
theorem firstStrip_backgroundExteriorPrefix {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∃ W ∈ Ioc 0 V₀, ∀ V ∈ Icc 0 W, 0 < partialV (b0P n uIn V₀) rb (uIn,V) := by
  obtain ⟨UE, W₀, hUE, hW₀, hExt⟩ := B0ChainB.b0Extpos_source n hn Λ hΛ
  obtain ⟨US, hUS, hSource⟩ := RiiOwnerA.riiSm n hn Λ hΛ
  let U := min UE US
  refine ⟨U, lt_min hUE hUS, ?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hSol hCenter
  have huE : |uIn| ≤ UE := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans (min_le_left UE US)
  have huS : uIn ∈ Ico (-US) 0 := ⟨(neg_le_neg (min_le_right UE US)).trans hu.1, hu.2⟩
  obtain ⟨Ω, r, φ, hCanonical, hExtPos⟩ := hExt uIn W₀ huE hu.2 hW₀ le_rfl
  obtain ⟨hPaper, hCenterCanonical⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hW₀ hCanonical
  have hPaperSupplied := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hSol).1
  obtain ⟨_, Ωs, rs, φs, _, _, _, _, hUnique⟩ :=
    hSource (b0c n) (b0c_sq_eq n hn) uIn huS
  have hrCanonical := (hUnique _ _ _ (hPaper 2 le_rfl) hCenterCanonical).2.1
  have hrSupplied := (hUnique _ _ _ (gtContU_solution_two hPaperSupplied) hCenter).2.1
  let I := Icc (b0VGamma n uIn) 0
  have ha : b0VGamma n uIn < 0 := b0Vchart_neg hu.2
  have hMap {b : ℝ} (hb : 0 < b) : MapsTo (fun V : ℝ => (uIn,V)) I (b0P n uIn b) :=
    fun _ hV => ⟨le_rfl,hu.2,hV.1,hV.2.trans hb.le⟩
  have hNegEq : EqOn (fun V => rb (uIn,V)) (fun V => r (uIn,V))
      (Ico (b0VGamma n uIn) 0) := by
    intro V hV
    have him : (uIn,V) ∈ toUV n '' b0D uIn := by
      rw [toUV_image_b0D (by omega : 1 ≤ n)]
      exact ⟨le_rfl, hu.2, hV.1, hV.2⟩
    obtain ⟨p,hp,heq⟩ := him
    change rb (uIn,V) = r (uIn,V)
    rw [← heq]
    exact (hrSupplied hp).symm.trans (hrCanonical hp)
  have hEq : EqOn (fun V => rb (uIn,V)) (fun V => r (uIn,V)) I :=
    hNegEq.of_subset_closure
      (hSol.2.2.2.1.continuousOn.comp (by fun_prop) (hMap hV₀))
      (hCanonical.1.2.2.2.1.continuousOn.comp (by fun_prop) (hMap hW₀))
      Ico_subset_Icc_self (closure_Ico ha.ne).ge
  have hZero : (0 : ℝ) ∈ I := ⟨ha.le,le_rfl⟩
  have hBgSlope := trace_hasDerivWithinAt (fun V hV => hMap hV₀ hV)
    (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hMap hV₀ hZero))
  have hCanonicalSlope := trace_hasDerivWithinAt (fun V hV => hMap hW₀ hV)
    (hCanonical.1.2.2.2.1.differentiableOn (by norm_num) _ (hMap hW₀ hZero))
  have hSlope := (uniqueDiffOn_Icc ha 0 hZero).eq_deriv _ hBgSlope
    (hCanonicalSlope.congr_of_mem hEq hZero)
  have hExtSub : regionExt uIn W₀ ⊆ b0P n uIn W₀ :=
    fun _ hp => ⟨hp.1, hp.2.1, (b0Vchart_neg hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  have hUniqueExt : UniqueDiffOn ℝ (regionExt uIn W₀) := by
    have hProd : regionExt uIn W₀ = Ico uIn 0 ×ˢ Icc 0 W₀ := by
      ext p
      simp only [regionExt, mem_ofPred_eq, mem_prod, mem_Ico, mem_Icc]
      tauto
    rw [hProd]
    exact (uniqueDiffOn_Ico uIn 0).prod (uniqueDiffOn_Icc hW₀)
  have hPoint : (uIn,(0:ℝ)) ∈ regionExt uIn W₀ := ⟨le_rfl, hu.2, le_rfl, hW₀.le⟩
  have hRestrict := Model2.partialV_subset hExtSub hUniqueExt hPoint
    (hCanonical.1.2.2.2.1.differentiableOn (by norm_num) _ (hExtSub hPoint))
  have hPositive : 0 < partialV (b0P n uIn V₀) rb (uIn,0) := by
    rw [hSlope, ← hRestrict]
    exact (hExtPos _ hPoint).2.trans_le (hExtPos _ hPoint).1
  let slope := fun V => partialV (b0P n uIn V₀) rb (uIn,V)
  have hSlopeC : ContinuousOn slope (Icc 0 V₀) :=
    (DoubleNull.contDiffOn_partialV (n := 3) hSol.2.2.2.1 hSol.2.1).continuousOn.comp
      (by fun_prop) (fun V hV => ⟨le_rfl,hu.2,ha.le.trans hV.1,hV.2⟩)
  obtain ⟨δ, hδ, hClose⟩ := Metric.continuousWithinAt_iff.mp
    (hSlopeC 0 ⟨le_rfl,hV₀.le⟩) (slope 0) hPositive
  let W := min V₀ (δ/2)
  refine ⟨W, ⟨lt_min hV₀ (half_pos hδ),min_le_left _ _⟩, ?_⟩
  intro V hV
  have hvDist : dist V 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hV.1]
    exact (hV.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hNear := hClose ⟨hV.1,hV.2.trans (min_le_left _ _)⟩ hvDist
  rw [Real.dist_eq] at hNear
  change 0 < slope V
  linarith only [(abs_lt.mp hNear).1]

/-- A positive exterior slope on the actual incoming cone supplies the
closed radial jets and the radius margin needed by the convergence interface. -/
theorem firstStrip_backgroundConeData_of_exteriorSlope {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V₀ : ℝ} (hΛ : Λ < 0) (hu : uIn < 0) (hV₀ : 0 < V₀)
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hSolution : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb)
    (hCenter : HasCenterData (b0D uIn) (phiCenterLog (b0c n))
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n))
    (hExterior : ∀ V ∈ Icc 0 V₀, 0 < partialV (b0P n uIn V₀) rb (uIn,V)) :
    let J := Icc 0 (rb (uIn,V₀))
    let f := RiiEps.backgroundConeData n uIn V₀ rb φb
    let r₀ := rb (uIn,0)
    ∃ B > 0, ∃ d > 0,
      ContDiffOn ℝ 3 f J ∧
      (∀ i : ℕ, i ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin i f J ρ| ≤ B) ∧
      (∀ i : ℕ, i ≤ 3 →
        iteratedDerivWithin i f (Icc 0 r₀) r₀ = iteratedDerivWithin i f J r₀ ∧
        iteratedDerivWithin i f (Icc r₀ (rb (uIn,V₀))) r₀ = iteratedDerivWithin i f J r₀) ∧
      (∀ v ∈ Icc (uIn/2) 0,
        d ≤ rb (uIn,b0Vchart n v) ∧ rb (uIn,b0Vchart n v) ≤ rb (uIn,V₀)-d) ∧
      (∀ v ∈ Icc (uIn/2) 0,
        0 < partialV (b0P n uIn V₀) rb (uIn,b0Vchart n v) ∧
        |partialV (b0P n uIn V₀) φb (uIn,b0Vchart n v)| ≤ B) := by
  intro J f r₀
  let a := b0VGamma n uIn
  let I := Icc a V₀
  let R := fun V => rb (uIn,V)
  let G := fun V => φb (uIn,V)
  have ha : a < 0 := b0Vchart_neg hu
  have hab := ha.trans hV₀
  have hChart0 : b0Vchart n 0 = 0 := by
    unfold b0Vchart
    rw [abs_zero, Real.zero_rpow (chartExp_pos (by omega : 1 ≤ n)).ne', neg_zero]
  have hMap : MapsTo (fun V : ℝ => (uIn,V)) I (b0P n uIn V₀) := fun _ hV =>
    ⟨le_rfl, hu, hV.1, hV.2⟩
  have hR : ContDiffOn ℝ 3 R I :=
    (hSolution.2.2.2.1.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ (4 : ℕ))).comp
      (by fun_prop) hMap
  have hG : ContDiffOn ℝ 3 G I := hSolution.2.2.2.2.1.comp (by fun_prop) hMap
  have hCenterR : R a = 0 := (hCenter.1 (uIn,uIn) ⟨le_rfl,le_rfl,hu⟩).2.mpr rfl
  obtain ⟨hPaper, hSlope⟩ := B0ChainB.paperChart_solutionAndPartialV hn hu hV₀ hSolution
  have hMono := b0Mono hΛ (hPaper.2.2.2.1.of_le (by norm_num))
    hPaper.2.2.2.2.2.1 (fun p hp => (hPaper.2.2.2.2.2.2 p hp).2.1)
    (fun u hu => (hCenter.1 (u,u) ⟨hu.1,le_rfl,hu.2⟩).2.mpr rfl)
    (fun u hu => (hCenter.2 (u,u) ⟨hu.1,le_rfl,hu.2⟩ rfl).1)
  have hPos (V : ℝ) (hV : V ∈ I) : 0 < partialV (b0P n uIn V₀) rb (uIn,V) := by
    rcases lt_or_ge V 0 with hNeg | hNonneg
    · let v := b0vOfV n V
      have hv : v < 0 :=
        neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hNeg.ne) _)
      have hInv : b0Vchart n v = V := b0Vchart_b0vOfV (by omega) hNeg
      have hp : (uIn,v) ∈ b0D uIn := ⟨le_rfl,
        (b0Vchart_le_iff (by omega) hu hv).1 (hInv.symm ▸ hV.1), hv⟩
      have hDenom : 0 < 2 * (n : ℝ) * |b0VGamma n v| ^ (2 * (n : ℝ) - 1) :=
        mul_pos (by have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
                    positivity)
          (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg (n := n) hv).ne) _)
      have h := ((hMono (uIn,v) hp).2.1).trans_lt' (by norm_num : (0:ℝ) < 1/2)
      rw [hSlope (uIn,v) hp] at h
      simpa only [toUV, hInv] using (div_pos_iff_of_pos_right hDenom).mp h
    · exact hExterior V ⟨hNonneg,hV.2⟩
  have hDeriv (V : ℝ) (hV : V ∈ I) : HasDerivWithinAt R
      (partialV (b0P n uIn V₀) rb (uIn,V)) I V :=
    B0.hasDerivWithinAt_vslice (hSolution.2.2.2.1.differentiableOn (by norm_num) _ (hMap hV)) hMap
  have hIncreasing : StrictMonoOn R I :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a V₀) hR.continuousOn
      (fun V hV => (hDeriv V (interior_subset hV)).mono interior_subset)
      (fun V hV => hPos V (interior_subset hV))
  have hSeam : R 0 < R V₀ := hIncreasing ⟨ha.le,hV₀.le⟩ ⟨hab.le,le_rfl⟩ hV₀
  have hSeamPos : 0 < r₀ := by
    simpa only [hCenterR] using hIncreasing ⟨le_rfl,hab.le⟩ ⟨ha.le,hV₀.le⟩ ha
  have hRend : 0 < R V₀ := hSeamPos.trans hSeam
  have hScaled := RiiEps.radial_compact_chart (R := fun V => 2 * R V) (F := G) hab
    (contDiffOn_const.mul hR) hG (fun V hV => by
      rw [((hDeriv V hV).const_mul 2).derivWithin (uniqueDiffOn_Icc hab V hV)]
      exact mul_pos (by norm_num) (hPos V hV))
  have hToScaled : MapsTo (fun ρ : ℝ => 2 * ρ) J (Icc (2 * R a) (2 * R V₀)) := by
    intro ρ hρ
    rw [hCenterR, mul_zero]
    exact ⟨mul_nonneg (by norm_num) hρ.1, mul_le_mul_of_nonneg_left hρ.2 (by norm_num)⟩
  have hSmooth : ContDiffOn ℝ 3 f J := hScaled.2.2.2.1.comp (by fun_prop) hToScaled
  obtain ⟨C, hC, hJets⟩ := RiiEps.background_jet_bound hRend hSmooth
  obtain ⟨B, hB, hNegative⟩ := firstStrip_backgroundNegativeCone hn hΛ hu hV₀ hSolution hCenter
  let d := min (|uIn|/4) (R V₀ - r₀)
  have hd : 0 < d := lt_min (div_pos (abs_pos.mpr hu.ne) (by norm_num)) (sub_pos.mpr hSeam)
  refine ⟨B+C, by positivity, d, hd, hSmooth, ?_,
    RiiEps.adjacent_radial_jets hSeamPos hSeam hSmooth, ?_, ?_⟩
  · intro i hi ρ hρ
    exact (hJets i hi ρ hρ).trans (by linarith)
  · intro v hv
    exact ⟨(min_le_left _ _).trans (hNegative v hv).1,
      by linarith only [(hNegative v hv).2.1, min_le_right (|uIn|/4) (R V₀-r₀)]⟩
  · intro v hv
    refine ⟨?_, (hNegative v hv).2.2.2.trans (by linarith)⟩
    rcases hv.2.lt_or_eq with hNeg | rfl
    · exact (hNegative v hv).2.2.1 hNeg
    · rw [hChart0]
      exact hExterior 0 ⟨le_rfl,hV₀.le⟩

end CriticalCollapse.Cond
