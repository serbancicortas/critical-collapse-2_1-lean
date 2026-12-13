module

public import CriticalCollapse.Proofs.Skel.BN_05e
public import CriticalCollapse.Proofs.Skel.BN_10
public import CriticalCollapse.Proofs.BnChainA.JacobianChart
public import CriticalCollapse.Proofs.BnChainB.RadialInterval
public import CriticalCollapse.Proofs.CovRootB.Kappa
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.NonColl.LandedExteriorCutoff

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology Function B0 BnChainA BnChainB Elem Geom

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- The covering Jacobian, radius margins, and closed inverse chart for BN-10.
The audited target already takes the exterior radius error from BN-05e as a premise. -/
theorem BN_10_of_skel (h_BN_05e : Skel.BN_05e) : Skel.BN_10 := by
  unfold Skel.BN_10
  intro n hn Λ hΛ CE hCE c q κ κ₁
  have hCEpos : 0 < CE := zero_lt_one.trans_le hCE
  have hκ : 0 < κ := by
    dsimp [κ, kappaLN]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  have hκ₁ : 0 < κ₁ := by
    dsimp only [κ₁]
    positivity
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro uIn huIn V₀ hV₀ V₆ hV₆ Ωbg rbg φbg D Dext c₀ hBg hLower hUpper hr₀
    VSharp VFlat rIn μ C hC ε₂ T cut K X Dε εStar hεStar Ω r φ hFamily hError
  have hExt : Dext ⊆ D := fun p hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  have hΩbg := hBg.2.2.1.mono hExt
  have hrbg := hBg.2.2.2.1.mono hExt
  have hSharp : 0 < VSharp := lt_min (by positivity) hV₆.1
  have hSharpV₀ : VSharp ≤ V₀ := (min_le_right _ _).trans hV₆.2
  have hFlat : 0 < VFlat := by dsimp only [VFlat]; positivity
  have hFlatSharp : VFlat < VSharp := by dsimp only [VFlat]; linarith
  have hFlatMem : VFlat ∈ Icc 0 V₀ := ⟨hFlat.le, hFlatSharp.le.trans hSharpV₀⟩
  let slope := c₀ * |uIn| ^ (q + 2)
  have hSlope : 0 < slope :=
    mul_pos (div_pos hκ (by norm_num)) (Real.rpow_pos_of_pos (abs_pos.mpr huIn.2.ne) _)
  have hBgLine (V : ℝ) (hV : V ∈ Icc 0 V₀) : (uIn, V) ∈ Dext :=
    ⟨le_rfl, huIn.2, hV⟩
  have hTrace : ContDiffOn ℝ 1 (fun V => rbg (uIn, V)) (Icc 0 V₀) :=
    (hrbg.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) hBgLine
  have hTraceLower (V : ℝ) (hV : V ∈ Icc 0 V₀) :
      slope ≤ derivWithin (fun W => rbg (uIn, W)) (Icc 0 V₀) V := by
    rw [(GammaCe.trace_hasDerivWithinAt hBgLine
      (hrbg.differentiableOn (by norm_num) _ (hBgLine V hV))).derivWithin
        (uniqueDiffOn_Icc hV₀ V hV)]
    exact (hLower _ (hBgLine V hV)).1
  have hrIn : 0 < rIn := by
    have hGap := bn10_background_gap hV₀ hTrace hTraceLower ⟨le_rfl, hV₀.le⟩ hFlatMem hFlat.le
    dsimp only [rIn]
    linarith [mul_nonneg hSlope.le (sub_nonneg.mpr hFlat.le)]
  have hμEq : μ = (1 / 2) * slope * (VSharp - VFlat) := by
    dsimp only [μ, slope]
    ring
  have hμ : 0 < μ := by
    rw [hμEq]
    exact mul_pos (mul_pos (by norm_num) hSlope) (sub_pos.mpr hFlatSharp)
  have hε₂ : 0 < ε₂ := div_pos hμ hC
  have hMargin (ε : ℝ) (he : ε ∈ Ioo 0 εStar) (he₂ : ε ≤ ε₂) :
      rIn + μ ≤ r ε (uIn, X ε) := by
    have he₂' : ε ≤ ((1 / 2) * slope * (VSharp - VFlat)) / C := by
      simpa only [ε₂, hμEq] using he₂
    have h := bn10_margin (re := fun _ => r ε (uIn, X ε)) hV₀ hFlat.le hFlatSharp
      hSharpV₀ hSlope hC hTrace hTraceLower he₂' (hError ε he VSharp ⟨hSharp.le, le_rfl⟩)
    simpa only [rIn, hμEq] using h.2.1
  have hBgGap : c₀ * (V₀ - VFlat) * |uIn| ^ (q + 2) ≤ rbg (uIn, V₀) - rIn ∧
      0 < c₀ * (V₀ - VFlat) * |uIn| ^ (q + 2) := by
    rw [mul_right_comm c₀ (V₀ - VFlat)]
    change slope * (V₀ - VFlat) ≤ _ ∧ 0 < slope * (V₀ - VFlat)
    exact ⟨bn10_background_gap hV₀ hTrace hTraceLower hFlatMem ⟨hV₀.le, le_rfl⟩ hFlatMem.2,
      mul_pos hSlope (sub_pos.mpr (hFlatSharp.trans_le hSharpV₀))⟩
  have hEpsLine {ε V : ℝ} (he : ε ∈ Ioo 0 εStar) (hV : V ∈ Icc 0 V₀) :
      (uEps ε, V) ∈ Dext := ⟨(hFamily ε he).1.le, uEps_neg he.1, hV⟩
  have hEpsΩ {ε V : ℝ} (he : ε ∈ Ioo 0 εStar) (hV : V ∈ Icc 0 V₀) :
      0 < Ωbg (uEps ε, V) :=
    hBg.2.2.2.2.2.1 _ (hExt (hEpsLine he hV))
  have hDer (ε : ℝ) (he : ε ∈ Ioo 0 εStar) :=
    bn10i_coordinate_derivative (n := n) hV₀ ⟨(hFamily ε he).1.le, uEps_neg he.1⟩ hΩbg hrbg
      (fun _ hV => hEpsΩ he hV) (fun V hV =>
        (mul_pos (div_pos hκ (by norm_num))
          (Real.rpow_pos_of_pos (abs_pos.mpr (uEps_neg he.1).ne) _)).trans_le
          (hLower (uEps ε, V) (hEpsLine he hV)).1)
  let A := κ / (2 * CE)
  let B := 2 * CE ^ 2
  let base := fun ε V => 2 * |uEps ε| ^ q /
    (Ωbg (uEps ε, V) / partialV Dext rbg (uEps ε, V))
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hBase {ε V : ℝ} (he : ε ∈ Ioo 0 εStar) (hV : V ∈ Icc 0 V₀) :
      A * |uEps ε| ^ (q + 2) ≤ base ε V ∧ base ε V ≤ B * |uEps ε| ^ (q + 2) := by
    have hLo := hLower (uEps ε, V) (hEpsLine he hV)
    have hHi := hUpper (uEps ε, V) (hEpsLine he hV)
    exact bn10i_base_comparison (abs_pos.mpr (uEps_neg he.1).ne) hκ hCEpos
      hHi.1 hLo.2 hLo.1 hHi.2
  have hNear : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 εStar :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨εStar, hεStar.1, Subset.rfl⟩
  have hLim := bn10i_uniform_limit_of_comparison hA hB
    (hNear.mono fun ε he V hV => hBase he hV)
  have hLimit : TendstoUniformlyOn (fun ε V => derivWithin (T ε) (Icc 0 V₀) V)
      (fun _ => (4 : ℝ) ^ (-(q + 2))) (𝓝[>] 0) (Icc 0 V₀) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [hNear, Metric.tendstoUniformlyOn_iff.mp hLim δ hδ] with ε he hDist V hV
    rw [(hDer ε he V hV).2]
    exact hDist V hV
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), hκ₁, hrIn, hμ, hε₂,
    ?_, hLimit, hMargin, hBgGap, ?_⟩
  · intro ε he V hV
    have he₁ := he.2.le.trans hεStar.2
    have hD := hDer ε he V hV
    refine ⟨hD.1, ?_⟩
    rw [hD.2]
    refine ⟨NonColl.bn10_coveringJacobianLower hκ hCEpos he.1 he₁ (hEpsΩ he hV)
      (hLower _ (hEpsLine he hV)).2 (hLower _ (hEpsLine he hV)).1, ?_⟩
    have hPower := (bn10i_power_sandwich hA he.1 (by linarith : ε < 2)
      (hBase he hV).1 (hBase he hV).2).2
    have hExp : 0 ≤ ε * (2 - ε) := mul_nonneg he.1.le (by linarith)
    have hExpOne : ε * (2 - ε) ≤ 1 := by nlinarith [sq_nonneg (ε - 1)]
    have hScale : (2 : ℝ) ^ (-(q + 2) * (2 - ε)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
        have hq : 0 ≤ q := sq_nonneg c
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    calc
      bnTildeJacobian n uIn V₀ Ωbg rbg ε V ≤
          B ^ (ε * (2 - ε)) * (2 : ℝ) ^ (-(q + 2) * (2 - ε)) := hPower
      _ ≤ B ^ (ε * (2 - ε)) := mul_le_of_le_one_right (by positivity) hScale
      _ ≤ max 1 B := (CovRootB.covKappa_unitPower hB hExp hExpOne).2
  · intro ε he R I J ξ
    have heStar : ε ∈ Ioo 0 εStar := ⟨he.1, he.2.trans_le (min_le_right _ _)⟩
    have he₂ := he.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    obtain ⟨hCut, hEnd, hSol, hZero, hPos⟩ := hFamily ε heStar
    have hLine (v : ℝ) (hv : v ∈ I) : (uIn, v) ∈ Dε ε :=
      ⟨le_rfl, hCut.le, hv.1, hv.2⟩
    have hR : ContDiffOn ℝ 4 R I :=
      hSol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hLine
    have hφ : ContDiffOn ℝ 3 (fun v => φ ε (uIn, v)) I :=
      hSol.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hLine
    have hRpos (v : ℝ) (hv : v ∈ I) : 0 < derivWithin R I v := by
      rw [(GammaCe.trace_hasDerivWithinAt hLine
        (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hLine v hv))).derivWithin
          (uniqueDiffOn_Icc hEnd v hv)]
      exact hPos v hv
    obtain ⟨hMono, hBij, hSub, hInvDiff, hInv, _⟩ :=
      bn10_radial_inverse hEnd hrIn hμ hR hφ hRpos hZero (hMargin ε heStar he₂)
    refine ⟨hR, hMono, hBij, hSub, hInvDiff, hInv, ?_, fun _ _ => rfl⟩
    intro ρ hρ
    exact hBij.surjOn.mapsTo_invFunOn (hSub ⟨hρ.1, hρ.2.trans (le_add_of_nonneg_right hμ.le)⟩)

end CriticalCollapse.Cond
