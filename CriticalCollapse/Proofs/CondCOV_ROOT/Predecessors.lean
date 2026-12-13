module

public import CriticalCollapse.Proofs.Skel.COV_CUTm
public import CriticalCollapse.Proofs.Skel.COV_EPS
public import CriticalCollapse.Proofs.Skel.COV_ROOT_exist_maximal
import CriticalCollapse.Proofs.GammaCe.GammaFormula
import CriticalCollapse.Proofs.Model2.DiffeoOf
import CriticalCollapse.Proofs.BnChainB.RadialInterval
import CriticalCollapse.Proofs.Bpx292.Existence

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function B0 B0x287 BnChainA BnChainB BnChainC Elem Geom P66ExtA

set_option autoImplicit false

private theorem weighted_radius_error {x C ε A a b : ℝ}
    (hx : 0 < x) (hC : 0 < C) (hε : ε ≤ A * x ^ b / C) :
    C * ε * x ^ (a - b) ≤ A * x ^ a := by
  calc
    C * ε * x ^ (a - b) = (ε * C) * x ^ (a - b) := by ring
    _ ≤ (A * x ^ b) * x ^ (a - b) :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ hC).mp hε) (Real.rpow_nonneg hx.le _)
    _ = A * x ^ a := by
      rw [mul_assoc, ← Real.rpow_add hx, show b + (a - b) = a by ring]

/-- The radial chart and the two margins follow from the comparisons on the
cone quantified by the audited cutoff interface (COVERING §5). -/
theorem COV_ROOT_cutoff_interface : Skel.COV_CUTm := by
  unfold Skel.COV_CUTm
  intro n hn Λ hΛ c q κ η hη CE hCE Cd hCd Cc hCc κ₁
    uIn₀ huIn₀ V₀ hV₀ V₆ hV₆ Ωb rb φb hBg VSharp VFlat u₁ hu₁ rIn μ ε₂ ε₃
    hrIn hLower εFam hεFam K Ω r φ T cut X D hFamily hExterior hCzero
    ε hε R I J ξ Wc W₀
  have hκ : 0 < κ := by
    dsimp [κ, kappaLN]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  have hCEpos : 0 < CE := zero_lt_one.trans_le hCE
  have hκ₁ : 0 < κ₁ := by dsimp only [κ₁]; positivity
  have hSharp : 0 < VSharp := lt_min (by positivity) hV₆.1
  have hSharpV₀ : VSharp ≤ V₀ := (min_le_right _ _).trans hV₆.2
  have hFlat : 0 < VFlat := by dsimp only [VFlat]; positivity
  have hFlatSharp : VFlat < VSharp := by dsimp only [VFlat]; linarith
  have hFlatV₀ : VFlat < V₀ := hFlatSharp.trans_le hSharpV₀
  have hFlatMem : VFlat ∈ Icc 0 V₀ := ⟨hFlat.le, hFlatV₀.le⟩
  have hx : 0 < |u₁| := abs_pos.mpr hu₁.2.ne
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  let slope := (κ / 4) * |u₁| ^ (q + 2)
  have hSlope : 0 < slope := by dsimp only [slope]; positivity
  have hBgLine (v : ℝ) (hv : v ∈ Icc 0 V₀) : (u₁, v) ∈ regionExt u₁ V₀ :=
    ⟨le_rfl, hu₁.2, hv⟩
  have hExt : regionExt u₁ V₀ ⊆ b0P n uIn₀ V₀ := fun p hp =>
    ⟨hu₁.1.le.trans hp.1, hp.2.1,
      (b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  have hrb : ContDiffOn ℝ 4 rb (regionExt u₁ V₀) := hBg.2.2.2.1.mono hExt
  have hTrace : ContDiffOn ℝ 1 (fun v => rb (u₁, v)) (Icc 0 V₀) :=
    (hrb.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) hBgLine
  have hTraceLower (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      slope ≤ derivWithin (fun w => rb (u₁, w)) (Icc 0 V₀) v := by
    rw [(GammaCe.trace_hasDerivWithinAt hBgLine
      (hrb.differentiableOn (by norm_num) _ (hBgLine v hv))).derivWithin
        (uniqueDiffOn_Icc hV₀ v hv)]
    exact hLower _ (hBgLine v hv)
  have hGap := bn10_background_gap hV₀ hTrace hTraceLower
    hFlatMem ⟨hSharp.le, hSharpV₀⟩ hFlatSharp.le
  have hGapBg := bn10_background_gap hV₀ hTrace hTraceLower
    hFlatMem ⟨hV₀.le, le_rfl⟩ hFlatV₀.le
  have hGapZero := bn10_background_gap hV₀ hTrace hTraceLower
    ⟨le_rfl, hV₀.le⟩ hFlatMem hFlat.le
  have hHalfGap : 2 * μ = slope * (VSharp - VFlat) := by
    dsimp only [μ, slope, VFlat]
    ring
  have hSharpGap : 2 * μ ≤ rb (u₁, VSharp) - rIn := hHalfGap.le.trans hGap
  have hBgRoom : 2 * μ ≤ rb (u₁, V₀) - rIn :=
    hHalfGap.le.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right hSharpV₀ VFlat)
      hSlope.le).trans hGapBg)
  obtain ⟨hWidth, hStart, hSeam, hCut, hSol, hZero, hPos⟩ := hFamily ε hε
  have hEnd : u₁ < X ε := hStart.trans (hSeam.trans hCut)
  have hLine (v : ℝ) (hv : v ∈ I) : (u₁, v) ∈ D ε :=
    ⟨le_rfl, hStart.le, hv.1, hv.2⟩
  have hR : ContDiffOn ℝ 4 R I :=
    hSol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hLine
  have hφ : ContDiffOn ℝ 3 (fun v => φ ε (u₁, v)) I :=
    hSol.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hLine
  have hRpos (v : ℝ) (hv : v ∈ I) : 0 < derivWithin R I v := by
    rw [(GammaCe.trace_hasDerivWithinAt hLine
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hLine v hv))).derivWithin
        (uniqueDiffOn_Icc hEnd v hv)]
    exact hPos v hv
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    ⟨u₁, ⟨le_rfl, hEnd.le⟩, X ε, ⟨hEnd.le, le_rfl⟩, hEnd.ne⟩ hR (by norm_num) hRpos
  have hImage : R '' I = J := by
    dsimp only [I, J]
    rw [hR.continuousOn.image_Icc_of_monotoneOn hEnd.le hd.strictMonoOn.monotoneOn]
    change Icc (r ε (u₁, u₁)) (R (X ε)) = Icc 0 (R (X ε))
    rw [hZero]
  rw [hImage] at hd
  have hMargin (he₂ : ε ≤ ε₂) : rIn + μ ≤ R (X ε) := by
    have he₂' : ε ≤ (κ / 16 * VSharp) * |u₁| ^ (2 * η) / Cd := by
      convert he₂ using 1
      dsimp only [ε₂]
      field_simp [hCd.ne']
    have hErr : Cd * ε * |u₁| ^ (q + 2 - 2 * η) ≤ μ :=
      weighted_radius_error hx hCd he₂'
    have hSide := (abs_le.mp (hExterior ε hε VSharp ⟨hSharp.le, le_rfl⟩)).1
    change -(Cd * ε * |u₁| ^ (q + 2 - 2 * η)) ≤ R (X ε) - rb (u₁, VSharp) at hSide
    linarith only [hErr, hSide, hSharpGap]
  refine ⟨hLine _ ⟨hEnd.le, le_rfl⟩, hWidth, hExterior ε hε, hμ, hSharpGap, hMargin,
    ?_, hBgRoom, ?_, hR, hd.strictMonoOn, ?_, hd.contDiffOn_inv,
    ⟨hd.leftInvOn, hd.rightInvOn⟩, ?_⟩
  · simpa only [slope, mul_right_comm (κ / 4)] using hGapBg
  · intro he₃
    have he₃' : ε ≤ (κ / 8 * VFlat) * |u₁| ^ η / Cc := by
      convert he₃ using 1
      dsimp only [ε₃]
      field_simp [hCc.ne']
    have hErr := weighted_radius_error (a := q + 2) hx hCc he₃'
    have hSide := (abs_le.mp (hCzero ε hε)).2
    have hInner : 0 < (κ / 8) * VFlat * |u₁| ^ (q + 2) := by positivity
    have hZeroGap : 2 * ((κ / 8) * VFlat * |u₁| ^ (q + 2)) ≤ rIn - rb (u₁, 0) := by
      calc
        _ = slope * (VFlat - 0) := by dsimp only [slope]; ring
        _ ≤ _ := hGapZero
    have hLeft : u₁ ∈ I := ⟨le_rfl, hEnd.le⟩
    have hStartMem : uEps ε ∈ I := ⟨hStart.le, hSeam.le.trans hCut.le⟩
    have hSeamMem : K ε 0 ∈ I := ⟨(hStart.trans hSeam).le, hCut.le⟩
    have hStartR := hd.strictMonoOn hLeft hStartMem hStart
    have hSeamR := hd.strictMonoOn hStartMem hSeamMem hSeam
    change R u₁ = 0 at hZero
    rw [hZero] at hStartR
    change 0 < 2 * R (uEps ε) ∧ 2 * R (uEps ε) < 2 * R (K ε 0) ∧
      2 * r ε (u₁, K ε 0) < 2 * rIn
    exact ⟨by linarith only [hStartR], by linarith only [hSeamR],
      by linarith only [hErr, hSide, hInner, hZeroGap]⟩
  · exact ⟨hd.mapsTo, hd.strictMonoOn.injOn,
      fun ρ hρ => ⟨ξ ρ, hd.mapsTo_inv hρ, hd.rightInvOn hρ⟩⟩
  · intro he₂
    have hReach := hMargin he₂
    have hSub : Icc 0 rIn ⊆ J := Icc_subset_Icc le_rfl (by linarith only [hReach, hμ])
    have hMaps : MapsTo ξ (Icc 0 rIn) I := hd.mapsTo_inv.mono_left hSub
    refine ⟨Icc_subset_Icc le_rfl hReach, hMaps, ?_, ?_⟩
    · change rIn ∈ interior (Icc 0 (R (X ε)))
      rw [interior_Icc]
      exact ⟨hrIn, by linarith only [hReach, hμ]⟩
    · change ContDiffOn ℝ 3 ((fun v => φ ε (u₁, v)) ∘ ξ) (Icc 0 rIn)
      exact hφ.comp ((hd.contDiffOn_inv.of_le (by norm_num)).mono hSub) hMaps

/-- The common threshold and the three datum identities for a supplied chart. -/
theorem COV_ROOT_epsilon_interface : Skel.COV_EPS := by
  unfold Skel.COV_EPS
  intro n hn Λ hΛ c κ η hη CE hCE CI Cd Cc εMG hCI hCd hCc hMG
    uIn₀ huIn₀ V₀ hV₀ V₆ hV₆ Ωbg rbg φbg hBg κ₁ VSharp VFlat r₀
    rIn hrIn u₁ hu₁ hradius ρStar ε₂ ε₃ hc UF εF εStar hStar
    extra hextra K r φ e T X ξ hInverse d φ₀ dataFamily
  have hκ : 0 < κ := by
    dsimp [κ, kappaLN]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  have hCEpos : 0 < CE := zero_lt_one.trans_le hCE
  have hκ₁ : 0 < κ₁ := by dsimp only [κ₁]; positivity
  have hSharp : 0 < VSharp := lt_min (by positivity) hV₆.1
  have hFlat : 0 < VFlat := by dsimp only [VFlat]; positivity
  have hUF : 0 < UF ∧ UF < 1 :=
    CovRootB.covEps_r1fThreshold hΛ (hc.2 hc.1).1 (hc.2 hc.1).2
  have hu : -1 < u₁ := huIn₀.1.trans hu₁.1
  have hThresholds : 0 < Elem.eps1 u₁ ∧ 0 < ε₂ ∧ 0 < ε₃ ∧ 0 < εF :=
    CovRootB.covEps_thresholds hu hu₁.2 hUF.1 hUF.2 hκ hSharp hFlat hCd hCc
  obtain ⟨h₁, h₂, h₃, hF⟩ := hThresholds
  obtain ⟨he, heHalf, he₁, he₂, he₃, heStar, heMG, heF, heExtra⟩ :=
    bnDef_threshold h₁ h₂ h₃ hStar hMG hF hextra
  refine ⟨he, heHalf, he₁, he₂, he₃, heStar, heMG, heF, heExtra, ?_, ?_, ?_⟩
  · intro lam hlam ρ _
    change (if lam < 0 then d (-lam) ρ else BpTheta2.family φ₀ ρStar lam ρ) = _
    exact ite_eq_left hlam.2
  · funext ρ
    simp [dataFamily, CovRootB.family, BpTheta2.family]
  · intro lam hlam
    funext ρ
    exact ite_eq_right (not_lt.mpr hlam)

/-- The common family inherits maximal existence from its three branches. -/
theorem COV_ROOT_maximal_interface : Skel.COV_ROOT_exist_maximal := by
  intro n hn Λ hΛ c η hη κ C CI Cd Cc εMG hCI hCd hCc hεMG
    uIn₀ huIn₀ V₀ hV₀ Ωbg rbg φbg hbg CE κ₁ V₆ VSharp VFlat r₀
    rIn hrIn u₁ hu₁ hCut ρStar hρStar ε₂ ε₃ hc UF εF εStar hεStar extra hExtra
    K r φ e T X ξ hInverse d φ₀ family vStar hZero hNeg hPos lam hLam
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · exact (hNeg lam ⟨hLam.1, hneg⟩).1
  · have hDatum : family 0 = φ₀ := by
      funext ρ
      simp [family, CovRootB.family, BpTheta2.family]
    rw [hDatum]
    exact ⟨_, _, _, _, hZero⟩
  · have hRadius : vStar / 2 = ρStar := by
      dsimp [vStar, gaugeF, ρStar]
      ring
    have hDatum : family lam = Bpx292.phiLam φ₀ vStar lam := by
      funext ρ
      simp only [family, CovRootB.family, ite_eq_right hpos.not_gt, BpTheta2.family,
        Bpx292.phiLam, hRadius]
    rw [hDatum]
    obtain ⟨D, Ω, R, ψ, hmax, _⟩ :=
      Bpx292.bpExistLam_maximal_of_development (hPos lam ⟨hpos, hLam.2⟩)
    exact ⟨D, Ω, R, ψ, hmax⟩

end CriticalCollapse.Cond
