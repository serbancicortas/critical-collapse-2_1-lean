module

public import CriticalCollapse.Proofs.RrChainA.AnomalyLowerWeights

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set GarfExact Ri211 Riabc272 Ria279 Rij276 DoubleNull NCData Rrx294

/-- Graph node RR-F1-H, H-low ( L37–42):
the actual background logarithmic lapse derivative is nonnegative everywhere
and quantitatively positive off Gamma. Constants and the common initial-time
threshold are selected before c, the cone and the fields, using the source
uniform parameter and lapse estimates. -/
theorem rrF1H_backgroundLogLower {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ c uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn < 0 → |uIn| ≤ U →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) (curveCoeffEps c Λ 0) uIn) Ω r φ →
      HasCenterData (regionK (c^2) (curveCoeffEps c Λ 0) uIn) (phiCenterLog c) Ω r φ →
      ∀ p ∈ regionK (c^2) (curveCoeffEps c Λ 0) uIn,
      (1/8 : ℝ)*(p.2-p.1)/(|p.1| *|p.2|) ≤
        partialV (regionK (c^2) (curveCoeffEps c Λ 0) uIn) (fun q => Real.log (Ω q)) p := by
  obtain ⟨C0,hC0,B,hB,U0,hU0,hU01,HB⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨Klo,hKlo,Khi,hKhi,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  let M := max 1 Klo⁻¹
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let U := min U0 (16*B*M)⁻¹
  have hU : 0 < U := lt_min hU0 (inv_pos.mpr (by positivity))
  refine ⟨U,hU,(min_le_left _ _).trans hU01,?_⟩
  intro c uIn hc huIn hcut Ω r φ hs hd p hp
  let K := curveCoeffEps c Λ 0
  let D := regionK (c^2) K uIn
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hpar : (c^2,K) ∈ campaignParameters n Λ := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1/16)
  have H := HB c K uIn hpar huIn (hcut.trans (min_le_left _ _)) Ω r φ hs hd
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hp0 := regionK_subset_D0 hK hp
  have hu : p.1 < 0 := hp.2.1
  have hv : p.2 < 0 := hp0.2
  have hUp : 0 < |p.1| := abs_pos.mpr hu.ne
  have hVp : 0 < |p.2| := abs_pos.mpr hv.ne
  have hUi : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hu,abs_of_neg huIn]
    linarith only [hp.1]
  have hUone : |p.1| ≤ 1 := hUi.trans (hcut.trans ((min_le_left _ _).trans hU01))
  have hsmall : B*M*|p.1| ≤ 1/16 := by
    have hh := hUi.trans (hcut.trans (min_le_right _ _))
    have hmm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 16*B*M by positivity)
    rw [mul_inv_cancel₀ (by positivity : (16*B*M : ℝ) ≠ 0)] at hmm
    linarith only [hmm]
  have hKM : K^(1/2-c^2) ≤ M := by
    by_cases hK1 : 1 ≤ K
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hK1 (by linarith only [hc0])).trans (le_max_left _ _)
    · have hh := Real.rpow_le_rpow_of_exponent_ge hK (lt_of_not_ge hK1).le
        (show -1 ≤ 1/2-c^2 by linarith only [hc1])
      rw [Real.rpow_neg_one] at hh
      exact hh.trans (((inv_le_inv₀ hK hKlo).2
        (HK c 0 hc (by norm_num) (by norm_num)).1).trans (le_max_right _ _))
  have hcurve : K*|p.1|^(c^2+2) ≤ |p.2| := by
    rw [abs_of_neg hv]
    linarith only [hp.2.2.2]
  have hr0 : 0 ≤ r p := (hd.1 p hp).1
  have hrGap : r p ≤ p.2-p.1 := by
    have hh := ((H.2.2.1.1 p hp).1).2.2.2.2.2.1
    linarith only [hh,hp.2.2.1]
  have hw := rrF1H_lapseErrorWeight hUp hUone hVp hK
    (show 3/4 ≤ c^2 by linarith only [hc0]) hc1.le hr0 hB.le hM.le hKM hcurve
  have hratio0 : 0 ≤ r p/(|p.1| *|p.2|) := by positivity
  have hmono := mul_le_mul_of_nonneg_right hsmall hratio0
  have hrr := div_le_div_of_nonneg_right hrGap (show 0 ≤ |p.1| *|p.2| by positivity)
  have herr := (H.2.2.1.2.2.2 p hp).2.2.1
  have herr' : |partialV D (logLapseError Ω c) p| ≤
      (1/16 : ℝ)*(p.2-p.1)/(|p.1| *|p.2|) := by
    have hrr' := mul_le_mul_of_nonneg_left hrr (by norm_num : (0 : ℝ) ≤ 1/16)
    simpa only [mul_div_assoc] using herr.trans (hw.trans (hmono.trans hrr'))
  have hsub : D ⊆ D0 := regionK_subset_D0 hK
  have hG := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hsub hs.2.1
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlogG : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D :=
    hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')
  have he : partialV D (logLapseError Ω c) p =
      partialV D (fun q => Real.log (Ω q)) p-logV c p := by
    rw [show logLapseError Ω c = (fun q => Real.log (Ω q)-Real.log (lapse c q)) from rfl,
      partialV_sub (hs.2.1 p hp) (hlog.differentiableOn (by norm_num) p hp)
        (hlogG.differentiableOn (by norm_num) p hp)]
    have heG : (fun q => Real.log (lapse c q)) = logLapse c := by
      funext q
      exact Real.log_exp _
    rw [heG,Model2.partialV_subset hsub hs.2.1 hp
      ((garfExact_lapse_smooth c).1.differentiableOn (by norm_num) p hp0)]
    exact congrArg (fun z => partialV D (fun q => Real.log (Ω q)) p-z)
      ((garfExact_log_jet c hp0).partials hp0).2
  rw [he] at herr'
  have hlow := rrF1H_garfinkleLogLower (show 3/4 ≤ c^2 by linarith only [hc0]) hp0
  have hh := (abs_le.mp herr').1
  change (1/8 : ℝ)*(p.2-p.1)/(|p.1| *|p.2|) ≤ partialV D (fun q => Real.log (Ω q)) p
  simp only [mul_div_assoc] at hh hlow ⊢
  linarith only [hh,hlow]

end CriticalCollapse.RrChainA
