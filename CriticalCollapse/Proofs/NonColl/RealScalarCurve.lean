module

public import CriticalCollapse.Proofs.Rii283.CurveInputs
public import CriticalCollapse.Proofs.Rii283.ScalarComparison

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Rii283

/-- Graph node L94-AUDIT (L1294-CLOSE §3.1, source L.1305–1315):
the real-parameter matching curve lies in Region I and the radius and
its outgoing derivative are positive on the curve. -/
theorem l94Audit_realCurvePositive {c Λ : ℝ} (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      ∀ p ∈ curveC c Λ uIn,
        p ∈ regionI c Λ uIn ∧ 0 < r p ∧ 0 < partialV (regionI c Λ uIn) r p := by
  let q := c ^ 2
  have hqlo : 3 / 4 ≤ q := hc
  have hq1 : q < 1 := hc1
  let K := Riid288.curveK c Λ
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  let β := 2 - q * (q + 1)
  have hβ : 0 < β := by dsimp [β]; nlinarith [mul_pos (by linarith : 0 < 1 - q) (by linarith : 0 < q + 2)]
  obtain ⟨US, hUS, HS⟩ := curve_smallness_cutoff hβ hA hK
  let UB := Riabc272.bootstrapThreshold Λ q K
  have hUB : 0 < UB := Riabc272.riaBc_threshold_positive hΛ hqlo hq1 hK
  refine ⟨min UB US, lt_min hUB hUS, ?_⟩
  intro uIn huIn Ω2 r φ hd p hp
  have hcq : c ^ 2 = q := rfl
  have hα : 2 - alphaC c = β := by simp only [alphaC, hcq, β]
  have hcurveK : Riid288.curveK c Λ = K := rfl
  have hB : uIn ∈ Ico (-Riabc272.bootstrapThreshold Λ (c ^ 2) (Riid288.curveK c Λ)) 0 := by
    rw [hcq, hcurveK]
    exact ⟨by linarith [huIn.1, min_le_left UB US], huIn.2⟩
  have hg := Riid288.curveC_mem_regionI hΛ (by rwa [hcq]) (by rwa [hcq]) hB hp
  obtain ⟨hu, _⟩ := Riid288.mem_curveC_iff_vCurve.mp hp
  have hX : 0 < |p.1| := abs_pos.mpr hu.2.ne
  have huS : -US ≤ p.1 := by linarith [huIn.1, hu.1, min_le_right UB US]
  obtain ⟨hX1, hs, _⟩ := HS p.1 huS hu.2
  have hs' : A * |p.1| ^ (2 - alphaC c) ≤ 1 / 8 := by simpa only [hα] using hs
  have h2 : A * |p.1| ^ (2 : ℕ) ≤ 1 / 8 := by
    have hpw : |p.1| ^ (2 : ℕ) ≤ |p.1| ^ β := by
      rw [← Real.rpow_natCast]
      norm_num only [Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_ge hX hX1 (by dsimp [β]; nlinarith)
    exact (mul_le_mul_of_nonneg_left hpw hA.le).trans hs
  have h3 : A * |p.1| ^ (3 : ℕ) ≤ |p.1| / 8 := by
    have hh := mul_le_mul_of_nonneg_right h2 hX.le
    nlinarith only [hh]
  have hrerr := (hd p hp).2.2.2.2.1
  have hdverr := (hd p hp).2.2.2.2.2.2.1
  have hmid : |p.1| / 4 ≤ (p.2 - p.1) / 2 := by
    have hh := hg.2.2.2.1
    rw [abs_of_neg hg.2.2.2.2.2.1, abs_of_neg hu.2] at hh
    rw [abs_of_neg hu.2]
    linarith only [hh]
  refine ⟨hg.2.2.2.2.2.2.1, ?_, ?_⟩
  · have hh := (abs_le.mp hrerr).1
    nlinarith only [hh, hmid, h3, hX]
  · have hh := (abs_le.mp hdverr).1
    linarith only [hh, hs']

/-- The outgoing derivative comparison on the real matching curve (source L.1439–1441). -/
private theorem realScalarCurveOutgoing {c Λ : ℝ} (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ D E : Set (ℝ × ℝ), ∀ Ω2 r φ F : ℝ × ℝ → ℝ,
      HasCurveCData c Λ uIn D A Ω2 r φ →
      ∀ p ∈ curveC c Λ uIn, 0 ≤ r p →
      partialV E F p = (Real.sqrt (r p) * partialV D φ p / partialV D r p) *
        dvRA c Λ p / Real.sqrt (-p.1 / 2) →
      ∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
        partialV E F p = partialV D φ p * (1 + e) := by
  let q := c ^ 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hqlo : 3 / 4 ≤ q := hc
  have hq1 : q < 1 := hc1
  let β := 2 - q * (q + 1)
  have hβ : 0 < β := by dsimp [β]; nlinarith [mul_pos (by linarith : 0 < 1 - q) (by linarith : 0 < q + 2)]
  let K := Riid288.curveK c Λ
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  let R := 2 * A + K
  let B := 4 * (A + 1 / (2 * (q + 2)))
  let C := R + B + R * B
  have hR : 0 < R := by dsimp [R]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  let U := min 1 ((1 / (4 * A)) ^ (1 / β))
  have hU : 0 < U := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨U, hU, C, hC, ?_⟩
  intro uIn huIn D E Ω2 r φ F hdata p hp hr hF
  have hcsq : c ^ 2 = q := rfl
  have hc0 : 0 < c ^ 2 := hcsq ▸ hq0
  have hα : 2 - alphaC c = β := by simp [alphaC, hcsq, β]
  obtain ⟨hu, hv⟩ := Riid288.mem_curveC_iff_vCurve.mp hp
  have hX : 0 < |p.1| := abs_pos.mpr hu.2.ne
  have hXU : |p.1| ≤ U := by rw [abs_of_neg hu.2]; linarith [huIn.1, hu.1]
  have hX1 : |p.1| ≤ 1 := hXU.trans (min_le_left _ _)
  have ht : 0 ≤ |p.1| ^ β := Real.rpow_nonneg hX.le _
  have ht1 : |p.1| ^ β ≤ 1 := Real.rpow_le_one hX.le hX1 hβ.le
  have hsmall : A * |p.1| ^ β ≤ 1 / 4 := by
    have hpw := Real.rpow_le_rpow hX.le (hXU.trans (min_le_right _ _)) hβ.le
    have he : ((1 / (4 * A)) ^ (1 / β)) ^ β = 1 / (4 * A) := by
      simpa only [one_div] using Real.rpow_inv_rpow (by positivity : (0 : ℝ) ≤ 1 / (4 * A)) hβ.ne'
    rw [he] at hpw
    have := mul_le_mul_of_nonneg_left hpw hA.le
    have hid : A * (1 / (4 * A)) = 1 / 4 := by field_simp
    linarith
  have hd := (hdata p hp).2.2.2.2.2.2.1
  have hd' : |partialV D r p - 1 / 2| ≤ A * |p.1| ^ β := by simpa [hα] using hd
  have hdlo : 1 / 4 ≤ partialV D r p := by
    have hh := (abs_le.mp hd').1
    linarith
  have hvabs : |p.2| = K * |p.1| ^ (q + 2) := by
    rw [hv, Riid288.vCurve_eq hc0, abs_neg, abs_of_nonneg (show 0 ≤ Riid288.curveK c Λ * |p.1| ^ (c ^ 2 + 2) by
      have := Riid288.curveK_pos c hΛ; positivity)]

  have hrad := (hdata p hp).2.2.2.2.1
  have hrad' : |r p - (p.2 + |p.1|) / 2| ≤ A * |p.1| ^ 3 := by
    simpa only [abs_of_neg hu.2, sub_eq_add_neg] using hrad
  have hrf := scalarApproxOnCurveC_radius_factor hX hX1 hβ.le
    (show β ≤ 2 by dsimp [β]; nlinarith)
    (show β ≤ q + 1 by dsimp [β]; nlinarith [sq_nonneg (q - 3 / 4)]) hK.le hA.le hvabs hrad'
  have ha : 0 < -p.1 / 2 := by linarith [hu.2]
  have hrf' : |r p - (-p.1 / 2)| ≤ R * |p.1| ^ β * (-p.1 / 2) := by
    simpa only [R, abs_of_neg hu.2] using hrf
  have hda : dvRA c Λ p = 1 / 2 + (1 / (2 * (q + 2))) * |p.1| ^ β := by
    have hpt : p = (p.1, vCurve c Λ p.1) := by ext <;> simp [hv]
    rw [hpt, Rii295.dvRA_on_curveC (by intro hz; simp [hz] at hc0) hΛ.ne hu.2]
    rw [hα, hcsq]
  have hbound := scalarApproxOnCurveC_factor_bound ha hr hR.le hA.le
    (show 0 ≤ 1 / (2 * (q + 2)) by positivity) ht ht1 hdlo hrf' hd' hda
  let e := (Real.sqrt (r p) / Real.sqrt (-p.1 / 2)) *
    (dvRA c Λ p / partialV D r p) - 1
  refine ⟨e, ?_, ?_⟩
  · simpa only [e, C, R, B, hα] using hbound
  · rw [hF]
    dsimp [e]
    ring

/-- Both real matching-curve derivative comparisons (source L.1439–1441). -/
private theorem realScalarCurveComparison {c Λ : ℝ} (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ F : ℝ × ℝ → ℝ,
      let R := regionII c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV D φ (uCurve c Λ v, v) / partialV D r (uCurve c Λ v, v)
      HasCurveCData c Λ uIn D A Ω2 r φ →
      ContDiffOn ℝ 1 φ D →
      MapsTo (fun u => (u, vCurve c Λ u)) (Ico uIn 0) D →
      (∀ p ∈ curveC c Λ uIn, 0 ≤ r p) →
      ContDiffOn ℝ 1 F R →
      (∀ u ∈ Ico uIn 0, F (u, vCurve c Λ u) = φ (u, vCurve c Λ u)) →
      (∀ p ∈ R, partialV R F p = CriticalCollapse.thetaA c Λ θC p *
        CriticalCollapse.dvRA c Λ p / Real.sqrt (-p.1 / 2)) →
      ∀ p ∈ curveC c Λ uIn,
        (∃ eV : ℝ, |eV| ≤ C * |p.1| ^ (2 - alphaC c) ∧
          partialV R F p = partialV D φ p * (1 + eV)) ∧
        (∃ eU : ℝ, |eU| ≤ C * |p.1| ^ (2 - alphaC c) ∧
          partialU R F p = partialU D φ p * (1 + eU)) := by
  obtain ⟨UV, hUV, CV, hCV, HV⟩ := realScalarCurveOutgoing hc hc1 hΛ A hA
  let q := c ^ 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := hc1
  let β := 2 - q * (q + 1)
  have hβ : 0 < β := by dsimp [β]; nlinarith [mul_pos (by linarith : 0 < 1 - q) (by linarith : 0 < q + 2)]
  let K := Riid288.curveK c Λ
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  obtain ⟨US, hUS, HS⟩ := curve_smallness_cutoff hβ hA hK
  let M := 8 * (q + 2) * (1 + A * K)
  have hM : 0 < M := by dsimp [M]; positivity
  let C := CV + M * CV
  refine ⟨min UV US, lt_min hUV hUS, C, by dsimp [C]; positivity, ?_⟩
  intro uIn huIn D Ω2 r φ F R θC hdata hφ hmap hr hF hinit hODE p hp
  have hcq : c ^ 2 = q := rfl
  have hc0 : 0 < c ^ 2 := hcq ▸ hq0
  have hcne : c ≠ 0 := by intro hz; simp [hz] at hc0
  have hα : 2 - alphaC c = β := by simp [alphaC, hcq, β]
  have hcurveK : Riid288.curveK c Λ = K := rfl
  obtain ⟨hu, hv⟩ := Riid288.mem_curveC_iff_vCurve.mp hp
  have huV : uIn ∈ Ico (-UV) 0 := ⟨by linarith [huIn.1, min_le_left UV US], huIn.2⟩
  have huS : -US ≤ p.1 := by linarith [huIn.1, hu.1, min_le_right UV US]
  obtain ⟨hX1, hsmall, hsmallC⟩ := HS p.1 huS hu.2
  have hmemR : ∀ u ∈ Ico uIn 0, (u, vCurve c Λ u) ∈ R := by
    intro u hut
    refine ⟨hut.1, hut.2, le_rfl, ?_⟩
    rw [Riid288.vCurve_eq hc0]
    exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos c hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr hut.2.ne) _))
  have hpR : p ∈ R := by
    have he : p = (p.1, vCurve c Λ p.1) := Prod.ext rfl hv
    rw [he]
    exact hmemR p.1 hu
  have hθ : CriticalCollapse.thetaA c Λ θC p =
      Real.sqrt (r p) * partialV D φ p / partialV D r p := by
    have huc : uCurve c Λ p.2 = p.1 := by rw [hv, Riid288.uCurve_vCurve hc0 hΛ hu.2]
    simp only [CriticalCollapse.thetaA, huc, intervalIntegral.integral_same, Real.exp_zero, mul_one]
    dsimp [θC]
    rw [huc]
  have hODEC : partialV R F p =
      (Real.sqrt (r p) * partialV D φ p / partialV D r p) *
        CriticalCollapse.dvRA c Λ p / Real.sqrt (-p.1 / 2) := by rw [hODE p hpR, hθ]
  obtain ⟨eV, heV, hV⟩ := HV uIn huV D R Ω2 r φ F hdata p hp (hr p hp) hODEC
  let k := Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)
  have hspeed := (vCurve_hasDerivAt (Λ := Λ) hcne hu.2).hasDerivWithinAt (s := Ico uIn 0)
  have hU : partialU R F p = partialU D φ p + k * (partialV D φ p - partialV R F p) := by
    have hh := scalarApproxOnCurveC_incoming_identity
      (hφ.differentiableOn one_ne_zero) (hF.differentiableOn one_ne_zero)
      hmap hmemR hu (uniqueDiffOn_Ico uIn 0 p.1 hu) hspeed
      (fun u hut => (hinit u hut).symm)
    have hpt : (p.1, vCurve c Λ p.1) = p := Prod.ext rfl hv.symm
    simpa only [hpt, k] using hh
  have hk : |k * partialV D φ p| ≤ M * |partialU D φ p| := by
    have hh := scalarApproxOnCurveC_derivative_control hΛ (by rwa [hcq]) (by rwa [hcq]) hA
      D Ω2 r φ hdata hp hX1 (by simpa only [hα] using hsmall)
      (by simpa only [hcurveK, hα] using hsmallC)
    simpa only [k, M, hcq, hcurveK] using hh
  obtain ⟨eU, heU, hUU⟩ := incoming_relative_error hM.le hCV.le
    (Real.rpow_nonneg (abs_nonneg p.1) (2 - alphaC c)) hU hV hk heV
  refine ⟨⟨eV, ?_, hV⟩, ⟨eU, ?_, hUU⟩⟩
  · exact heV.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [mul_pos hM hCV])
      (Real.rpow_nonneg (abs_nonneg p.1) _))
  · exact heU.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
      (Real.rpow_nonneg (abs_nonneg p.1) _))

/-- Graph node L94-AUDIT (L1294-CLOSE §2, source L.1427–1438):
the exact outgoing derivative of the frozen approximate scalar for either
sign of the real parameter on the negative-v source domain. -/
theorem l94Audit_realScalarRegularity {c Λ uIn : ℝ}
    (hc : c ≠ 0) (hc1 : c ^ 2 < 1)
    (hΛ : Λ < 0) (huIn : uIn < 0) (θC φC : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0))
    (hφ : ContDiffOn ℝ 1 φC (Ico uIn 0)) :
    let R := regionII c Λ uIn
    ContDiffOn ℝ 1 (CriticalCollapse.phiA c Λ θC φC) R ∧
    ∀ p ∈ R, partialV R (CriticalCollapse.phiA c Λ θC φC) p =
      CriticalCollapse.thetaA c Λ θC p * CriticalCollapse.dvRA c Λ p / Real.sqrt (-p.1 / 2) := by
  have hθa : ContDiffOn ℝ 1 θC (Ico (vCurve |c| Λ uIn) 0) := by
    rwa [vCurve_abs_parameter]
  obtain ⟨hsm, hODE⟩ := Rii295.phiA_contDiffOn_and_partialV_arbitraryC (abs_pos.mpr hc)
    (by simpa only [sq_abs] using hc1) hΛ huIn θC φC hθa hφ
  rw [regionII_abs_parameter, phiA_abs_parameter] at hsm
  refine ⟨hsm, ?_⟩
  intro p hp
  have hpabs : p ∈ regionII |c| Λ uIn := by rwa [regionII_abs_parameter]
  have hd := hODE p hpabs
  change partialV (regionII |c| Λ uIn) (CriticalCollapse.phiA |c| Λ θC φC) p = _ at hd
  rw [regionII_abs_parameter, phiA_abs_parameter] at hd
  simpa only [CriticalCollapse.thetaA, CriticalCollapse.dvRA, CriticalCollapse.gammaA,
    uCurve, vCurve, zC, alphaC, sq_abs] using hd

/-- Graph node L94-AUDIT (L1294-CLOSE §3.3, source L.1439–1441):
the actual Region I data induce a C¹ approximate scalar with the real-parameter
relative discrepancies on the matching curve in both derivatives. The standing
curve-data constant A is fixed before the cutoff and comparison constants. -/
theorem l94Audit_realScalarCurve {c Λ : ℝ} (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        let RI := regionI c Λ uIn
        let R := regionII c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
          partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        IsDoubleNullSolution 2 Λ RI Ω2 r φ →
        HasCurveCData c Λ uIn RI A Ω2 r φ →
        ContDiffOn ℝ 1 (CriticalCollapse.phiA c Λ θC φC) R ∧
        ∀ p ∈ curveC c Λ uIn,
          |partialV R (CriticalCollapse.phiA c Λ θC φC) p - partialV RI φ p| ≤
            C * |partialV RI φ p| * |p.1| ^ (2 - alphaC c) ∧
          |partialU R (CriticalCollapse.phiA c Λ θC φC) p - partialU RI φ p| ≤
            C * |partialU RI φ p| * |p.1| ^ (2 - alphaC c) := by
  obtain ⟨UC, hUC, C, hC, HC⟩ := realScalarCurveComparison hc hc1 hΛ A hA
  obtain ⟨UI, hUI, HI⟩ := l94Audit_realCurvePositive hc hc1 hΛ A hA
  refine ⟨min UC UI, lt_min hUC hUI, C, hC, ?_⟩
  intro uIn huIn Ω2 r φ RI R θC φC hsol hd
  have huC : uIn ∈ Ico (-UC) 0 :=
    ⟨by linarith [huIn.1, min_le_left UC UI], huIn.2⟩
  have huI : uIn ∈ Ico (-UI) 0 :=
    ⟨by linarith [huIn.1, min_le_right UC UI], huIn.2⟩
  have hcurve := HI uIn huI Ω2 r φ hd
  have hcne : c ≠ 0 := by
    intro hz
    norm_num [hz] at hc
  obtain ⟨hθ, hφC⟩ := scalarApproxOnCurveC_trace_regularity hcne hΛ huIn.2 Ω2 r φ hsol hcurve
  obtain ⟨hFa, hODE⟩ := l94Audit_realScalarRegularity hcne hc1 hΛ huIn.2 θC φC hθ hφC
  have hmap : MapsTo (fun u => (u, vCurve c Λ u)) (Ico uIn 0) RI := by
    intro u hu
    exact (hcurve _ (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩)).1
  have hr : ∀ p ∈ curveC c Λ uIn, 0 ≤ r p := fun p hp => (hcurve p hp).2.1.le
  have hinit : ∀ u ∈ Ico uIn 0,
      CriticalCollapse.phiA c Λ θC φC (u, vCurve c Λ u) = φ (u, vCurve c Λ u) := by
    intro u _
    simp only [CriticalCollapse.phiA, intervalIntegral.integral_same, add_zero, φC]
  have H := HC uIn huC RI Ω2 r φ (CriticalCollapse.phiA c Λ θC φC) hd
    (hsol.2.2.2.2.1.of_le (by norm_num)) hmap hr hFa hinit hODE
  refine ⟨hFa, ?_⟩
  intro p hp
  obtain ⟨⟨eV, heV, hV⟩, ⟨eU, heU, hU⟩⟩ := H p hp
  constructor
  · calc
      |partialV R (CriticalCollapse.phiA c Λ θC φC) p - partialV RI φ p| =
          |partialV RI φ p| * |eV| := by rw [hV, show partialV RI φ p * (1 + eV) - partialV RI φ p = partialV RI φ p * eV by ring, abs_mul]
      _ ≤ |partialV RI φ p| * (C * |p.1| ^ (2 - alphaC c)) :=
        mul_le_mul_of_nonneg_left heV (abs_nonneg _)
      _ = C * |partialV RI φ p| * |p.1| ^ (2 - alphaC c) := by ring
  · calc
      |partialU R (CriticalCollapse.phiA c Λ θC φC) p - partialU RI φ p| =
          |partialU RI φ p| * |eU| := by rw [hU, show partialU RI φ p * (1 + eU) - partialU RI φ p = partialU RI φ p * eU by ring, abs_mul]
      _ ≤ |partialU RI φ p| * (C * |p.1| ^ (2 - alphaC c)) :=
        mul_le_mul_of_nonneg_left heU (abs_nonneg _)
      _ = C * |partialU RI φ p| * |p.1| ^ (2 - alphaC c) := by ring

end CriticalCollapse.NonColl
