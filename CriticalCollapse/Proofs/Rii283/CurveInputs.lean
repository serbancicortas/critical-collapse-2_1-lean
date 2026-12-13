module

public import CriticalCollapse.Proofs.Rii283.ScalarRegularity
public import CriticalCollapse.Proofs.Rii283.IncomingAlgebra
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

namespace CriticalCollapse.Rii283

open Set
open scoped ContDiff

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1364–1370, L.1439–1441): a uniform source-data cutoff puts `𝒞` inside Region I
and makes its radius and outgoing radius derivative strictly positive. -/
theorem scalarApproxOnCurveC_curve_inputs (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      ∀ p ∈ curveC c Λ uIn,
        p ∈ regionI c Λ uIn ∧ 0 < r p ∧ 0 < partialV (regionI c Λ uIn) r p := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
  have hqlo : 3 / 4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hqhi : q < 1 := by dsimp [q]; exact (div_lt_one (by linarith)).2 (by linarith)
  let K := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : 0 < K := by dsimp [K]; positivity
  let β := 2 - q * (q + 1)
  have hβ : 0 < β := by dsimp [β]; nlinarith [mul_pos (by linarith : 0 < 1 - q) (by linarith : 0 < q + 2)]
  obtain ⟨US, hUS, HS⟩ := curve_smallness_cutoff hβ hA hK
  let UB := Riabc272.bootstrapThreshold Λ q K
  have hUB : 0 < UB := Riabc272.riaBc_threshold_positive hΛ hqlo hqhi hK
  refine ⟨min UB US, lt_min hUB hUS, ?_⟩
  intro c hc uIn huIn Ω2 r φ hd p hp
  have hcq : c ^ 2 = q := hc
  have hα : 2 - alphaC c = β := by simp only [alphaC, hcq, β]
  have hcurveK : Riid288.curveK c Λ = K := by simp only [Riid288.curveK, zC, hcq]; rfl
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

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1486–1500): source curve traces have C¹ regularity inherited from the
within-domain C² solution and the nonzero curve radius and outgoing radius derivative. -/
theorem scalarApproxOnCurveC_trace_regularity {c Λ uIn : ℝ} (hc : c ≠ 0)
    (hΛ : Λ < 0) (huIn : uIn < 0) (Ω2 r φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω2 r φ)
    (hcurve : ∀ p ∈ curveC c Λ uIn,
      p ∈ regionI c Λ uIn ∧ 0 < r p ∧ 0 < partialV (regionI c Λ uIn) r p) :
    let RI := regionI c Λ uIn
    ContDiffOn ℝ 1 (fun v => Real.sqrt (r (uCurve c Λ v, v)) *
      partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v))
      (Ico (vCurve c Λ uIn) 0) ∧
    ContDiffOn ℝ 1 (fun u => φ (u, vCurve c Λ u)) (Ico uIn 0) := by
  let RI := regionI c Λ uIn
  have hc0 := sq_pos_of_ne_zero hc
  have hr3 : ContDiffOn ℝ 3 r RI := hsol.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ RI := hsol.2.2.2.2.1
  have hrv : ContDiffOn ℝ 1 (partialV RI r) RI :=
    DoubleNull.contDiffOn_partialV (hr3.of_le (by norm_num)) hsol.2.1
  have hφv : ContDiffOn ℝ 1 (partialV RI φ) RI := DoubleNull.contDiffOn_partialV hφ2 hsol.2.1
  have hvc : ContDiffOn ℝ 1 (vCurve c Λ) (Iio 0) := by
    apply (XiOde.sourceCurve_C1 (Riid288.curveK c Λ) c).congr
    intro u hu
    rw [Riid288.vCurve_eq hc0]
    simp [XiOde.sourceCurve, abs_of_neg hu]
  have huc : ContDiffOn ℝ 1 (uCurve c Λ) (Iio 0) := by
    have ha : ContDiffOn ℝ ∞ (fun v : ℝ => |v|) (Iio 0) :=
      contDiffOn_id.neg.congr (fun v hv => abs_of_neg hv)
    have hK := RiiX2.curveK_pos (q := c ^ 2) (abs_pos.mpr hΛ.ne)
    have hnz : ∀ v ∈ Iio (0 : ℝ), |v| ≠ 0 := fun v hv => abs_ne_zero.mpr hv.ne
    have hh : ContDiffOn ℝ 1 (RiiX2.curveU |Λ| (c ^ 2)) (Iio 0) :=
      (((ha.div_const _).rpow_const_of_ne (fun v hv => div_ne_zero (hnz v hv) hK.ne')).neg).of_le (by simp)
    exact hh.congr (fun v hv => Mixed204.uCurve_eq_curveU hΛ.ne hc0 hv)
  have hmapV : MapsTo (fun v => (uCurve c Λ v, v)) (Ico (vCurve c Λ uIn) 0) RI := by
    intro v hv
    exact (hcurve _ ((Riid288.mem_curveC_iff_uCurve hc0 hΛ huIn).2 ⟨hv, rfl⟩)).1
  have hpair : ContDiffOn ℝ 1 (fun v : ℝ => (uCurve c Λ v, v)) (Ico (vCurve c Λ uIn) 0) :=
    (huc.mono (fun _ hv => hv.2)).prodMk contDiffOn_id
  have hrnz : ∀ v ∈ Ico (vCurve c Λ uIn) 0, r (uCurve c Λ v, v) ≠ 0 := by
    intro v hv
    exact (hcurve _ ((Riid288.mem_curveC_iff_uCurve hc0 hΛ huIn).2 ⟨hv, rfl⟩)).2.1.ne'
  have hdvnz : ∀ v ∈ Ico (vCurve c Λ uIn) 0, partialV RI r (uCurve c Λ v, v) ≠ 0 := by
    intro v hv
    exact (hcurve _ ((Riid288.mem_curveC_iff_uCurve hc0 hΛ huIn).2 ⟨hv, rfl⟩)).2.2.ne'
  refine ⟨((((hr3.of_le (by norm_num)).comp hpair hmapV).sqrt hrnz).mul
    (hφv.comp hpair hmapV)).div (hrv.comp hpair hmapV) hdvnz, ?_⟩
  have hmapU : MapsTo (fun u => (u, vCurve c Λ u)) (Ico uIn 0) RI := by
    intro u hu
    exact (hcurve _ (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩)).1
  exact (hφ2.of_le (by norm_num)).comp
    (contDiffOn_id.prodMk (hvc.mono (fun _ hu => hu.2))) hmapU

end CriticalCollapse.Rii283
