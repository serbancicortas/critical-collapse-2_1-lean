module

public import CriticalCollapse.Proofs.Rii283.Outgoing
public import CriticalCollapse.Proofs.Rii283.BoundaryControl
public import CriticalCollapse.Proofs.Rii283.CurveCalculus
public import CriticalCollapse.Proofs.Rii283.IncomingAlgebra

@[expose] public section

namespace CriticalCollapse.Rii283

open Set

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1498–1500): both multiplicative curve comparisons from the eight source
curve-data inequalities and the source ODE/initial value for the approximate field.
`A` is the common predecessor data constant; the cutoff and scalar comparison constant
are independent of the fields, curve points and the sign of `c`. -/
theorem scalarApproxOnCurveC_of_curveData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ F : ℝ × ℝ → ℝ,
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
  obtain ⟨UV, hUV, CV, hCV, HV⟩ := scalarApproxOnCurveC_outgoing n hn Λ hΛ A hA
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by linarith)).2 (by linarith)
  have hqlo : 3 / 4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  let β := 2 - q * (q + 1)
  have hβ : 0 < β := by dsimp [β]; nlinarith [mul_pos (by linarith : 0 < 1 - q) (by linarith : 0 < q + 2)]
  let K := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨US, hUS, HS⟩ := curve_smallness_cutoff hβ hA hK
  let M := 8 * (q + 2) * (1 + A * K)
  have hM : 0 < M := by dsimp [M]; positivity
  let C := CV + M * CV
  refine ⟨min UV US, lt_min hUV hUS, C, by dsimp [C]; positivity, ?_⟩
  intro c hc uIn huIn D Ω2 r φ F R θC hdata hφ hmap hr hF hinit hODE p hp
  have hcq : c ^ 2 = q := hc
  have hc0 : 0 < c ^ 2 := hcq ▸ hq0
  have hcne : c ≠ 0 := by intro hz; simp [hz] at hc0
  have hα : 2 - alphaC c = β := by simp [alphaC, hcq, β]
  have hcurveK : Riid288.curveK c Λ = K := by simp only [Riid288.curveK, zC, hcq]; rfl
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
  obtain ⟨eV, heV, hV⟩ := HV c hc uIn huV D R Ω2 r φ F hdata p hp (hr p hp) hODEC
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

end CriticalCollapse.Rii283
