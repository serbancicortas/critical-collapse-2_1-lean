module

public import CriticalCollapse.Proofs.Rii283.DuLeadingAdapter
public import CriticalCollapse.Proofs.Phia285.TraceExport
public import CriticalCollapse.Proofs.Eiib299.Main

@[expose] public section

namespace CriticalCollapse.Rii283.Bulk

open Set

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1508, L.1459–1461,
L.1598–1602): the two landed scalar asymptotics supply uniform bounded leading
terms for the actual caller's approximate field. Constants precede all fields and
points; both signs of c are admitted by the fixed-square hypothesis. -/
theorem scalar_leading_bounds_fixedC (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ)
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      IsDoubleNullSolution 2 Λ RI Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      ∀ p ∈ R,
        |partialU R φa p| ≤ C * |p.1| ^ (-(1 : ℝ)) ∧
        |2 * (n : ℝ) * |coordV n p.2| ^ (2 * (n : ℝ) - 1) * partialV R φa p| ≤
          C * (|p.1| ^ (-(1 / 2 : ℝ)) * |coordV n p.2| ^ ((n : ℝ) - 1)) := by
  obtain ⟨hqlo, hqhi, hq0, hcabs⟩ := Eiib299.csq_bounds_of_eq hn hc
  have hcn : c ≠ 0 := by intro hz; simp [hz] at hq0
  obtain ⟨UD, hUD, CD, hCD, HD⟩ :=
    DuLeading.dvPhiALeadingAsymptotic_duPhiAAsymptotic n hn Λ hΛ A hA
  obtain ⟨UV, hUV, CV, hCV, HV⟩ :=
    Phia285.dvPhiAAsymptotic_of_sourceTraces n hn Λ hΛ c hcn hc A hA
  obtain ⟨UC, hUC, HC⟩ := scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  let U := min 1 (min UD (min UV UC))
  have hU : 0 < U := lt_min one_pos (lt_min hUD (lt_min hUV hUC))
  have hUd : U ≤ UD := (min_le_right _ _).trans (min_le_left _ _)
  have hUv : U ≤ UV := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUc : U ≤ UC := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let C := max (1 + CD) (2 * (n : ℝ) * (1 + CV))
  have hC : 0 < C := lt_of_lt_of_le (by linarith : 0 < 1 + CD) (le_max_left _ _)
  refine ⟨U, hU, C, hC, ?_⟩
  intro uIn huIn Ω2 r φ RI R θC φC φa hRI hdata p hp
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1, hUd], huIn.2⟩
  have huV : uIn ∈ Ico (-UV) 0 := ⟨by linarith [huIn.1, hUv], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1, hUc], huIn.2⟩
  have hcurve := HC c hc uIn huC Ω2 r φ hdata
  obtain ⟨hθ, hφC⟩ := scalarApproxOnCurveC_trace_regularity hcn hΛ huIn.2 Ω2 r φ hRI hcurve
  have htraces := Phia285.sourceTraces_of_curveData hcn hΛ huIn.2 Ω2 r φ θC hdata
    (fun _ _ => rfl)
  obtain ⟨_, eU, heU, hdu⟩ := HD c hc uIn huD Ω2 r φ hRI hdata p hp
  obtain ⟨_, _, eV, _, _, heV, _, _, _, hdv⟩ :=
    HV uIn huV θC φC hθ hφC
      (fun v => r (uCurve c Λ v, v))
      (fun v => partialV RI r (uCurve c Λ v, v))
      (fun v => partialV RI φ (uCurve c Λ v, v)) htraces p hp
  have hx : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hx1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    linarith [huIn.1, hp.1, min_le_left 1 (min UD (min UV UC))]
  have hpow : |p.1| ^ (2 - alphaC c) ≤ 1 :=
    Real.rpow_le_one hx.le hx1 (SmallB151.two_sub_alphaC_mem n hn c hc).1.le
  have heUb : |eU| ≤ CD := heU.trans ((mul_le_mul_of_nonneg_left hpow hCD.le).trans_eq (mul_one _))
  have heVb : |eV| ≤ CV := heV.trans ((mul_le_mul_of_nonneg_left hpow hCV.le).trans_eq (mul_one _))
  have h1U : |1 + eU| ≤ 1 + CD := (abs_add_le _ _).trans (by simpa using add_le_add_left heUb 1)
  have h1V : |1 + eV| ≤ 1 + CV := (abs_add_le _ _).trans (by simpa using add_le_add_left heVb 1)
  refine ⟨?_, ?_⟩
  · rw [hdu, abs_mul, abs_div, abs_abs]
    have hca : |c| / |p.1| ≤ |p.1|⁻¹ := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hcabs (inv_nonneg.mpr hx.le)
    calc
      _ ≤ |p.1|⁻¹ * (1 + CD) := mul_le_mul hca h1U (abs_nonneg _) (inv_nonneg.mpr hx.le)
      _ ≤ C * |p.1| ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one]
        nlinarith only [mul_le_mul_of_nonneg_right (le_max_left (1 + CD) (2 * (n : ℝ) * (1 + CV)))
          (inv_nonneg.mpr hx.le)]
  · rw [hdv]
    have hw : 0 ≤ |p.1| ^ (-(1 / 2 : ℝ)) * |coordV n p.2| ^ ((n : ℝ) - 1) := by positivity
    have hnR : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hcoef : |2 * (n : ℝ) * c| ≤ 2 * (n : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ))]
      nlinarith only [mul_le_mul_of_nonneg_left hcabs (by positivity : 0 ≤ 2 * (n : ℝ))]
    have hbound := mul_le_mul
      (mul_le_mul_of_nonneg_right hcoef hw) h1V (abs_nonneg _)
      (mul_nonneg (by positivity : 0 ≤ 2 * (n : ℝ)) hw)
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg p.1) _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (coordV n p.2)) _)]
    calc
      _ ≤ (2 * (n : ℝ) * (|p.1| ^ (-(1 / 2 : ℝ)) * |coordV n p.2| ^ ((n : ℝ) - 1))) * (1 + CV) := by
        simpa only [mul_assoc] using hbound
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (le_max_right (1 + CD) (2 * (n : ℝ) * (1 + CV))) hw
        nlinarith only [hh]

end CriticalCollapse.Rii283.Bulk
