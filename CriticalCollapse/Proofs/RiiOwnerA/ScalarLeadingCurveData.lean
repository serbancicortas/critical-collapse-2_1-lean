module

public import CriticalCollapse.Proofs.RiiOwnerA.ScalarValueCurveData
public import CriticalCollapse.Proofs.RiiOwnerA.ApproxRegularity
public import CriticalCollapse.Proofs.Duphia302.Main
public import CriticalCollapse.Proofs.Faest305.FaEstimate

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set

/-- Graph node P:dv-phi-a-leading-asymptotic (arXiv v1 L.1503–1531):
all four source clauses at a fixed canonical c with standing curve-data A. -/
theorem dvPhiALeadingAsymptotic_curveData_fixedC (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (c : ℝ)
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    ∃ U > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let Fa : ℝ × ℝ → ℝ := fun q =>
        2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
          (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
      IsDoubleNullSolution 2 Λ RI Ω2 r φ →
      HasCurveCData c Λ uIn RI A Ω2 r φ →
      ∀ p ∈ R,
        (∃ eV : ℝ, |eV| ≤ C * |p.1| ^ (2 - alphaC c) ∧
          partialV R φa p = c / Real.sqrt (p.1 * p.2) * (1 + eV)) ∧
        |φa p - (-c * Real.log (-p.1) + 2 * c * Real.log 2)| ≤ C * |p.1| ^ (2 - alphaC c) ∧
        (∃ eU : ℝ, |eU| ≤ C * |p.1| ^ (2 - alphaC c) ∧
          partialU R φa p = c / |p.1| * (1 + eU)) ∧
        |Fa p| ≤ C * (|p.1| ^ (1 / 2 - alphaC c) * |coordV n p.2| ^ (-(n : ℝ)) +
          |p.1| ^ (c ^ 2) * |coordV n p.2| ^ (-2 * (n : ℝ) + 1)) := by
  have hcn := (Phia285.canonicalParameter_bounds hn hc).2.2
  obtain ⟨UV, hUV, CV, hCV, HV⟩ :=
    Phia285.dvPhiAAsymptotic_of_sourceTraces n hn Λ hΛ c hcn hc A hA
  obtain ⟨UT, hUT, HT⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  obtain ⟨UD, hUD, CD, hCD, HD⟩ :=
    Duphia302.dvPhiALeadingAsymptotic_duPhiAAsymptotic n hn Λ hΛ A hA
  obtain ⟨UF, hUF, CF, hCF, HF⟩ :=
    Faest305.dvPhiALeadingAsymptotic_faEstimate n hn Λ hΛ A hA
  let CP := (A + 2 * |c| * Real.sqrt (Riid288.curveK c Λ)) +
    2 * |c| * (1 + CV) * Real.sqrt (Riid288.curveK c Λ)
  let U := min 1 (min UV (min UT (min UD UF)))
  let C := max CV (max CP (max CD CF))
  have hC : 0 < C := hCV.trans_le (le_max_left _ _)
  refine ⟨U, lt_min one_pos (lt_min hUV (lt_min hUT (lt_min hUD hUF))), C, hC, ?_⟩
  intro uIn huIn Ω2 r φ RI R θC φC φa Fa hRI hData
  have hUv : U ≤ UV := (min_le_right _ _).trans (min_le_left _ _)
  have hUt : U ≤ UT := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUd : U ≤ UD := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hUf : U ≤ UF := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have huV : uIn ∈ Ico (-UV) 0 := ⟨by linarith [huIn.1], huIn.2⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith [huIn.1], huIn.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1], huIn.2⟩
  have huF : uIn ∈ Ico (-UF) 0 := ⟨by linarith [huIn.1], huIn.2⟩
  obtain ⟨hθ, hφC⟩ := Rii283.scalarApproxOnCurveC_trace_regularity hcn hΛ huIn.2 Ω2 r φ hRI
    (HT c hc uIn huT Ω2 r φ hData)
  have htr := Phia285.sourceTraces_of_curveData hcn hΛ huIn.2 Ω2 r φ θC hData
    (fun _ _ => rfl)
  have hVall : ∀ q ∈ R, ∃ e : ℝ, |e| ≤ CV * |q.1| ^ (2 - alphaC c) ∧
      partialV R φa q = c / Real.sqrt (q.1 * q.2) * (1 + e) := by
    intro q hq
    obtain ⟨_, _, e, _, _, he, _, _, hdv, _⟩ := HV uIn huV θC φC hθ hφC
      (fun v => r (uCurve c Λ v, v))
      (fun v => partialV RI r (uCurve c Λ v, v))
      (fun v => partialV RI φ (uCurve c Λ v, v)) htr q hq
    exact ⟨e, he, hdv⟩
  have hTrace : ∀ u ∈ Ico uIn 0,
      |φC u - (-c * Real.log (-u) -
        2 * c * Real.log (1 / 2 * (1 + Real.sqrt (vCurve c Λ u / u))))| ≤
      A * |u| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2)) := by
    intro u hu
    exact (hData (u, vCurve c Λ u) (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu, rfl⟩)).1
  intro p hp
  have hp1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    linarith [huIn.1, hp.1, min_le_left 1 (min UV (min UT (min UD UF)))]
  have hvalue := phiA_value_from_trace_and_dv hn hΛ hc hA.le hCV huIn.2 hθ hφC hTrace hVall hp hp1
  obtain ⟨eV, heV, hdv⟩ := hVall p hp
  obtain ⟨eU, heU, hdu⟩ := (HD c hc uIn huD Ω2 r φ hRI hData p hp).2
  have hf := (HF c hc uIn huF Ω2 r φ hRI hData p hp).2.2
  have hcv : CV ≤ C := le_max_left _ _
  have hcp : CP ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hcd : CD ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hcf : CF ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨⟨eV, heV.trans (mul_le_mul_of_nonneg_right hcv (by positivity)), hdv⟩,
    hvalue.trans (mul_le_mul_of_nonneg_right hcp (by positivity)),
    ⟨eU, heU.trans (mul_le_mul_of_nonneg_right hcd (by positivity)), hdu⟩,
    hf.trans (mul_le_mul_of_nonneg_right hcf (by positivity))⟩

/-- Graph node P:dv-phi-a-leading-asymptotic (arXiv v1 L.1503–1531):
all four source clauses under HasCurveCData, with A fixed before the common
U,C and both canonical signs. This supplies the consumer interface requested
by landing audit, without a centre-data hypothesis. -/
theorem dvPhiALeadingAsymptotic_of_curveData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let Fa : ℝ × ℝ → ℝ := fun q =>
        2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
          (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
      IsDoubleNullSolution 2 Λ RI Ω2 r φ →
      HasCurveCData c Λ uIn RI A Ω2 r φ →
      ∀ p ∈ R,
        (∃ eV : ℝ, |eV| ≤ C * |p.1| ^ (2 - alphaC c) ∧
          partialV R φa p = c / Real.sqrt (p.1 * p.2) * (1 + eV)) ∧
        |φa p - (-c * Real.log (-p.1) + 2 * c * Real.log 2)| ≤ C * |p.1| ^ (2 - alphaC c) ∧
        (∃ eU : ℝ, |eU| ≤ C * |p.1| ^ (2 - alphaC c) ∧
          partialU R φa p = c / |p.1| * (1 + eU)) ∧
        |Fa p| ≤ C * (|p.1| ^ (1 / 2 - alphaC c) * |coordV n p.2| ^ (-(n : ℝ)) +
          |p.1| ^ (c ^ 2) * |coordV n p.2| ^ (-2 * (n : ℝ) + 1)) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := div_nonneg (by linarith) (by positivity)
  let cP := Real.sqrt q
  have hcP : cP ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq
  have hcN : (-cP) ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := by simpa only [neg_sq] using hcP
  obtain ⟨UP, hUP, CP, hCP, HP⟩ := dvPhiALeadingAsymptotic_curveData_fixedC n hn Λ hΛ A hA cP hcP
  obtain ⟨UN, hUN, CN, hCN, HN⟩ := dvPhiALeadingAsymptotic_curveData_fixedC n hn Λ hΛ A hA (-cP) hcN
  refine ⟨min UP UN, lt_min hUP hUN, max CP CN, hCP.trans_le (le_max_left _ _), ?_⟩
  intro c hc uIn huIn Ω2 r φ RI R θC φC φa Fa hRI hData p hp
  have hsign : c = cP ∨ c = -cP := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hcP.symm)
  rcases hsign with rfl | rfl
  · obtain ⟨⟨eV, heV, hdv⟩, hv, ⟨eU, heU, hdu⟩, hf⟩ :=
      HP uIn ⟨by linarith [huIn.1, min_le_left UP UN], huIn.2⟩ Ω2 r φ hRI hData p hp
    exact ⟨⟨eV, heV.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)), hdv⟩,
      hv.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      ⟨eU, heU.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)), hdu⟩,
      hf.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity))⟩
  · obtain ⟨⟨eV, heV, hdv⟩, hv, ⟨eU, heU, hdu⟩, hf⟩ :=
      HN uIn ⟨by linarith [huIn.1, min_le_right UP UN], huIn.2⟩ Ω2 r φ hRI hData p hp
    exact ⟨⟨eV, heV.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)), hdv⟩,
      hv.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      ⟨eU, heU.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)), hdu⟩,
      hf.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity))⟩

end CriticalCollapse.RiiOwnerA
