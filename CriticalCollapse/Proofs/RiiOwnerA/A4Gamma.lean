module

public import CriticalCollapse.Proofs.RiiOwnerA.A4Final
public import CriticalCollapse.Proofs.RiiOwnerA.XiFactorSource
public import CriticalCollapse.Proofs.RiiOwnerA.KernelPerturbation
public import CriticalCollapse.Proofs.RiiOwnerA.LogXiError

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr (arXiv v1 L.1672–1688):
all displayed logarithmic, exponential, J-kernel and relative-model clauses,
and the factor-1/2 A4 improvement, for actual source fields with one cutoff
and constant before both signs, fields, corners and bootstrap exponents. -/
theorem improveA4Dvr (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ δ₁ δ₂ : ℝ, 2 - alphaC c < δ₁ → 0 < δ₂ →
      (∀ p ∈ E,
        let V := coordV n p.2
        let R := regionIIRect n c Λ uIn p.1 V
        let RI := regionI c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
          partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        let φa := phiA c Λ θC φC
        let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
        ((∫ W in coordV n (vCurve c Λ p.1)..V, partialV R ψ (p.1, W) ^ 2) +
          (∫ t in p.1..uCurve c Λ (-|V| ^ (2 * n)),
            ∫ W in coordV n (vCurve c Λ t)..V, |t|⁻¹ * partialV R ψ (t, W) ^ 2) ≤ |p.1| ^ δ₁) ∧
        (∀ W ∈ Icc (coordV n (vCurve c Λ p.1)) V,
          (∫ t in p.1..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * partialU R ψ (t, W) ^ 2) ≤ |p.1| ^ δ₂)) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun z => γ z / γC z.1
      let I : ℝ × ℝ → ℝ := fun z =>
        (ξ z - 1) * |z.1| ^ (1 - α) - (c ^ 2 + α) / |z.1| - partialU D (fun q => Real.log (ξ q)) z
      let J : ℝ × ℝ → ℝ := fun z => ∫ t in uCurve c Λ z.2..z.1, -I (t, z.2)
      ∀ p ∈ E,
        HasDerivWithinAt (fun t => Real.log (RiiX2.sourceG |Λ| (c ^ 2) (fun z => I (z, p.2)) p.2 t))
          (-|p.1| ^ (1 - α) * ξ p) (Icc uTilde (uCurve c Λ p.2)) p.1 ∧
        (∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - α) ∧
          partialU D (fun z => Real.log (partialV D r z)) p = -|p.1| ^ (1 - α) * ξ p * (1 + e)) ∧
        |partialU D (fun z => Real.log (partialV D r z)) p + |p.1| ^ (1 - α) * ξ p| ≤
          C * |p.1| ^ (1 - α) ∧
        (∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - α) ∧
          partialV D r p =
            ((1 / 2) * Real.exp (∫ t in uCurve c Λ p.2..p.1, -|t| ^ (1 - α) * ξ (t, p.2))) * (1 + e)) ∧
        (∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - α) ∧
          partialV D r p = (1 / 2 + (|Λ| / 2) * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) *
            ∫ t in p.1..uCurve c Λ p.2, (|t| ^ (c ^ 2 + 1) / |p.2| ^ (c ^ 2)) *
              Real.exp ((|t| ^ (2 - α) - |uCurve c Λ p.2| ^ (2 - α)) / (2 - α) + J (t, p.2))) * (1 + e)) ∧
        (∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - α) ∧ partialV D r p = dvRA c Λ p * (1 + e)) ∧
        |partialV D r p - dvRA c Λ p| ≤ (1 / 2) * |p.1| ^ ((2 - α) / 2) *
          (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
  obtain ⟨UG, hUG, Cg, hCg, HG⟩ := improveA3Gamma n hn Λ hΛ A hA
  obtain ⟨UD, hUD, Cd, hCd, HD⟩ := improveA4Dvr_finalEstimates n hn Λ hΛ A hA
  obtain ⟨UP, hUP, Cr, hCr, HP⟩ := Rii283.Universal.preliminaryBoundsII_bootstrapInput n hn Λ hΛ A hA
  obtain ⟨UJ, hUJ, CJ, hCJ, HJ⟩ := boundOnJLemma n hn Λ hΛ A hA
  obtain ⟨UF, hUF, HF⟩ := xiFactor_source n hn Λ hΛ A hA
  obtain ⟨UX, hUX, CI, _, HX⟩ := Xiode310.xiOdeAndIBound_of_curveData n hn Λ hΛ A hA
  obtain ⟨UR, hUR, HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UC, hUC, HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  let β := 2 - q * (q + 1)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith) (by positivity)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hβ : 0 < β := by dsimp [β]; nlinarith [mul_pos (show 0 < 1 - q by linarith) (show 0 < q + 2 by positivity)]
  let DK := 1 / β + CJ
  let CK := 2 * DK + 1 / (q + 2)
  let CT := 2 * (Cd + CK)
  let Cξ := Cg + 2 * Cr + Cg * (2 * Cr)
  let CA := Cξ * (Cr * |Λ| / 2)
  let C := 1 + Cd + CT + Cξ + CA
  have hDK : 0 < DK := by dsimp [DK]; positivity
  have hCK : 0 < CK := by dsimp [CK]; positivity
  have hCT : 0 < CT := by dsimp [CT]; positivity
  have hCξ : 0 < Cξ := by dsimp [Cξ]; positivity
  have hCA : 0 ≤ CA := by dsimp [CA]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨UCG, hUCG, HCG⟩ := Riia291.power_absorb (a := 0) (b := β) hβ hCg (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨UK, hUK, HK⟩ := Riia291.power_absorb (a := 0) (b := β) hβ hDK one_pos
  obtain ⟨UCK, hUCK, HCK⟩ := Riia291.power_absorb (a := 0) (b := β) hβ hCK (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨U, hU, HU⟩ := common_positive_cutoff [1, UG, UD, UP, UJ, UF, UX, UR, UC, UCG, UK, UCK] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E D hSol hDataRI hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1, HU UG (by simp)], huIn.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1, HU UD (by simp)], huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1, HU UP (by simp)], huIn.2⟩
  have huJ : uIn ∈ Ico (-UJ) 0 := ⟨by linarith [huIn.1, HU UJ (by simp)], huIn.2⟩
  have huF : uIn ∈ Ico (-UF) 0 := ⟨by linarith [huIn.1, HU UF (by simp)], huIn.2⟩
  have huX : uIn ∈ Ico (-UX) 0 := ⟨by linarith [huIn.1, HU UX (by simp)], huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1, HU UR (by simp)], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1, HU UC (by simp)], huIn.2⟩
  have hRI := HR c hc uIn huR D Ω2 r φ subset_union_left hSol
  have hcurve := HC c hc uIn huC Ω2 r φ hDataRI
  have hData : HasCurveCData c Λ uIn D A Ω2 r φ :=
    Rii283.Xi.hasCurveCData_extension hSol hRI.2.1 subset_union_left (fun p hp => (hcurve p hp).1) hDataRI
  have hBootRect : ∀ p ∈ Rii283.regionIIUVRect c Λ uIn uTilde vTilde,
      |Ω2 p / partialV D r p - gammaA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ))⁻¹ ∧
      |partialV D r p - dvRA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
    rw [Rii283.regionIIUVRect_eq_sourceSet]
    intro p hp
    simpa only [Real.rpow_two] using hBoot p hp
  have HPre := HP c hc uIn huP D Ω2 r φ uTilde vTilde hTilde
    (by rw [Rii283.regionIIUVRect_eq_sourceSet]; exact subset_union_right) hSol hData hBootRect
  have HG' := HG c hc uIn huG Ω2 r φ uTilde vTilde hTilde hSol hDataRI hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have HD' := HD c hc uIn huD Ω2 r φ uTilde vTilde hTilde hSol hDataRI hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have HJ' := HJ c hc uIn huJ Ω2 r φ hDataRI uTilde vTilde hTilde hSol hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have HF' := HF c hc uIn huF Ω2 r φ uTilde vTilde hTilde hSol hDataRI hBoot
  obtain ⟨_, _, _, hIcont⟩ := HX c hc uIn huX Ω2 r φ uTilde vTilde hTilde hSol hData hBoot
  intro α γ γC ξ I J p hp
  have hβeq : 2 - α = β := by dsimp [α, alphaC, β]; rw [hc]
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  have hxU : |p.1| ≤ U := by rw [abs_of_neg hp.1.2.1]; linarith [hp.1.1, huIn.1]
  have hx1 : |p.1| ≤ 1 := hxU.trans (HU 1 (by simp))
  have hδ0 : 0 ≤ |p.1| ^ (2 - α) := by positivity
  have hsmallG : Cg * |p.1| ^ (2 - α) ≤ 1 / 2 := by
    simpa only [Real.rpow_zero, mul_one, hβeq] using HCG |p.1| hx (hxU.trans (HU UCG (by simp)))
  have hsmallK : (1 / (2 - α) + CJ) * |p.1| ^ (2 - α) ≤ 1 := by
    simpa only [Real.rpow_zero, mul_one, hβeq, DK] using HK |p.1| hx (hxU.trans (HU UK (by simp)))
  have hsmallCK : CK * |p.1| ^ (2 - α) ≤ 1 / 2 := by
    simpa only [Real.rpow_zero, mul_one, hβeq] using HCK |p.1| hx (hxU.trans (HU UCK (by simp)))
  have hp' : p ∈ Rii283.regionIIUVRect c Λ uIn uTilde vTilde := by
    rw [Rii283.regionIIUVRect_eq_sourceSet]; exact hp
  have hPr := HPre p hp'
  have hdvr : 0 < partialV D r p :=
    (by positivity : 0 < Cr⁻¹ * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))).trans_le hPr.2.2.1
  have hγupper : γ p ≤ Cr * |p.1| ^ (-2 : ℝ) := by
    change Ω2 p / partialV D r p ≤ _
    have Hinv := inv_anti₀ (by positivity : 0 < |p.1| ^ (2 : ℕ))
      (show |p.1| ^ (2 : ℕ) ≤ |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ) from
        le_add_of_nonneg_left (by positivity))
    have H := hPr.2.1.trans (mul_le_mul_of_nonneg_left Hinv hCr.le)
    simpa only [Real.rpow_neg (abs_nonneg p.1), Real.rpow_two] using H
  obtain ⟨eC, heC, hnorm⟩ := (HG' p hp).1
  have hLog := outgoing_log_xi_error (Phia285.canonicalParameter_bounds hn hc).1
    (Phia285.canonicalParameter_bounds hn hc).2.1 hΛ hCg.le hCr.le hSol (Or.inr hp) hp.1.2.1 hx1 hdvr
    hγupper (by simpa only [neg_div, sub_neg_eq_add] using hPr.2.2.2.2.2.2.1) heC hsmallG hnorm
  let s := uCurve c Λ p.2
  have hcn := (Phia285.canonicalParameter_bounds hn hc).2.2
  have has : p.1 ≤ s := (xi_vCurve_le_iff_le_uCurve hcn hΛ hp.1.2.1 hp.1.2.2.2).1 hp.1.2.2.1
  have hmap := A3g306.mem_regionIIBootXi_slice hcn hΛ hTilde hp
  have hI := hIcont.comp (continuousOn_id.prodMk continuousOn_const) hmap
  have hJprimitive := RiiX2.errorPrimitive_continuousOn hI (hp.2.1.trans has)
  have hJ_eq (t : ℝ) : RiiX2.errorPrimitive (fun z => I (z, p.2)) s t = J (t, p.2) := by
    dsimp [RiiX2.errorPrimitive, J, s]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm t (uCurve c Λ p.2), neg_neg]
  have hJcont : ContinuousOn (fun t => J (t, p.2)) (Icc p.1 s) :=
    (hJprimitive.mono (Icc_subset_Icc hp.2.1 le_rfl)).congr (fun t _ => (hJ_eq t).symm)
  obtain ⟨_, eK, heK, hEqK⟩ := outgoing_kernel_relative_error hcn
    (Phia285.canonicalParameter_bounds hn hc).2.1 hΛ hp.1.2.2.2 has hCJ.le (fun t => J (t, p.2)) hJcont
    (fun t ht => HJ' (t, p.2) (hmap ⟨hp.2.1.trans ht.1, ht.2⟩)) hsmallK
  have heK' : |eK| ≤ CK * |p.1| ^ (2 - α) := by
    change |eK| ≤ (2 * (1 / (2 - α) + CJ) + 1 / (c ^ 2 + 2)) * |p.1| ^ (2 - α) at heK
    simpa only [CK, DK, hc, hβeq] using heK
  obtain ⟨eD, heD, hEqD⟩ := (HD' p hp).1
  obtain ⟨eF, heF, hEqF⟩ := divide_relative_errors hCd.le hCK.le hδ0 heD heK' hsmallCK hEqD hEqK
  have hCdC : Cd ≤ C := by dsimp [C]; linarith
  have hCTC : CT ≤ C := by dsimp [C]; linarith
  have hCξC : Cξ ≤ C := by dsimp [C]; linarith
  have hCAC : CA ≤ C := by dsimp [C]; linarith
  obtain ⟨eξ, heξ, hEqξ⟩ := hLog.1
  have heF' : |eF| ≤ C * |p.1| ^ (2 - α) := heF.trans (mul_le_mul_of_nonneg_right hCTC hδ0)
  refine ⟨(HF' p hp).1,
    ⟨eξ, heξ.trans (mul_le_mul_of_nonneg_right hCξC hδ0), hEqξ⟩,
    hLog.2.trans (mul_le_mul_of_nonneg_right hCAC (by positivity)),
    ⟨eF, heF', ?_⟩, ⟨eF, heF', hEqF⟩,
    ⟨eD, heD.trans (mul_le_mul_of_nonneg_right hCdC hδ0), hEqD⟩, (HD' p hp).2⟩
  rw [(HF' p hp).2]
  exact hEqF

end CriticalCollapse.RiiOwnerA
