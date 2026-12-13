module

public import CriticalCollapse.Proofs.NonColl.RealA4Final
public import CriticalCollapse.Proofs.NonColl.RealXiFactor
public import CriticalCollapse.Proofs.RiiOwnerA.KernelPerturbation
public import CriticalCollapse.Proofs.RiiOwnerA.LogXiError
public import CriticalCollapse.Proofs.RiiOwnerA.RelativeAlgebra

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull Riixi300 RiiOwnerA

/-- Graph node L94-AUDIT (L1294-CLOSE §3.2, source L.1613–1629):
the logarithmic, integrating factor, kernel and relative-radius clauses
and the strict A4 improvement hold for the actual real bootstrap solution. -/
theorem l94Audit_realImproveA4 {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    let m := 1 / (2 * (1 - c ^ 2))
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let RI := regionI c Λ uIn
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := RI ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
      let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let w := fun p : ℝ × ℝ => (p.1,RiiX2.inverseVChart m p.2)
      let ψ := fun q : ℝ × ℝ => φ (w q) - φa (w q)
      let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
      let b : ℝ → ℝ := fun W => uCurve c Λ (RiiX2.inverseVChart m W)
      ∀ δ₁ δ₂ : ℝ, 2 - alphaC c < δ₁ → 0 < δ₂ →
      (∀ p ∈ E,
        let V := l94VChart m p.2
        let S := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' Rii283.regionIIUVRect c Λ uIn p.1 p.2
        ((∫ W in a p.1..V, partialV S ψ (p.1,W) ^ 2) +
          (∫ t in p.1..b V, ∫ W in a t..V, |t|⁻¹ * partialV S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₁) ∧
        (∀ W ∈ Icc (a p.1) V, (∫ t in p.1..b W, |t| ^ (c ^ 2) * partialU S ψ (t,W) ^ 2) ≤ |p.1| ^ δ₂)) →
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
  intro m
  obtain ⟨UG, hUG, Cg, hCg, HG⟩ := l94Audit_realImproveA3 hc hc1 hΛ A hA
  obtain ⟨UD, hUD, Cd, hCd, HD⟩ := l94Audit_realImproveA4Final hc hc1 hΛ A hA
  obtain ⟨UP, hUP, gl, hgl, gh, hgh, dl, hdl, dh, hdh, Cr₀, hCr₀, Cu, hCu, HP⟩ :=
    l94Audit_realPreliminary hc hc1 hΛ A hA
  obtain ⟨UJ, hUJ, CJ, hCJ, HJ⟩ := l94Audit_realBoundOnJ hc hc1 hΛ A hA
  obtain ⟨UF, hUF, HF⟩ := l94Audit_realXiFactor hc hc1 hΛ A hA
  obtain ⟨UX, hUX, CI, _, HX⟩ := l94Audit_realXi hc hc1 hΛ A hA
  obtain ⟨UC, hUC, HC⟩ := l94Audit_realCurvePositive hc hc1 hΛ A hA
  let q := c ^ 2
  let β := 2 - alphaC c
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := hc1
  have hcn : c ≠ 0 := by intro hz; norm_num [hz] at hc
  have hβ : 0 < β := by
    dsimp [β,alphaC]
    nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < c ^ 2 + 2 by positivity)]
  let UR := Riabc272.bootstrapThreshold Λ q (R1fu287.r1fK c |Λ|)
  have hUR : 0 < UR := Riabc272.riaBc_threshold_positive hΛ hc hc1
    (by simpa only [R1fu287.r1fK, Riid288.curveK] using Riid288.curveK_pos c hΛ)
  let Cr := max gh Cr₀
  have hCr : 0 < Cr := lt_max_of_lt_left hgh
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
  intro uIn huIn Ω2 r φ uTilde vTilde hTilde RI E D hSol hDataRI hBoot θC φC φa w ψ a b δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1, HU UG (by simp)], huIn.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1, HU UD (by simp)], huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1, HU UP (by simp)], huIn.2⟩
  have huJ : uIn ∈ Ico (-UJ) 0 := ⟨by linarith [huIn.1, HU UJ (by simp)], huIn.2⟩
  have huF : uIn ∈ Ico (-UF) 0 := ⟨by linarith [huIn.1, HU UF (by simp)], huIn.2⟩
  have huX : uIn ∈ Ico (-UX) 0 := ⟨by linarith [huIn.1, HU UX (by simp)], huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1, HU UR (by simp)], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1, HU UC (by simp)], huIn.2⟩
  have hcut : |uIn| ≤ UR := by rw [abs_of_neg huIn.2]; linarith only [huR.1]
  have hRI : UniqueDiffOn ℝ RI := R1fu287.regionI_uniqueDiffOn hΛ hc hc1 huIn.2 hcut
  have hcurve := HC uIn huC Ω2 r φ hDataRI
  have hData : HasCurveCData c Λ uIn D A Ω2 r φ :=
    Rii283.Xi.hasCurveCData_extension hSol hRI subset_union_left (fun p hp => (hcurve p hp).1) hDataRI
  have HPre := HP uIn huP uTilde vTilde hTilde D Ω2 r φ
    (by rw [Rii283.regionIIUVRect_eq_sourceSet]; exact subset_union_right) hSol hData
    (fun p hp => by
      rw [Rii283.regionIIUVRect_eq_sourceSet] at hp
      simpa only [Real.rpow_two] using (hBoot p hp).1)
    (fun p hp => by
      rw [Rii283.regionIIUVRect_eq_sourceSet] at hp
      exact (hBoot p hp).2)
  have HG' := HG uIn huG Ω2 r φ uTilde vTilde hTilde hSol hDataRI hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have HD' := HD uIn huD Ω2 r φ uTilde vTilde hTilde hSol hDataRI hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have HJ' := HJ uIn huJ Ω2 r φ uTilde vTilde hTilde hSol hDataRI hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have HF' := HF uIn huF Ω2 r φ uTilde vTilde hTilde hSol hDataRI hBoot
  have hIcont := (HX uIn huX Ω2 r φ uTilde vTilde hTilde hSol hData hBoot).2.2.2
  intro α γ γC ξ I J p hp
  have hβeq : 2 - α = β := rfl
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
    (by positivity : 0 < dl * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))).trans_le hPr.2.1.1
  have hγupper : γ p ≤ Cr * |p.1| ^ (-2 : ℝ) := by
    change Ω2 p / partialV D r p ≤ _
    have Hinv := inv_anti₀ (by positivity : 0 < |p.1| ^ (2 : ℕ))
      (show |p.1| ^ (2 : ℕ) ≤ |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ) from
        le_add_of_nonneg_left (by positivity))
    have hγbound := hPr.1.2
    simp only [Real.rpow_two] at hγbound
    have H := hγbound.trans (mul_le_mul_of_nonneg_left Hinv hgh.le)
    have HH := H.trans (mul_le_mul_of_nonneg_right (le_max_left gh Cr₀) (by positivity))
    simpa only [Real.rpow_neg (abs_nonneg p.1), Real.rpow_two] using HH
  obtain ⟨eC, heC, hnorm⟩ := (HG' p hp).1
  have hLog := outgoing_log_xi_error hc hc1 hΛ hCg.le hCr.le hSol (Or.inr hp) hp.1.2.1 hx1 hdvr
    hγupper (hPr.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right gh Cr₀) (by positivity))) heC hsmallG hnorm
  let s := uCurve c Λ p.2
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
    hc1 hΛ hp.1.2.2.2 has hCJ.le (fun t => J (t, p.2)) hJcont
    (fun t ht => HJ' (t, p.2) (hmap ⟨hp.2.1.trans ht.1, ht.2⟩)) hsmallK
  have heK' : |eK| ≤ CK * |p.1| ^ (2 - α) := by
    change |eK| ≤ (2 * (1 / (2 - α) + CJ) + 1 / (c ^ 2 + 2)) * |p.1| ^ (2 - α) at heK
    simpa only [CK, DK, hβeq] using heK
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

end CriticalCollapse.NonColl
