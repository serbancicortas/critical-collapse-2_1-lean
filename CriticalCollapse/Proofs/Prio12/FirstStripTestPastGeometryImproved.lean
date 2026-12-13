module

public import CriticalCollapse.Proofs.Prio12.FirstStripTestPastLapseClosed

@[expose] public section
namespace CriticalCollapse.Prio12
open Set Geom NCData Elem Rrx294 Riixi300 RrChainC

/-- RR-64-B1, L.1582–1640. The weak geometric sublevels, matching
data, and scalar bulk give the improved lapse and outgoing-radius
estimates on the same entire covered test past. -/
theorem rr64b1_testPastGeometryImproved {n : ℕ} (hn : 4 ≤ n) {c Λ A Cφ : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ))) (hΛ : Λ < 0)
    (hA : 0 < A) (hCφ : 0 ≤ Cφ) :
    ∃ U > 0, ∃ Cγ > 0, ∃ Cr > 0, ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioc (0:ℝ) (1/16), ∀ X : ℝ,
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let β := 2-alphaC d
      let S := firstStrip c Λ uIn eps
      ∀ (D Gpast : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      let γ := Model2.renormLapse D Ω r
      let θ := Model2.renormDvPhi D r φ
      IsBPast (kM uIn t X) Gpast → S ⊆ kM uIn t X → Gpast ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ u ∈ Icc uIn t,
        let z := (u,vCurve d Λ u)
        |r z-(z.2-u)/2| ≤ A*|u|^3 ∧
        |partialU D r z+1/2| ≤ A*|u|^2 ∧
        |partialV D r z-1/2| ≤ A*|u|^β ∧
        abs (θ z^2*partialV D r z-a/|z.2|) ≤ A*(|u|^β*|z.2|^(-1:ℝ)) ∧
        |Real.log (γ z/(4*|Λ|⁻¹*|u|^(-alphaC d)))| ≤ A*|u|^β) →
      (∀ p ∈ S ∩ Gpast,
        |γ p-gammaA d Λ p| ≤ |p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
        |partialV D r p-dvRA d Λ p| ≤ |p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a))) →
      (∀ p ∈ S ∩ Gpast,
        (∫ u in p.1..uCurve d Λ p.2, ∫ v in vCurve d Λ u..p.2,
          |partialU D φ (u,v)*partialV D φ (u,v)|) ≤ Cφ*|p.1|^β) →
      ∀ p ∈ S ∩ Gpast,
        |γ p/gammaA d Λ p-1| ≤ Cγ*|p.1|^β ∧
        |γ p/gammaA d Λ p-1| ≤ (1/2)*|p.1|^(β/2) ∧
        |γ p-gammaA d Λ p| ≤ (1/2)*|p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
        (∃ e : ℝ, |e| ≤ Cr*|p.1|^β ∧ partialV D r p = dvRA d Λ p*(1+e)) ∧
        |partialV D r p/dvRA d Λ p-1| ≤ (1/2)*|p.1|^(β/2) ∧
        |partialV D r p-dvRA d Λ p| ≤ (1/2)*|p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a)) := by
  obtain ⟨hc₀,hc₁⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  obtain ⟨UG,hUG,M,hM,_,_,_,_,HG⟩ := rr64b1_testPastGeometry n c Λ A hn hc hΛ hA
  obtain ⟨UL,hUL,Cγ,hCγ,HL⟩ := rr64b1_testPastLapseClosed hn hc hΛ hA hCφ
  obtain ⟨UR,hUR,Cr,hCr,HR⟩ := rr64b1_testPastRadiusImprovement hc₁ hΛ hA.le hM.le hCγ.le
  let U := min 1 (min UG (min UL UR))
  refine ⟨U,lt_min one_pos (lt_min hUG (lt_min hUL hUR)),Cγ,hCγ,Cr,hCr,?_⟩
  intro uIn hu eps he X t d a β S D Gpast Ω r φ γ θ hPast hSP hSub hSol hCurve hWeak hBulk
  have hu' (u : ℝ) (h : U ≤ u) : uIn ∈ Ico (-u) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have hG := HG eps he uIn (hu' UG ((min_le_right _ _).trans (min_le_left _ _))) X D Gpast Ω r φ
    hPast hSP hSub hSol (fun u hu => ⟨(hCurve u hu).1,(hCurve u hu).2.1⟩) hWeak
  have hL := HL uIn (hu' UL ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) eps he X
    D Gpast Ω r φ hPast hSP hSub hSol
    (fun u hu => ⟨(hCurve u hu).1,(hCurve u hu).2.1,(hCurve u hu).2.2.2⟩) hWeak hBulk
  have ha : (3/4:ℝ) ≤ d^2 :=
    (rrP_parameterShifts hc₀ hc₁ he.1.le he.2).2.2.2.1.le
  have hR := HR uIn (hu' UR ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) eps
    ⟨he.1,he.2.trans (by norm_num)⟩ X ha D Gpast Ω r φ hPast hSP hSub hSol
    (fun u hu => (hCurve u hu).2.2.1) (fun p hp => (hG p hp).1.1)
    (fun p hp => by
      have h := (hG p hp).1.2.1
      rw [abs_of_neg (hp.1.1.2.1.trans_lt (uEps_neg he.1)),
        show r p-(-p.1)/2 = r p+p.1/2 by ring] at h
      simpa only [abs_of_neg (hp.1.1.2.1.trans_lt (uEps_neg he.1))] using h)
    (fun p hp => by
      have hγa : gammaA d Λ p ≠ 0 := by
        intro hz
        have h := (hL p hp).2.1
        rw [hz,div_zero,zero_sub,abs_neg,abs_one] at h
        have hShift := rrP_parameterShifts hc₀ hc₁ he.1.le he.2
        have ha₁ : d^2 < 1 := hShift.2.2.2.2.1.trans_lt hc₁
        have hβ := (Riid288.curveC_exponents ha ha₁).2.1
        have hIn₁ : U ≤ 1 := min_le_left _ _
        have hp₀ := hp.1.1.2.1.trans_lt (uEps_neg he.1)
        have hpU : |p.1| ≤ U := by
          rw [abs_of_neg hp₀]
          exact neg_le.mp (hu.1.trans hp.1.1.1)
        have hs := Real.rpow_le_one (abs_nonneg p.1) (hpU.trans hIn₁)
          (show 0 ≤ β/2 from div_nonneg hβ.le (by norm_num))
        nlinarith only [h,hs]
      refine ⟨γ p/gammaA d Λ p-1,(hL p hp).1,?_⟩
      rw [show 1+(γ p/gammaA d Λ p-1) = γ p/gammaA d Λ p by ring]
      change γ p = gammaA d Λ p*(γ p/gammaA d Λ p)
      rw [mul_comm,div_mul_cancel₀ _ hγa])
  intro p hp
  obtain ⟨hStrong,hHalf,hAbs⟩ := hL p hp
  exact ⟨hStrong,hHalf,hAbs,hR p hp⟩

end CriticalCollapse.Prio12
