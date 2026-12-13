module

public import CriticalCollapse.Proofs.Prio12.FirstStripTestPastRadius
public import CriticalCollapse.Proofs.Rii295.BootstrapInitial

@[expose] public section
namespace CriticalCollapse.Prio12
open Set Geom NCData Elem Rrx294 RrChainC

/-- RR-64-B1, L.1542–1546 and L.1606. The logarithmic datum gives the
relative and half-size absolute lapse bounds on the closed matching
segment of the same covered test past. The standing datum constant A
is fixed before the cone cutoff. -/
theorem rr64b1_matchingLapse {n : ℕ} (hn : 4 ≤ n) {c Λ A : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ))) (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioc (0:ℝ) (1/16), ∀ X : ℝ,
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let β := 2-alphaC d
      let S := firstStrip c Λ uIn eps
      ∀ (D Gpast : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      let γ := Model2.renormLapse D Ω r
      IsBPast (kM uIn t X) Gpast → S ⊆ kM uIn t X → Gpast ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ u ∈ Icc uIn t,
        let z := (u,vCurve d Λ u)
        |r z-(z.2-u)/2| ≤ A*|u|^3 ∧
        |partialU D r z+1/2| ≤ A*|u|^2 ∧
        |Real.log (γ z/(4*|Λ|⁻¹*|u|^(-alphaC d)))| ≤ A*|u|^β) →
      (∀ p ∈ S ∩ Gpast,
        |γ p-gammaA d Λ p| ≤ |p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
        |partialV D r p-dvRA d Λ p| ≤ |p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a))) →
      ∀ p ∈ S ∩ Gpast, p.2 = vCurve d Λ p.1 →
        |γ p/gammaA d Λ p-1| ≤ (2*A)*|p.1|^β ∧
        |γ p/gammaA d Λ p-1| ≤ (1/2)*|p.1|^(β/2) ∧
        |γ p-gammaA d Λ p| ≤ (1/2)*|p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ := by
  obtain ⟨Ug,hUg,M,hM,_,_,_,_,H⟩ := rr64b1_testPastGeometry n c Λ A hn hc hΛ hA
  let σ := min 1 (1/(4*(M+1)*A))
  have hσ : 0 < σ := lt_min one_pos (by positivity)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let U := min Ug (σ^(2*(n:ℝ)))
  refine ⟨U,lt_min hUg (Real.rpow_pos_of_pos hσ _),?_⟩
  intro uIn hu eps he X t d a β S D Gpast Ω r φ γ hPast hSP hSub hSol hCurve hWeak p hp hpv
  have huG : uIn ∈ Ico (-Ug) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have hRows := H eps he uIn huG X D Gpast Ω r φ hPast hSP hSub hSol
    (fun u hu => ⟨(hCurve u hu).1,(hCurve u hu).2.1⟩) hWeak p hp
  obtain ⟨hc₀,hc₁⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.1.le he.2
  have haLo : (3/4:ℝ) ≤ a := hShift.2.2.2.1.le
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le haLo)
  have haHi : a ≤ 1-1/(2*(n:ℝ)) := by
    have h := hShift.2.2.2.2.1
    change d^2 ≤ c^2 at h
    convert h using 1
    rw [hc]
    field_simp
  have hGap : (2*(n:ℝ))⁻¹ ≤ 1-a := by
    simpa only [one_div] using
      (show 1/(2*(n:ℝ)) ≤ 1-a by linarith only [haHi])
  have ha1 : a ≤ 1 := by linarith only [hGap, inv_nonneg.mpr (show 0 ≤ 2*(n:ℝ) by positivity)]
  have hβ : (2*(n:ℝ))⁻¹ ≤ β/2 := by
    change _ ≤ (2-a*(a+1))/2
    nlinarith only [hGap,mul_nonneg (sub_nonneg.mpr ha1) (show 0 ≤ a by positivity)]
  have hpI : p.1 ∈ Icc uIn t := ⟨hp.1.1.1,hp.1.1.2.1⟩
  have hp₀ := hpI.2.trans_lt (uEps_neg he.1)
  have hx := abs_pos.mpr hp₀.ne
  have hxU : |p.1| ≤ U := by
    rw [abs_of_neg hp₀]
    exact neg_le.mp (hu.1.trans hpI.1)
  have hxσ := hxU.trans (min_le_right _ _)
  have hx1 := hxσ.trans (Real.rpow_le_one hσ.le (min_le_left _ _) (by positivity))
  let s := |p.1|^(β/2)
  have hs : s ≤ σ := calc
    _ ≤ |p.1|^((2*(n:ℝ))⁻¹) := Real.rpow_le_rpow_of_exponent_ge hx hx1 hβ
    _ ≤ (σ^(2*(n:ℝ)))^((2*(n:ℝ))⁻¹) := Real.rpow_le_rpow hx.le hxσ (by positivity)
    _ = σ := by rw [← Real.rpow_mul hσ.le,mul_inv_cancel₀ (by positivity),Real.rpow_one]
  have hs₀ : 0 < s := Real.rpow_pos_of_pos hx _
  have hs₁ := hs.trans (min_le_left _ _)
  have hAbsorb : (2*(M+1)*A)*s ≤ 1/2 := calc
    _ ≤ (2*(M+1)*A)*(1/(4*(M+1)*A)) :=
      mul_le_mul_of_nonneg_left (hs.trans (min_le_right _ _)) (by positivity)
    _ = _ := by field_simp; ring
  have hTwo : 2*A*s ≤ 1/2 := by
    nlinarith only [hAbsorb, mul_nonneg hM.le (mul_nonneg hA.le hs₀.le)]
  have hSplit : |p.1|^β = s*s := by
    dsimp [s]
    rw [← Real.rpow_add hx,show β/2+β/2=β by ring]
  have hSmall : A*|p.1|^β ≤ 1 := by
    rw [hSplit,← mul_assoc]
    have hAs : A*s ≤ 1/4 := by linarith only [hTwo]
    exact (mul_le_mul hAs hs₁ hs₀.le (by norm_num)).trans (by norm_num)
  have hpEq : (p.1,vCurve d Λ p.1) = p := Prod.ext rfl hpv.symm
  have hγaEq : gammaA d Λ p = 4*|Λ|⁻¹*|p.1|^(-alphaC d) := by
    rw [← hpEq]
    exact (Rii295.gammaA_on_curveC hd hΛ hp₀).2
  have hγa : 0 < gammaA d Λ p := by
    rw [hγaEq]
    exact mul_pos (mul_pos (by norm_num) (inv_pos.mpr (abs_pos.mpr hΛ.ne)))
      (Real.rpow_pos_of_pos hx _)
  have hγpos : 0 < γ p := div_pos (hSol.2.2.2.2.2.1 p (hSub hp.2)) hRows.1.1
  have hlog := (hCurve p.1 hpI).2.2
  rw [hpEq,← hγaEq] at hlog
  have hRel : |γ p/gammaA d Λ p-1| ≤ (2*A)*|p.1|^β := by
    have h := Real.abs_exp_sub_one_le (hlog.trans hSmall)
    rw [Real.exp_log (div_pos hγpos hγa)] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hlog (by norm_num)).trans_eq (by ring))
  let W := (|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹
  have hWeak' : |γ p-gammaA d Λ p| ≤ s*W := (hWeak p hp).1
  have hγW : γ p ≤ M*W := hRows.1.2.2.1
  have hγaW : gammaA d Λ p ≤ (M+1)*W := by
    have hW : 0 ≤ W := by dsimp [W]; positivity
    linarith only [(abs_le.mp hWeak').1,hγW,mul_le_mul_of_nonneg_right hs₁ hW]
  refine ⟨hRel,hRel.trans ?_,?_⟩
  · rw [hSplit,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hTwo hs₀.le
  calc
    |γ p-gammaA d Λ p| = |γ p/gammaA d Λ p-1| * gammaA d Λ p := by
      calc
        _ = |(γ p/gammaA d Λ p-1)*gammaA d Λ p| := by
          rw [sub_mul,div_mul_cancel₀ _ hγa.ne',one_mul]
        _ = _ := by rw [abs_mul,abs_of_pos hγa]
    _ ≤ ((2*A)*|p.1|^β)*((M+1)*W) :=
      mul_le_mul hRel hγaW hγa.le (by positivity)
    _ = ((2*(M+1)*A)*s)*(s*W) := by rw [hSplit]; ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hAbsorb
        (show 0 ≤ s*W by dsimp [W]; positivity)

end CriticalCollapse.Prio12
