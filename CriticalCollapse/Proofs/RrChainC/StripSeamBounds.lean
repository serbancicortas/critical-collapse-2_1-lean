module

public import CriticalCollapse.Proofs.RrChainC.StripGammaDatum
public import CriticalCollapse.Proofs.RrChainC.StripBootstrapCutoff
public import CriticalCollapse.Proofs.RrChainC.ZeroOrderSourceGeometry
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Elem NCData Rrx294 RrChainA

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.2–2.3, §2.7(d)):
the numerical first-strip seam rows imply the four incoming bounds
required by the second-strip assembly. The common coefficient and
smallness threshold are independent of epsilon. The old lapse
comparison is used both on the seam and at its outgoing corner. -/
theorem strip2B_seamBounds {n : ℕ} (hn : 4 ≤ n) {Λ A : ℝ}
    (hΛ : Λ < 0) (hA : 1 ≤ A) :
    let a := (2*(n : ℝ)-1)/(2*(n : ℝ))
    let rho := 2-a*(a+1)
    ∃ U > 0, U ≤ 1 ∧ ∃ C > 0,
      ∀ {c eps u : ℝ}, c^2 = a → 0 < eps → eps ≤ 1/16 →
      -U ≤ u → u ≤ uEps eps →
      ∀ {r ru pu γ : ℝ} {gEnd : ℝ → ℝ},
        let b := (cEps c eps)^2
        let v := epsilonSeam c Λ eps
        let V := epsilonVSeam n c Λ eps
        0 < γ → 0 < gEnd V →
        |r-|u|/2| ≤ A*|u|^(b+2) →
        |ru+1/2| ≤ A*|u|^2 →
        abs (pu-cEps c eps/|u|) ≤ A*|u|^(1-alphaEps c eps) →
        |γ/gammaA (cEps c eps) Λ (u,v)-1| ≤ A*|u|^(2-alphaEps c eps) →
        |gEnd V/gammaA (cEps c eps) Λ (uEps eps,v)-1| ≤
          A*|uEps eps|^(2-alphaEps c eps) →
        |pu| ≤ C*|u|^(-1 : ℝ) ∧
        |r-|u|/2| ≤ C*|u|^(a+2) ∧ |ru+1/2| ≤ C*|u|^2 ∧
        |Real.log (γ/stripGammaA Λ b (uEps eps) gEnd (u,V))| ≤ C*|u|^rho := by
  intro a rho
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : 0 < 2*(n : ℝ) := by positivity
  have ha0 : (7/8 : ℝ) ≤ a := (le_div_iff₀ hn2).mpr (by linarith only [hnR])
  have ha1 : a < 1 := (div_lt_iff₀ hn2).mpr (by linarith)
  have hρ : 0 < rho := by
    change 0 < 2-a*(a+1)
    nlinarith only [ha1,mul_pos (sub_pos.mpr ha1) (show 0 < a+2 by linarith only [ha0])]
  obtain ⟨U,hU,hU1,HU⟩ := strip2B_uniformRemainders
    (fun _ : Unit => A) (fun _ => rho) (fun _ => hρ) (by norm_num : (0 : ℝ) < 1/2)
  let C := 4*A+rho⁻¹+1
  have hC4 : 4*A ≤ C := by dsimp only [C]; linarith only [inv_pos.mpr hρ]
  have hCa : A+1 ≤ C := by dsimp only [C]; linarith only [hA,inv_pos.mpr hρ]
  have hCγ : 4*A+rho⁻¹ ≤ C := by dsimp only [C]; linarith
  refine ⟨U,hU,hU1,C,by linarith only [hA,hCa],?_⟩
  intro c eps u hc he he16 huU hu r ru pu γ gEnd b v V hγ hOut hr hru hpu hg hCorner
  have hEnd := uEps_neg he
  have hu0 := hu.trans_lt hEnd
  have huPos := abs_pos.mpr hu0.ne
  have htPos := abs_pos.mpr hEnd.ne
  have htu : |uEps eps| ≤ |u| := by rw [abs_of_neg hEnd,abs_of_neg hu0]; linarith only [hu]
  have huAbs : |u| ≤ U := by rw [abs_of_neg hu0]; linarith only [huU]
  have hu1 := huAbs.trans hU1
  have ht1 := htu.trans hu1
  have hshift := rrP_parameterShifts (hc.symm ▸ ha0) (hc.symm ▸ ha1) he.le he16
  have hb0 : 0 < b := by linarith only [hshift.2.2.2.1]
  have hb1 : b ≤ 1 := hshift.2.2.2.2.1.trans (hc.trans_le ha1.le)
  have hρe : rho ≤ 2-alphaEps c eps := by
    change 2-a*(a+1) ≤ 2-alphaEps c eps
    rw [← hc]
    linarith only [hshift.2.2.2.2.2.1]
  have hα : alphaC (cEps c eps) = alphaEps c eps := rfl
  have hρe0 : 0 < 2-alphaC (cEps c eps) := by rw [hα]; exact hρ.trans_le hρe
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp hb0
  have hv : v < 0 := vCurveEps_neg c Λ eps (uEps eps) hΛ hce hEnd
  have hInv : uCurve (cEps c eps) Λ v = uEps eps := by
    change uCurve (cEps c eps) Λ (vCurveEps c Λ eps (uEps eps)) = uEps eps
    rw [Eps290.vCurveEps_eq_vCurve]
    exact Riid288.uCurve_vCurve hb0 hΛ hEnd
  have small {t y : ℝ} (ht : 0 < t) (htU : t ≤ U)
      (hrel : |y-1| ≤ A*t^(2-alphaEps c eps)) :
      |Real.log y| ≤ 2*A*t^(2-alphaEps c eps) := by
    have hhalf := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht
      (htU.trans hU1) hρe) (zero_le_one.trans hA)).trans (HU t ⟨ht.le,htU⟩ ())
    exact (strip2B_logOfRelativeBound (hrel.trans hhalf)).trans
      (by nlinarith only [hrel])
  have hLog := strip2B_incomingGammaDatum hv hu hEnd hInv hρe0 hγ hOut
    (show 0 ≤ 2*A by linarith only [hA])
    (by rw [hα]; exact small huPos huAbs hg)
    (by rw [hα]; exact small htPos (htu.trans huAbs) hCorner)
  have hLog' : |Real.log (γ/stripGammaA Λ b (uEps eps) gEnd (u,V))| ≤ C*|u|^rho := by
    apply hLog.trans
    rw [hα]
    have hc' : 2*(2*A)+(2-alphaEps c eps)⁻¹ ≤ C := calc
      _ ≤ 4*A+rho⁻¹ := by
        have hi := inv_anti₀ hρ hρe
        linarith only [hi]
      _ ≤ C := hCγ
    exact mul_le_mul hc' (Real.rpow_le_rpow_of_exponent_ge huPos hu1 hρe)
      (by positivity) (by linarith only [hCa,hA])
  have hce1 : |cEps c eps| ≤ 1 := by
    apply (abs_le.mpr ?_ : |cEps c eps| ≤ (1 : ℝ))
    constructor <;> nlinarith only [hb1, sq_nonneg (cEps c eps-1), sq_nonneg (cEps c eps+1)]
  have hpu' : |pu| ≤ C*|u|^(-1 : ℝ) := calc
    _ ≤ abs (pu - cEps c eps/|u|)+ abs (cEps c eps/|u|) := by
      have hh := abs_add_le (pu-cEps c eps/|u|) (cEps c eps/|u|)
      rwa [sub_add_cancel] at hh
    _ ≤ A*|u|^(-1 : ℝ)+|u|^(-1 : ℝ) := by
      apply add_le_add
      · apply hpu.trans
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge huPos hu1
          (by linarith only [hρe,hρ])) (zero_le_one.trans hA)
      · rw [abs_div,abs_abs,Real.rpow_neg_one]
        simpa only [one_div] using (div_le_div_iff_of_pos_right huPos).mpr hce1
    _ ≤ _ := by
      simpa only [add_mul,one_mul] using
        mul_le_mul_of_nonneg_right hCa (Real.rpow_nonneg (abs_nonneg u) (-1 : ℝ))
  refine ⟨hpu',?_,hru.trans (mul_le_mul_of_nonneg_right (by linarith only [hCa]) (sq_nonneg _)),hLog'⟩
  have hR := (strip2Z0_sourcePower hn hc he he16 htu hu1 2).2
  change |u|^(b+2) ≤ 4*|u|^(c^2+2) at hR
  rw [hc] at hR
  exact hr.trans ((mul_le_mul_of_nonneg_left hR (zero_le_one.trans hA)).trans
    (by rw [← mul_assoc,mul_comm A 4]; exact mul_le_mul_of_nonneg_right hC4 (by positivity)))

end CriticalCollapse.RrChainC
