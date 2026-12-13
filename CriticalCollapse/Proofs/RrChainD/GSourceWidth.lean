module

public import CriticalCollapse.Proofs.RrChainD.GSourceChart
public import CriticalCollapse.Proofs.RrChainC.ComparabilityClosed
public import CriticalCollapse.Proofs.RrChainC.DTAdmissibility
public import CriticalCollapse.Proofs.RrChainC.StripSourceWidth

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem GammaCe RrChainC Rrx294

/-- STRIP2-CLOSE §§3.2 and 4.2 and arXiv v1 L.2745–2748. The landed
coordinate comparisons and seam estimate supply both analytic width
inequalities on the actual closed strip, plus the inverse Jacobian
and inverse coordinate bounds used on the outgoing cone. The constants
and cutoffs precede the cone and the perturbation. -/
theorem strip2G_actualWidth (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧ ∃ B ≥ (1 : ℝ), ∃ K ≥ (1 : ℝ),
    ∀ c eps uIn V0 : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ epsB → uIn ∈ Ico (-U) 0 → uIn ≤ uEps eps → 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.OmegaSq (uEps eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
          D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
      let T := |uEps eps|
      let vE := epsilonVSeam n c Λ eps
      let w := tildeV eps (c^2) T
        (fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x))
      let wE := w vE
      wE < 0 ∧ |wE| ≤ 1 ∧
      |wE| ≤ K*T^((c^2+2)/(2*(n : ℝ))) ∧
      |wE|^((n : ℝ)/(c^2+2)) ≤ K*T^((1 : ℝ)/2) ∧
      ∀ V ∈ Icc vE 0,
        |V| ≤ 1 ∧ |V| ≤ K*T^((c^2+2)/(2*(n : ℝ))) ∧
        |V|^((n : ℝ)/(c^2+2)) ≤ K*T^((1 : ℝ)/2) ∧
        Real.exp (-coneLogJacobian E (c^2) V) ≤ B ∧ |V| ≤ B*|w V| := by
  obtain ⟨UC,hUC,A,hA,Hcmp⟩ := tildeVComparability n hn Λ hΛ
  obtain ⟨K0,hK0,epsB,hepsB,hepsB1,Hwidth⟩ := strip2B_sourceWidth hn hΛ
  let q := (2*(n : ℝ)-1)/(2*(n : ℝ))
  let p := (q+2)/(2*(n : ℝ))
  let B := A*4^(3 : ℝ)
  let C := 4*A*K0
  let K := max C (C^((n : ℝ)/(q+2)))
  let U := min UC (min 1 (C^(-p⁻¹)))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by positivity)
  have hp : 0 < p := by dsimp [p]; positivity
  have hC : 1 ≤ C := by
    dsimp [C]
    calc
      1 ≤ A*K0 := by simpa using mul_le_mul hA hK0 (by norm_num) (by linarith)
      _ ≤ 4*A*K0 := by nlinarith [mul_nonneg (show 0 ≤ A by linarith) (show 0 ≤ K0 by linarith)]
  have hC0 : 0 < C := one_pos.trans_le hC
  have hB : 1 ≤ B := by
    dsimp [B]
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num,Real.rpow_natCast]
    norm_num
    linarith
  refine ⟨U,lt_min hUC (lt_min one_pos (Real.rpow_pos_of_pos hC0 _)),
    (min_le_right _ _).trans (min_le_left _ _),epsB,hepsB,hepsB1,B,hB,K,
    hC.trans (le_max_left _ _),?_⟩
  intro c eps uIn V0 hc he heB huIn hu hV0 D E S hsol hdata hr hΩ T vE w wE
  have ha := Phia285.canonicalParameter_bounds hn hc
  have hcq : c^2 = q := hc
  have hT : 0 < T := abs_pos.mpr (uEps_neg he).ne
  have hTsmall : T ≤ C^(-p⁻¹) := by
    dsimp [T]
    rw [abs_of_neg (uEps_neg he)]
    have hU : U ≤ C^(-p⁻¹) := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [huIn.1,hu,hU]
  have hVC : vE < 0 := (RrChainA.rrP_actualVSeamUnit D E he).1
  have hcomp := Hcmp c eps uIn V0 hc he (by linarith only [heB,hepsB1])
    ⟨by linarith only [huIn.1,min_le_left UC (min 1 (C^(-p⁻¹)))],huIn.2⟩
    hu hV0 D E hsol hdata hr hΩ
  obtain ⟨_,_,hwidth⟩ := Hwidth c eps hc he heB
  change |vE| ≤ K0*T^((c^2+2)/(2*(n : ℝ))) at hwidth
  have hW : |wE| ≤ C*T^((c^2+2)/(2*(n : ℝ))) :=
    ((hcomp vE ⟨le_rfl,hVC.le⟩).2.2.2.trans
      (mul_le_mul_of_nonneg_left hwidth (by positivity))).trans_eq (by dsimp [C]; ring)
  have hw0 : w 0 = 0 := by simp [w,tildeV]
  have hwneg : wE < 0 := by
    rw [← hw0]
    exact (strip2G_actualChartC4 (a := c^2) E hVC hV0).strictMonoOn
      ⟨le_rfl,hVC.le⟩ ⟨hVC.le,le_rfl⟩ hVC
  have hadm : C*T^((c^2+2)/(2*(n : ℝ))) ≤ 1 := by
    rw [hcq]
    change C*T^p ≤ 1
    calc
      _ ≤ C*(C^(-p⁻¹))^p := by gcongr
      _ = 1 := by
        rw [← Real.rpow_mul hC0.le,show -p⁻¹*p = -1 by field_simp,
          Real.rpow_neg_one,mul_inv_cancel₀ hC0.ne']
  have hpower {W : ℝ} (hW0 : 0 ≤ W) (hW : W ≤ C*T^((c^2+2)/(2*(n : ℝ)))) :
      W^((n : ℝ)/(c^2+2)) ≤ K*T^((1 : ℝ)/2) := by
    have H := strip2Dt_widthFromStrip hC0.le hT.le hW0 (by positivity : 0 < c^2+2)
      (by positivity : 0 < (n : ℝ)) hW
    rw [hcq] at H ⊢
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine ⟨hwneg,hW.trans hadm,hW.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hpower (abs_nonneg _) hW,?_⟩
  intro V hV
  have hx := hcomp V hV
  have hV1 := (abs_le_abs_of_nonpos hV.2 hV.1).trans (RrChainA.rrP_actualVSeamUnit D E he).2
  have hWV := (abs_le_abs_of_nonpos hV.2 hV.1).trans hwidth
  have hCV : |V| ≤ C*T^((c^2+2)/(2*(n : ℝ))) :=
    hWV.trans (mul_le_mul_of_nonneg_right (by
      dsimp [C]
      have hh : 1 ≤ 4*A := by linarith
      exact le_mul_of_one_le_left (by linarith) hh) (by positivity))
  have hlow : 0 < A⁻¹*(4 : ℝ)^(-(c^2+2)) := by positivity
  have hBinv : (A⁻¹*(4 : ℝ)^(-(c^2+2)))⁻¹ ≤ B := by
    rw [mul_inv_rev,Real.rpow_neg (by norm_num),inv_inv,inv_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (by linarith [ha.2.1])) (by positivity)
  have hpw : derivWithin w (Icc vE 0) V = Real.exp (coneLogJacobian E (c^2) V) := by
    have H := strip2G_actualChart_eq_integral (a := c^2) E hV0
    change derivWithin w (Icc vE 0) V = _
    rw [derivWithin_congr H (H hV)]
    exact (RrChainB.rrF1ChDef_hasDerivWithinAt
      ((strip2G_actualLogJacobianC3 (a := c^2) E).continuousOn.mono
        (Icc_subset_Icc le_rfl hV0)) hV).derivWithin (uniqueDiffOn_Icc hVC _ hV)
  refine ⟨hV1,hCV.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hpower (abs_nonneg _) hCV,?_,?_⟩
  · rw [Real.exp_neg,← hpw]
    exact (inv_anti₀ hlow hx.1).trans hBinv
  · calc
      |V| = (A⁻¹*(4 : ℝ)^(-(c^2+2)))⁻¹*(A⁻¹*(4 : ℝ)^(-(c^2+2))*|V|) := by
        rw [← mul_assoc,inv_mul_cancel₀ hlow.ne',one_mul]
      _ ≤ (A⁻¹*(4 : ℝ)^(-(c^2+2)))⁻¹*|w V| :=
        mul_le_mul_of_nonneg_left hx.2.2.1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hBinv (abs_nonneg _)

end CriticalCollapse.RrChainD
