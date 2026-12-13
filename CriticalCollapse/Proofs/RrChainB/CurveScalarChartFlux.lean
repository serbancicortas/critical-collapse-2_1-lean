module

public import CriticalCollapse.Proofs.RrChainB.CurveScalarChartWeight
public import CriticalCollapse.Proofs.RrChainB.CurveFlux
public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.Riixi300.RiiXi

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory Riixi300 EpsChainB

/-- RR-64-A (B3) on the closed matching curve. The chart-weighted
outgoing residual and its flux are estimated on every actual outgoing
subinterval up to the upper curve endpoint. -/
theorem rr64A_curveScalarChartFlux {c L a t B : ℝ} {f : ℝ × ℝ → ℝ}
    (hc : c ≠ 0) (hx : c^2 < 1) (hL : L < 0) (hat : a ≤ t) (ht : t < 0) (hB : 0 ≤ B) :
    let x := c^2
    let m := 1/(2*(1-x))
    let α := x*(x+1)
    let δ := 2-α
    let b := 1-x
    let J := (Riid288.curveK c L)^b
    let V := fun u => negativePowerChart b (vCurve c L u)
    let P := fun z => (uCurve c L (negativePowerChart b⁻¹ z),negativePowerChart b⁻¹ z)
    let out := fun z => (2*m*|z|^(2*m-1))*f (P z)
    let C := 2*m*B*J^(-(3/2-α)/δ)
    let e := m*(4*m-1)/(6*m-1)
    15/4 ≤ m →
    ContinuousOn f ((fun u => (u,vCurve c L u)) '' Icc a t) →
    (∀ u ∈ Icc a t, |f (u,vCurve c L u)| ≤ B*|u|^(3/2-α)*|vCurve c L u|^(-1/2:ℝ)) →
    (∀ z ∈ Icc (V a) (V t), |out z| ≤ C*|z|^e) ∧
    ∀ u ∈ Icc a t, ∀ z ∈ Icc (V u) (V t),
      (∫ w in V u..z, (out w)^2) ≤ C^2*J^(2*e+1)*|u|^(2+(4*m-1)/(4*m^2)) := by
  intro x m α δ b J V P out C e hm hf hbound
  have hb : 0 < b := sub_pos.mpr hx
  have hb2 : b⁻¹ = 2*m := by
    dsimp only [b,m]
    field_simp [hb.ne']
  have hJ : 0 < J := Real.rpow_pos_of_pos (Riid288.curveK_pos c hL) _
  let hcChart := negativePowerChart_diffeomorphism hb 1
  have hChartInv := (negativePowerChart_diffeomorphism (inv_pos.mpr hb) 1).strictMonoOn
  have hV0 (u : ℝ) (hu : u < 0) : V u < 0 :=
    hcChart.mapsTo (xi_vCurve_neg_of_neg hc hL hu)
  have ha := hat.trans_lt ht
  have hMono : MonotoneOn V (Icc a t) := by
    intro u hu w hw huw
    have hu0 := hu.2.trans_lt ht
    have hw0 := hw.2.trans_lt ht
    exact hcChart.strictMonoOn.monotoneOn (xi_vCurve_neg_of_neg hc hL hu0)
      (xi_vCurve_neg_of_neg hc hL hw0)
      ((xi_vCurve_le_iff_le_uCurve hc hL hu0 (xi_vCurve_neg_of_neg hc hL hw0)).2
        ((Riid288.uCurve_vCurve (sq_pos_of_ne_zero hc) hL hw0).symm ▸ huw))
  have hCurve (u : ℝ) (hu : u < 0) : V u = -J*|u|^δ := by
    have hExp : (x+2)*b = δ := by dsimp only [δ,b,α]; ring
    dsimp only [V,negativePowerChart,J]
    rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hc),neg_neg,
      Real.mul_rpow (Riid288.curveK_pos c hL).le (by positivity),
      ← Real.rpow_mul (abs_nonneg u),hExp,neg_mul]
  have hMap (z : ℝ) (hz : z ∈ Icc (V a) (V t)) :
      P z ∈ (fun u => (u,vCurve c L u)) '' Icc a t := by
    have hz0 : z < 0 := hz.2.trans_lt (hV0 t ht)
    let y := negativePowerChart b⁻¹ z
    have hy0 : y < 0 := hcChart.mapsTo_inv hz0
    have hlo : vCurve c L a ≤ y := by
      have H := hChartInv.monotoneOn (hV0 a ha) hz0 hz.1
      rw [show negativePowerChart b⁻¹ (V a) = vCurve c L a from
        hcChart.leftInvOn (xi_vCurve_neg_of_neg hc hL ha)] at H
      exact H
    have hhi : y ≤ vCurve c L t := by
      have H := hChartInv.monotoneOn hz0 (hV0 t ht) hz.2
      rw [show negativePowerChart b⁻¹ (V t) = vCurve c L t from
        hcChart.leftInvOn (xi_vCurve_neg_of_neg hc hL ht)] at H
      exact H
    have hu0 := xi_uCurve_neg_of_neg hc hL hy0
    have hcv := Riid288.vCurve_uCurve (sq_pos_of_ne_zero hc) hL hy0
    refine ⟨uCurve c L y,⟨(xi_vCurve_le_iff_le_uCurve hc hL ha hy0).1 hlo,?_⟩,?_⟩
    · rw [← Riid288.uCurve_vCurve (sq_pos_of_ne_zero hc) hL ht]
      exact (xi_vCurve_le_iff_le_uCurve hc hL hu0 (xi_vCurve_neg_of_neg hc hL ht)).1
        (hcv.trans_le hhi)
    · exact Prod.ext rfl hcv
  have hPoint (z : ℝ) (hz : z ∈ Icc (V a) (V t)) : |out z| ≤ C*|z|^e := by
    have hz0 : z < 0 := hz.2.trans_lt (hV0 t ht)
    obtain ⟨u,hu,hEq⟩ := hMap z hz
    have hu0 := hu.2.trans_lt ht
    have hEqY : vCurve c L u = negativePowerChart b⁻¹ z := congrArg Prod.snd hEq
    have hzV : V u = z := by
      change negativePowerChart b (vCurve c L u) = z
      rw [hEqY]
      exact hcChart.rightInvOn hz0
    have hY : |vCurve c L u| = |z|^(2*m) := by
      rw [hEqY,hb2,negativePowerChart,abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hz0.le) _),abs_of_neg hz0]
    have hW : |z| = J*|u|^δ := by
      rw [← hzV,hCurve u hu0,neg_mul,abs_neg,abs_of_nonneg (by positivity)]
    have H := hbound u hu
    change (u,vCurve c L u) = P z at hEq
    rw [hEq,hY] at H
    exact rr64A_curveScalarChartWeight hm hx rfl (abs_pos.mpr hu0.ne)
      (abs_pos.mpr hz0.ne) hJ hW H
  have hNeg : ∀ z ∈ Icc (V a) (V t), z < 0 := fun _ hz => hz.2.trans_lt (hV0 t ht)
  have hy : ContinuousOn (negativePowerChart b⁻¹) (Icc (V a) (V t)) :=
    ((negativePowerChart_contDiffOn b⁻¹ 1).continuousOn).mono hNeg
  have huC : Continuous (uCurve c L) := by
    unfold uCurve
    exact (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by unfold alphaC; positivity)))).neg
  have hP : ContinuousOn P (Icc (V a) (V t)) := (huC.continuousOn.comp hy
    (fun _ _ => mem_univ _)).prodMk hy
  have hOut : ContinuousOn out (Icc (V a) (V t)) :=
    ((continuous_abs.continuousOn.rpow_const (fun z hz => Or.inl (abs_ne_zero.mpr (hNeg z hz).ne))).const_mul
      (2*m)).mul (hf.comp hP hMap)
  have hm0 : 0 < m := by linarith only [hm]
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨hPoint,?_⟩
  intro u hu z hz
  have hSub : Icc (V u) z ⊆ Icc (V a) (V t) :=
    Icc_subset_Icc (hMono ⟨le_rfl,hat⟩ hu hu.1) hz.2
  have hInt : IntervalIntegrable (fun w => (out w)^2) volume (V u) z := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hz.1]
    exact (hOut.mono hSub).pow 2
  have hCeq := hCurve u (hu.2.trans_lt ht)
  rw [hCeq]
  exact rr64A_curveFlux hm hx rfl (abs_pos.mpr (hu.2.trans_lt ht).ne) hJ hC
    (hCeq ▸ hz.1) (hz.2.trans (hV0 t ht).le) (hCeq ▸ hInt)
    (fun w hw => hPoint w (hSub (hCeq.symm ▸ hw)))

/-- Uniform constants for the real-index matching-curve flux. A positive
lower bound on the curve coefficient controls the negative powers
incurred by passing to the outgoing chart. -/
theorem rr64A_uniformCurveScalarChartFlux {N Klo Khi A : ℝ}
    (hN : 15/4 ≤ N) (hKlo : 0 < Klo) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ {c L a t : ℝ} {f : ℝ × ℝ → ℝ},
    c ≠ 0 → c^2 < 1 → L < 0 → a ≤ t → t < 0 →
    Klo ≤ Riid288.curveK c L → Riid288.curveK c L ≤ Khi →
    let x := c^2
    let m := 1/(2*(1-x))
    let α := x*(x+1)
    let b := 1-x
    let V := fun u => negativePowerChart b (vCurve c L u)
    let P := fun z => (uCurve c L (negativePowerChart b⁻¹ z),negativePowerChart b⁻¹ z)
    let out := fun z => (2*m*|z|^(2*m-1))*f (P z)
    let e := m*(4*m-1)/(6*m-1)
    15/4 ≤ m → m ≤ N →
    ContinuousOn f ((fun u => (u,vCurve c L u)) '' Icc a t) →
    (∀ u ∈ Icc a t, |f (u,vCurve c L u)| ≤ A*|u|^(3/2-α)*|vCurve c L u|^(-1/2:ℝ)) →
    (∀ z ∈ Icc (V a) (V t), |out z| ≤ C*|z|^e) ∧
    ∀ u ∈ Icc a t, ∀ z ∈ Icc (V u) (V t),
      (∫ w in V u..z, (out w)^2) ≤ C*|u|^(2+(4*m-1)/(4*m^2)) := by
  let M := max 1 (max Khi Klo⁻¹)
  let P₀ := 2*N*A*M^N
  let C := 1+P₀+P₀^2*M^(2*N+1)
  have hN0 : 0 < N := by linarith only [hN]
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hP₀ : 0 ≤ P₀ := by dsimp only [P₀]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro c L a t f hc hx hL hat ht hKl hKh x m α b V P out e hm hmN hf hbound
  let K := Riid288.curveK c L
  let J := K^b
  let δ := 2-α
  let j := -(3/2-α)/δ
  let C₀ := 2*m*A*J^j
  have hm0 : 0 < m := by linarith only [hm]
  have hK : 0 < K := Riid288.curveK_pos c hL
  have hb : 0 < b := sub_pos.mpr hx
  have hb1 : b ≤ 1 := sub_le_self _ (sq_nonneg c)
  have hJ : 0 < J := Real.rpow_pos_of_pos hK _
  have hδ : b ≤ δ := by
    change 1-c^2 ≤ 2-c^2*(c^2+1)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.le) (show 0 ≤ 1+c^2 by positivity)]
  have hδ0 := hb.trans_le hδ
  have hj : j = (1/2)/δ-1 := by
    dsimp only [j,δ]
    field_simp [show 2-α ≠ 0 from hδ0.ne']
    <;> ring
  have hMb : ∀ {T : ℝ}, 0 < T → T ≤ M → T^b ≤ M := by
    intro T hT hTM
    calc
      _ ≤ M^b := Real.rpow_le_rpow hT.le hTM hb.le
      _ ≤ M^1 := Real.rpow_le_rpow_of_exponent_le hM hb1
      _ = M := Real.rpow_one M
  have hJM : J ≤ M :=
    hMb hK (hKh.trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hJiM : J⁻¹ ≤ M := by
    dsimp only [J]
    rw [← Real.inv_rpow hK.le]
    exact hMb (inv_pos.mpr hK)
      ((inv_le_inv₀ hK hKlo).2 hKl |>.trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hjLo : -N ≤ j := by
    rw [hj]
    linarith only [hN0,hN,show 0 ≤ (1/2)/δ by positivity]
  have hjHi : j ≤ N := by
    rw [hj]
    have hmb : m*b = 1/2 := by
      dsimp only [m,b]
      field_simp [show 1-x ≠ 0 from hb.ne']
      <;> ring
    have hInv : (1/2)/δ ≤ m := (div_le_iff₀ hδ0).2
      (hmb.symm.trans_le (mul_le_mul_of_nonneg_left hδ hm0.le))
    linarith only [hmN,hInv]
  have hjM : J^j ≤ M^N := by
    by_cases hj₀ : 0 ≤ j
    · exact (Real.rpow_le_rpow hJ.le hJM hj₀).trans (Real.rpow_le_rpow_of_exponent_le hM hjHi)
    · have hj' : 0 ≤ -j := neg_nonneg.mpr (le_of_not_ge hj₀)
      rw [show J^j = J⁻¹^(-j) by rw [Real.inv_rpow hJ.le,Real.rpow_neg hJ.le,inv_inv]]
      exact (Real.rpow_le_rpow (inv_nonneg.mpr hJ.le) hJiM hj').trans
        (Real.rpow_le_rpow_of_exponent_le hM (neg_le.mp hjLo))
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₀P : C₀ ≤ P₀ := by dsimp only [C₀,P₀]; gcongr
  have he0 : 0 ≤ e := by
    dsimp only [e]
    exact div_nonneg (mul_nonneg hm0.le (by linarith only [hm])) (by linarith only [hm])
  have heN : e ≤ N := by
    refine le_trans ?_ hmN
    dsimp only [e]
    apply (div_le_iff₀ (show 0 < 6*m-1 by linarith only [hm])).2
    nlinarith only [sq_nonneg m]
  have hJM' : J^(2*e+1) ≤ M^(2*N+1) :=
    (Real.rpow_le_rpow hJ.le hJM (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hM (by linarith only [heN]))
  have hPointC : C₀ ≤ C := by
    apply hC₀P.trans
    dsimp only [C]
    linarith only [show 0 ≤ P₀^2*M^(2*N+1) by positivity]
  have hFluxC : C₀^2*J^(2*e+1) ≤ C := by
    calc
      _ ≤ P₀^2*M^(2*N+1) := by gcongr
      _ ≤ _ := by dsimp only [C]; linarith only [hP₀]
  -- Both coefficients have been bounded before choosing the curve point.
  obtain ⟨hPoint,hFlux⟩ := rr64A_curveScalarChartFlux hc hx hL hat ht hA hm hf hbound
  constructor
  · intro z hz
    exact (hPoint z hz).trans (mul_le_mul_of_nonneg_right hPointC (by positivity))
  · intro u hu z hz
    exact (hFlux u hu z hz).trans (mul_le_mul_of_nonneg_right hFluxC (by positivity))

end CriticalCollapse.RrChainB
