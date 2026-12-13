module

public import CriticalCollapse.Proofs.RrChainB.OutgoingPowerCalculus
public import CriticalCollapse.Proofs.GarfExact.Exact

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- Graph node RR-64-B1 (B1-ΩV), RR64B-CLOSE §4.4. Multiplying
the Garfinkle lapse by the power-chart Jacobian cancels its singular
logarithmic derivative. The remaining derivative has the required
curve weight down to the endpoints of the negative closed fibre. -/
theorem rr64B1_garfinkleChartLapse {c m u a b : ℝ}
    (hu : u < 0) (hab : a < b) (hb : b < 0) (hm : 0 < m)
    (hc : c^2 ≤ 1) (hIndex : 2*m*(1-c^2) = 1) {V : ℝ} (hV : V ∈ Icc a b) :
    let G := fun t => GarfExact.logLapse c (u,outgoingPowerInverse m t)+
      Real.log (2*m*|t|^(2*m-1))
    DifferentiableWithinAt ℝ G (Icc a b) V ∧
    |derivWithin G (Icc a b) V| ≤ (4*m)*|V|^(m-1)*|u|^(-(1/2):ℝ) := by
  intro G
  let U := |u|
  let K := Real.log (2*m)+c^2*Real.log U-2*c^2*Real.log 4
  let F := fun t : ℝ => Real.log (1+(-t)^m/Real.sqrt U)
  have hU : 0 < U := abs_pos.mpr hu.ne
  have hS : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU
  have hExpand : EqOn G (fun t => K+4*c^2*F t) (Icc a b) := by
    intro t ht
    have ht₀ := ht.2.trans_lt hb
    let W := -t
    have hW : 0 < W := neg_pos.mpr ht₀
    have hWm : 0 < W^m := Real.rpow_pos_of_pos hW _
    have hA : 0 < 1+W^m/Real.sqrt U := by positivity
    have hs : Real.sqrt (W^(2*m)) = W^m := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hW.le,show 2*m*(1/2:ℝ) = m by ring]
    have hbase : GarfExact.base (u,outgoingPowerInverse m t) =
        (Real.sqrt U)*(1+W^m/Real.sqrt U)^2/(4*W^m) := by
      unfold GarfExact.base GarfExact.a GarfExact.b outgoingPowerInverse
      simp only [neg_neg,← abs_of_neg hu]
      change (Real.sqrt U+Real.sqrt (W^(2*m)))^2/(4*Real.sqrt U*Real.sqrt (W^(2*m))) = _
      rw [hs]
      field_simp
    have hlog : Real.log (Real.sqrt U) = (1/2:ℝ)*Real.log U := by
      rw [Real.sqrt_eq_rpow,Real.log_rpow hU]
    have hCancel : 2*m-1 = 2*c^2*m := by nlinarith only [hIndex]
    dsimp only [G,GarfExact.logLapse,K,F]
    rw [hbase,abs_of_neg ht₀]
    change 2*c^2*Real.log (Real.sqrt U*(1+W^m/Real.sqrt U)^2/(4*W^m))+
      Real.log (2*m*W^(2*m-1)) =
      Real.log (2*m)+c^2*Real.log U-2*c^2*Real.log 4+4*c^2*Real.log (1+W^m/Real.sqrt U)
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul hS.ne' (pow_ne_zero _ hA.ne'),Real.log_pow,hlog,
      Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hWm.ne',
      Real.log_rpow hW,Real.log_mul (by positivity : 2*m ≠ 0) (by positivity : W^(2*m-1) ≠ 0),
      Real.log_rpow hW,hCancel]
    ring
  have hV₀ := hV.2.trans_lt hb
  have hW : 0 < -V := neg_pos.mpr hV₀
  have hDen : 0 < 1+(-V)^m/Real.sqrt U := by positivity
  have hDer := ((((hasDerivAt_id V).neg.rpow_const (p := m) (Or.inl hW.ne')).div_const
    (Real.sqrt U)).const_add 1).log hDen.ne'
  have hF : HasDerivAt F ((m*(-V)^(m-1)*(-1)/Real.sqrt U)/(1+(-V)^m/Real.sqrt U)) V := by
    convert hDer using 1
    · rfl
    · change _ = (-1*m*(-V)^(m-1)/Real.sqrt U)/(1+(-V)^m/Real.sqrt U)
      ring
  have hModel := (hF.const_mul (4*c^2)).const_add K
  refine ⟨hModel.differentiableAt.differentiableWithinAt.congr hExpand (hExpand hV),?_⟩
  rw [derivWithin_congr hExpand (hExpand hV),derivWithin_const_add,
    derivWithin_const_mul _ hF.differentiableAt.differentiableWithinAt,
    hF.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab V hV),abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 4*c^2),abs_div,abs_div,
    abs_of_pos hS,abs_of_pos hDen,abs_mul,abs_of_nonneg (by positivity : 0 ≤ m*(-V)^(m-1)),
    abs_neg,abs_one,mul_one]
  have hDen₁ : 1 ≤ 1+(-V)^m/Real.sqrt U := by
    linarith only [show 0 ≤ (-V)^m/Real.sqrt U by positivity]
  have hDrop : (m*(-V)^(m-1)/Real.sqrt U)/(1+(-V)^m/Real.sqrt U) ≤
      m*(-V)^(m-1)/Real.sqrt U := div_le_self (by positivity) hDen₁
  have hRec : (Real.sqrt U)⁻¹ = U^(-(1/2):ℝ) := by rw [Real.sqrt_eq_rpow,Real.rpow_neg hU.le]
  rw [abs_of_neg hV₀]
  calc
    _ ≤ 4*c^2*(m*(-V)^(m-1)/Real.sqrt U) := mul_le_mul_of_nonneg_left hDrop (by positivity)
    _ ≤ 4*(m*(-V)^(m-1)/Real.sqrt U) :=
      mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)
    _ = _ := by rw [div_eq_mul_inv,hRec]; ring

end CriticalCollapse.RrChainB
