module

public import CriticalCollapse.Proofs.BnChainA.ChartDiffeomorphism
public import CriticalCollapse.Proofs.BnChainA.NativeRegionalRestriction
public import CriticalCollapse.Proofs.BnChainB.RadialInterval
public import CriticalCollapse.Proofs.P66ExtA.ComparisonSourceCoordinate
public import CriticalCollapse.Proofs.P66ExtA.ForwardRange

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 BnChainA DoubleNull Elem P66ExtA

/-- The native exterior chart covers twice the entire width allowed by the
audited proposition, with the coefficient of the original background. -/
theorem exteriorNative_chartWidth
    {n : ℕ} {a V₀ ε κ CE : ℝ} {Ω r : ℝ × ℝ → ℝ}
    (hV₀ : 0 < V₀) (hε : ε ∈ Ioc 0 1) (hκ : 0 < κ) (hCE : 0 < CE)
    (hcut : uEps ε ∈ Ico a 0)
    (hΩ : ContDiffOn ℝ 3 Ω (regionExt a V₀))
    (hr : ContDiffOn ℝ 4 r (regionExt a V₀))
    (hlapse : ∀ p ∈ regionExt a V₀,
      CE⁻¹*|p.1|^(b0c n^2) ≤ Ω p ∧ Ω p ≤ CE*|p.1|^(b0c n^2))
    (hRadius : ∀ p ∈ regionExt a V₀,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt a V₀) r p ∧
      partialV (regionExt a V₀) r p ≤ κ*|p.1|^(b0c n^2+2)) :
    let T := bnTildeV n a V₀ Ω r ε
    let κ₁ := min 1 (κ/(2*CE))*(4 : ℝ)^(-(b0c n^2+2))
    IsIncrDiffeoOn 4 T (Function.invFunOn T (Icc 0 V₀)) (Icc 0 V₀) (Icc 0 (T V₀)) ∧
    ∀ VSharp ∈ Ioc 0 (min (κ₁*V₀/2) V₀),
      0 < VSharp ∧ VSharp < V₀ ∧ 2*VSharp ≤ T V₀ := by
  intro T κ₁
  let t := uEps ε
  let q := b0c n ^ (2:ℕ)
  have ht : 0 < |t| := abs_pos.mpr hcut.2.ne
  have hp (v : ℝ) (hv : v ∈ Icc 0 V₀) : (t,v) ∈ regionExt a V₀ :=
    ⟨hcut.1,hcut.2,hv⟩
  have hPos (v : ℝ) (hv : v ∈ Icc 0 V₀) : 0 < Ω (t,v) :=
    (mul_pos (inv_pos.mpr hCE) (Real.rpow_pos_of_pos ht _)).trans_le (hlapse _ (hp v hv)).1
  have hRPos (v : ℝ) (hv : v ∈ Icc 0 V₀) : 0 < partialV (regionExt a V₀) r (t,v) :=
    (mul_pos (div_pos hκ (by norm_num)) (Real.rpow_pos_of_pos ht _)).trans_le
      (hRadius _ (hp v hv)).1
  obtain ⟨_,hChart⟩ := bnc02_tildeV_C4_diffeomorphism hV₀ hε.1 hcut hΩ hr hPos hRPos
  have hDer := bn10i_coordinate_derivative (n := n) hV₀ hcut hΩ hr hPos hRPos
  have hSlope (v : ℝ) (hv : v ∈ Icc 0 V₀) : κ₁ ≤ derivWithin T (Icc 0 V₀) v := by
    rw [(hDer v hv).2]
    let R := partialV (regionExt a V₀) r (t,v)
    have hLo : κ/(2*CE)*|t|^(q+2) ≤ 2*|t|^q/(Ω (t,v)/R) := by
      rw [div_div_eq_mul_div]
      apply (le_div_iff₀ (hPos v hv)).2
      calc
        _ ≤ (κ/(2*CE)*|t|^(q+2))*(CE*|t|^q) :=
          mul_le_mul_of_nonneg_left (hlapse _ (hp v hv)).2 (by positivity)
        _ = (2*|t|^q)*(κ/4*|t|^(q+2)) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hRadius _ (hp v hv)).1 (by positivity)
    have hHi : 2*|t|^q/(Ω (t,v)/R) ≤ 2*κ*CE*|t|^(q+2) := by
      rw [div_div_eq_mul_div]
      apply (div_le_iff₀ (hPos v hv)).2
      calc
        2*|t|^q*R ≤ 2*|t|^q*(κ*|t|^(q+2)) :=
          mul_le_mul_of_nonneg_left (hRadius _ (hp v hv)).2 (by positivity)
        _ = (2*κ*CE*|t|^(q+2))*(CE⁻¹*|t|^q) := by field_simp
        _ ≤ (2*κ*CE*|t|^(q+2))*Ω (t,v) :=
          mul_le_mul_of_nonneg_left (hlapse _ (hp v hv)).1 (by positivity)
    exact (forwardPower_source_range hε.1 hε.2 (by dsimp [q]; positivity)
      (by simp [t, abs_uEps, neg_div]) (by positivity) (by positivity) hLo hHi).1
  have hBound := BnChainB.bn10_background_gap hV₀ (hChart.contDiffOn.of_le (by norm_num))
    hSlope (left_mem_Icc.mpr hV₀.le) (right_mem_Icc.mpr hV₀.le) hV₀.le
  change κ₁*(V₀-0) ≤ T V₀-T 0 at hBound
  rw [show T 0 = 0 from intervalIntegral.integral_same,sub_zero,sub_zero] at hBound
  have hκ₁ : κ₁ ≤ 1 := by
    have hp : (4 : ℝ)^(-(b0c n^2+2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (neg_nonpos.mpr (by positivity))
    simpa only [one_mul] using
      (mul_le_mul (min_le_left (1 : ℝ) (κ/(2*CE))) hp (by positivity) zero_le_one)
  refine ⟨hChart, fun VSharp hS => ⟨hS.1,?_,?_⟩⟩
  · have h := hS.2.trans (min_le_left _ _)
    linarith only [h,mul_le_of_le_one_left hV₀.le hκ₁,hV₀]
  · have h := hS.2.trans (min_le_left _ _)
    linarith only [h,hBound]

/-- The finite prescribed chart and its native nonnegative restriction
give the same inverse on the whole exterior, including the zero label. -/
theorem exteriorNative_restrictChart {S V₀ : ℝ} {F T : ℝ → ℝ}
    (hS : S ≤ 0) (hV₀ : 0 < V₀) (hF0 : F 0 = 0)
    (hF : IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc S V₀))
      (Icc S V₀) (Icc (F S) (F V₀)))
    (hEq : EqOn T F (Icc 0 V₀)) :
    T V₀ = F V₀ ∧
    IsIncrDiffeoOn 4 T (Function.invFunOn T (Icc 0 V₀)) (Icc 0 V₀) (Icc 0 (F V₀)) ∧
    EqOn (Function.invFunOn T (Icc 0 V₀)) (Function.invFunOn F (Icc S V₀))
      (Icc 0 (F V₀)) := by
  have hTop : V₀ ∈ Icc 0 V₀ := right_mem_Icc.mpr hV₀.le
  have hTop' : V₀ ∈ Icc S V₀ := ⟨hS.trans hV₀.le,le_rfl⟩
  obtain ⟨hRest,_⟩ := bnasm_native_chart_restrict hF ⟨hS,hV₀.le⟩ hTop' hV₀
  rw [hF0] at hRest
  have hInv : EqOn (Function.invFunOn F (Icc 0 V₀))
      (Function.invFunOn F (Icc S V₀)) (Icc 0 (F V₀)) := by
    intro w hw
    have hv := hRest.mapsTo_inv hw
    have hl := hRest.strictMonoOn.injOn.leftInvOn_invFunOn hv
    rwa [hRest.rightInvOn hw] at hl
  have hRest' : IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc 0 V₀))
      (Icc 0 V₀) (Icc 0 (F V₀)) := by
    refine ⟨hRest.ordConnected,hRest.ordConnected',hRest.nontrivial,hRest.mapsTo,
      fun w hw => hInv hw ▸ hRest.mapsTo_inv hw,
      hRest.strictMonoOn.injOn.leftInvOn_invFunOn,?_,hRest.contDiffOn,
      hRest.contDiffOn_inv.congr hInv,hRest.strictMonoOn⟩
    intro w hw
    rw [hInv hw,hRest.rightInvOn hw]
  obtain ⟨hT,hDer⟩ := exteriorComparisonCoordinate_transfer_diffeomorphism hEq hRest'
  have hTinv : EqOn (Function.invFunOn T (Icc 0 V₀)) (Function.invFunOn F (Icc 0 V₀))
      (Icc 0 (F V₀)) := by
    simpa only [iteratedDerivWithin_zero] using hDer 0
  exact ⟨hEq hTop,hT,hTinv.trans hInv⟩

/-- The outgoing map on the nonnegative labels inherits the restricted
mixed-chart inverse, with both endpoints identified. -/
theorem exteriorNative_composePositiveChart
    {L t V₀ W : ℝ} (hL : L ≤ 0) (hV : 0 < V₀) {K T : ℝ → ℝ}
    (hK : IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀)) (Icc L V₀) (Icc t (K V₀)))
    (hT : IsIncrDiffeoOn 4 T (Function.invFunOn T (Icc 0 V₀)) (Icc 0 V₀) (Icc 0 W))
    (hT0 : T 0 = 0) (hTW : T V₀ = W) :
    let H := K ∘ Function.invFunOn T (Icc 0 V₀)
    H 0 = K 0 ∧ H W = K V₀ ∧
    IsIncrDiffeoOn 4 H (T ∘ Function.invFunOn K (Icc L V₀)) (Icc 0 W) (Icc (H 0) (H W)) := by
  intro H
  obtain ⟨hK',_⟩ := bnasm_native_chart_restrict hK ⟨hL,hV.le⟩ ⟨hL.trans hV.le,le_rfl⟩ hV
  have h0 : H 0 = K 0 := by
    have h := hT.leftInvOn (show (0:ℝ) ∈ Icc 0 V₀ from ⟨le_rfl,hV.le⟩)
    exact congrArg K (by simpa only [hT0] using h)
  have h1 : H W = K V₀ := by
    rw [← hTW]
    exact congrArg K (hT.leftInvOn ⟨hV.le,le_rfl⟩)
  refine ⟨h0,h1,?_⟩
  rw [h0,h1]
  exact bnc01_diffeomorphism_comp hT.symm hK'

end CriticalCollapse.Cond
