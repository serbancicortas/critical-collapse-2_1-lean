module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.ChartTransfer
public import CriticalCollapse.Proofs.P66ExtA.ActualJacobian
public import CriticalCollapse.Proofs.P66ExtA.Corner
public import CriticalCollapse.Proofs.P66ExtA.SourceSlices

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 DoubleNull P66ExtA

/-- The corrected terminal chart satisfies the inverse-Jacobian and width
premises of the exterior comparison interfaces on the nonnegative labels. -/
theorem exteriorComparison_chartBounds {n : ℕ} {Λ a V₀ S ε c CE κ : ℝ}
    (hV₀ : 0 < V₀) (hS : S < 0) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hc : c^2 ≤ 1) (hCE : 1 ≤ CE) (hκ : 0 < κ)
    {Ω r φ : ℝ × ℝ → ℝ} :
    let q := c^2
    let b := uEpsVal ε
    let P := b0P n a V₀
    let A := max CE (max (4 / κ) 1)
    let κJ := 128 * A^2
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
    let old := Icc S V₀
    let γ := fun v => Ω (b,v) / derivWithin (fun z => r (b,z)) old v
    let χ := Rrx294.tildeV ε q |b| γ
    let W := χ V₀
    let V := Function.invFunOn χ old
    let VSharp := min (κ₁ * V₀ / 2) V₀
    b ∈ Ico a 0 → b0VGamma n b ≤ S → V₀ ≤ κJ⁻¹ →
    IsDoubleNullSolution 3 Λ P Ω r φ →
    (∀ v ∈ old, 0 < partialV P r (b,v)) →
    (∀ v ∈ Icc 0 V₀,
      let p := (b,v)
      let L := fun z => Real.log (Ω z)
      |b|^q / CE ≤ Ω p ∧ Ω p ≤ CE * |b|^q ∧
      κ / 4 * |b|^(q+2) ≤ partialV P r p ∧ partialV P r p ≤ CE * |b|^(q+2) ∧
      |((partialV P)^[2] r) p| ≤ CE * |b|^(2*(q+1)+1) ∧
      |((partialV P)^[3] r) p| ≤ CE * |b|^(3*(q+1)+1) ∧
      |partialV P L p| ≤ CE * |b|^(q+1) ∧
      |((partialV P)^[2] L) p| ≤ CE * |b|^(2*(q+1))) →
    EqOn (tildeVMap P c b ε Ω r) χ old ∧
    VSharp ∈ Ioo 0 V₀ ∧ 2 * VSharp ≤ W ∧ W ≤ 1 ∧
    V 0 = 0 ∧ MapsTo V (Icc 0 W) (Icc 0 V₀) ∧ RightInvOn V χ (Icc 0 W) ∧
    (∀ w ∈ Icc 0 W, derivWithin V (Icc 0 W) w ∈ Icc κJ⁻¹ κJ ∧
      |iteratedDerivWithin 2 V (Icc 0 W) w| ≤ 4*ε*κJ^2*A^2*|b|^(q+1)) := by
  intro q b P A κJ κ₁ old γ χ W V VSharp hb hcS hWidth hSol hSlope hSize
  let x := |b|
  let s := ε * (2 - ε)
  let J := Icc (χ S) W
  have hx : 0 < x := abs_pos.mpr hb.2.ne
  have hxEq : x = (2 : ℝ)^(-1/ε) := by
    unfold x b uEpsVal
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _), neg_div]
  have hA : 1 ≤ A := hCE.trans (le_max_left _ _)
  have hCEA : CE ≤ A := le_max_left _ _
  have hAκ : 4 / κ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hJPos : 0 < κJ := by dsimp [κJ]; positivity
  have hInv : A⁻¹ ≤ κ / 4 := by
    rw [inv_le_comm₀ hApos (by positivity : 0 < κ / 4)]
    simpa only [inv_div] using hAκ
  have hOld : UniqueDiffOn ℝ old := uniqueDiffOn_Icc (hS.trans hV₀)
  have hSlice : MapsTo (fun v => (b,v)) old P :=
    fun _ hv => ⟨hb.1,hb.2,hcS.trans hv.1,hv.2⟩
  have hNonnegative : Icc (0 : ℝ) V₀ ⊆ old := Icc_subset_Icc hS.le le_rfl
  have hΩpos (v : ℝ) (hv : v ∈ old) : 0 < Ω (b,v) :=
    hSol.2.2.2.2.2.1 _ (hSlice hv)
  have hΩ := hSol.2.2.1
  have hr := hSol.2.2.2.1
  have hLog := hΩ.log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
  have slice {f : ℝ × ℝ → ℝ} {k : ℕ} (hf : ContDiffOn ℝ k f P) :
      ContDiffOn ℝ k (fun v => f (b,v)) old :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) hSlice
  have jet {f : ℝ × ℝ → ℝ} {k j : ℕ} (hj : j ≤ k) (hf : ContDiffOn ℝ k f P)
      {v : ℝ} (hv : v ∈ old) :
      iteratedDerivWithin j (fun z => f (b,z)) old v = ((partialV P)^[j] f) (b,v) :=
    sourceSlice_partialV_jets hSol.2.1 hOld hSlice hf j hj v hv
  have hr₁ (v : ℝ) (hv : v ∈ old) :
      derivWithin (fun z => r (b,z)) old v = partialV P r (b,v) := by
    simpa only [iteratedDerivWithin_one, Function.iterate_one] using
      jet (by decide : 1 ≤ 4) hr hv
  have hrPos (v : ℝ) (hv : v ∈ old) : 0 < derivWithin (fun z => r (b,z)) old v :=
    hr₁ v hv ▸ hSlope v hv
  have hγ : ContDiffOn ℝ 3 γ old := (slice hΩ).div ((slice hr).derivWithin hOld (by norm_num))
    (fun v hv => (hrPos v hv).ne')
  have hγPos : ∀ v ∈ old, 0 < γ v := fun v hv => div_pos (hΩpos v hv) (hrPos v hv)
  have hTransfer {v : ℝ} (hv : v ∈ Icc 0 V₀) :
      x^q/A ≤ Ω (b,v) ∧ Ω (b,v) ≤ A*x^q ∧
      derivWithin (fun z => r (b,z)) old v ≤ A*x^(q+2) ∧
      |iteratedDerivWithin 2 (fun z => r (b,z)) old v| ≤ A*x^(2*(q+1)+1) ∧
      |iteratedDerivWithin 3 (fun z => r (b,z)) old v| ≤ A*x^(3*(q+1)+1) ∧
      |derivWithin (fun z => Real.log (Ω (b,z))) old v| ≤ A*x^(q+1) ∧
      |iteratedDerivWithin 2 (fun z => Real.log (Ω (b,z))) old v| ≤ A*x^(2*(q+1)) := by
    obtain ⟨hΩlo,hΩhi,_,hrhi,hr₂,hr₃,hlog₁,hlog₂⟩ := hSize v hv
    have hv' := hNonnegative hv
    have hl : derivWithin (fun z => Real.log (Ω (b,z))) old v =
        partialV P (fun p => Real.log (Ω p)) (b,v) := by
      simpa only [iteratedDerivWithin_one, Function.iterate_one] using
        jet (by decide : 1 ≤ 3) hLog hv'
    rw [hr₁ v hv', jet (by decide : 2 ≤ 4) hr hv', jet (by decide : 3 ≤ 4) hr hv',
      hl, jet (by decide : 2 ≤ 3) hLog hv']
    have widen {y t : ℝ} (h : y ≤ CE*t) (ht : 0 ≤ t) : y ≤ A*t :=
      h.trans (mul_le_mul_of_nonneg_right hCEA ht)
    exact ⟨(div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le hCE) hCEA).trans hΩlo,
      widen hΩhi (by positivity), widen hrhi (by positivity), widen hr₂ (by positivity),
      widen hr₃ (by positivity), widen hlog₁ (by positivity), widen hlog₂ (by positivity)⟩
  have hRLower (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      x^(q+2)/A ≤ derivWithin (fun z => r (b,z)) old v := by
    rw [hr₁ v (hNonnegative hv), div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_right hInv (by positivity)).trans (hSize v hv).2.2.1
  obtain ⟨_,hVReg,hWRange,hVMap,hJac⟩ := actualCoordinate_jacobian hA hS.le hV₀
    hε.1 hε.2.le (sq_nonneg c) hc hxEq (slice hΩ) (slice hr) hΩpos hrPos
    (fun _ hv => hTransfer hv) hRLower
  change ContDiffOn ℝ 4 V J at hVReg
  have hWPos : 0 < W := (mul_pos (inv_pos.mpr hJPos) hV₀).trans_le hWRange.1
  have hW₁ : W ≤ 1 := hWRange.2.trans (by
    rw [← le_div_iff₀' hJPos, one_div]
    exact hWidth)
  obtain ⟨hZero,_,_,_,_,hLeft,hRight,_,_,_,_⟩ := powerCoordinate_chart hS.le hV₀
    (show 0 < 2*x^q by positivity) hγ hγPos (s := s)
  change χ 0 = 0 at hZero
  change LeftInvOn V χ old at hLeft
  have hChartEq : EqOn (tildeVMap P c b ε Ω r) χ old :=
    exteriorTildeVMap_eq_predecessor hb hS.le hV₀ hcS hSol
  have hNeg : χ S ≤ 0 := by
    change (∫ v in (0 : ℝ)..S, (2*x^q/γ v)^s) ≤ 0
    rw [intervalIntegral.integral_symm S 0]
    apply neg_nonpos.mpr (intervalIntegral.integral_nonneg hS.le _)
    intro v hv
    exact Real.rpow_nonneg (div_nonneg (by positivity) (hγPos v ⟨hv.1,hv.2.trans hV₀.le⟩).le) _
  have hToJ : Icc 0 W ⊆ J := Icc_subset_Icc hNeg le_rfl
  have hMinPos : 0 < min 1 (κ / (2 * CE)) := lt_min zero_lt_one (by positivity)
  have hκ₁ : 0 < κ₁ := mul_pos hMinPos (by positivity)
  have hκ₁₁ : κ₁ ≤ 1 := by
    have hq₂ : 0 ≤ q + 2 := by dsimp [q]; positivity
    have hPow : (4 : ℝ)^(-(q+2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hq₂)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (by simpa only [one_mul] using hPow)
  have hWidthProduct : κ₁ * V₀ ≤ V₀ := mul_le_of_le_one_left hV₀.le hκ₁₁
  have hCut : VSharp = κ₁ * V₀ / 2 := by
    apply min_eq_left
    linarith only [hV₀,hWidthProduct]
  have hForward (v : ℝ) (hv : v ∈ Icc 0 V₀) : κ₁ ≤ (2*x^q/γ v)^s := by
    let m := min 1 (κ / (2 * CE))
    have hs : 0 ≤ s := mul_nonneg hε.1.le (by linarith [hε.2])
    have hs₁ : s ≤ 1 := by dsimp [s]; nlinarith only [sq_nonneg (ε-1)]
    have hm₁ : m ≤ 1 := min_le_left _ _
    have hmPow : m ≤ m^s := by
      calc
        m = m^(1 : ℝ) := (Real.rpow_one m).symm
        _ ≤ m^s := Real.rpow_le_rpow_of_exponent_ge hMinPos hm₁ hs₁
    have hlo : (κ/(2*CE))*x^(q+2) ≤ 2*x^q/γ v := by
      have hv' := hNonnegative hv
      have hCEpos := zero_lt_one.trans_le hCE
      obtain ⟨_,hΩhi,hrlo,_⟩ := hSize v hv
      dsimp only [γ]
      rw [hr₁ v hv', div_div_eq_mul_div]
      apply (le_div_iff₀ (hΩpos v hv')).mpr
      calc
        _ ≤ ((κ/(2*CE))*x^(q+2))*(CE*x^q) :=
          mul_le_mul_of_nonneg_left hΩhi (by positivity)
        _ = (2*x^q)*(κ/4*x^(q+2)) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hrlo (by positivity)
    have hPower : (4 : ℝ)^(-(q+2)) ≤ (x^(q+2))^s := by
      rw [← Real.rpow_mul hx.le, hxEq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : (-1/ε) * ((q+2)*s) = -(q+2)*(2-ε) := by
        dsimp [s]
        field_simp [hε.1.ne']
      rw [hexp, show (4 : ℝ) = (2 : ℝ)^(2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by nlinarith only [mul_nonneg hε.1.le (show 0 ≤ q+2 by dsimp [q]; positivity)])
    calc
      κ₁ = m * (4 : ℝ)^(-(q+2)) := rfl
      _ ≤ m^s * (x^(q+2))^s :=
        mul_le_mul hmPow hPower (by positivity) (by positivity)
      _ = (m * x^(q+2))^s := (Real.mul_rpow hMinPos.le (by positivity)).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity)
        ((mul_le_mul_of_nonneg_right (min_le_right 1 (κ/(2*CE))) (by positivity)).trans hlo) hs
  have hWidthLower : κ₁ * V₀ ≤ W := by
    change κ₁ * V₀ ≤ ∫ v in (0 : ℝ)..V₀, (2*x^q/γ v)^s
    have hInt : ContinuousOn (fun v => (2*x^q/γ v)^s) (Icc 0 V₀) :=
      ((contDiffOn_const.div hγ (fun v hv => (hγPos v hv).ne')).rpow_const_of_ne
        (fun v hv => (div_pos (by positivity) (hγPos v hv)).ne')).continuousOn.mono hNonnegative
    have hI := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hV₀.le intervalIntegrable_const
      (hInt.intervalIntegrable_of_Icc hV₀.le) hForward
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm V₀ κ₁] using hI
  refine ⟨hChartEq,⟨by rw [hCut]; positivity,?_⟩,?_,hW₁,?_,hVMap,
    fun _ hw => hRight (hToJ hw),?_⟩
  · rw [hCut]
    linarith only [hV₀,hWidthProduct]
  · rw [hCut,show 2 * (κ₁*V₀/2) = κ₁*V₀ by ring]
    exact hWidthLower
  · simpa only [hZero] using hLeft (show (0 : ℝ) ∈ old from ⟨hS.le,hV₀.le⟩)
  · intro w hw
    obtain ⟨hlo,hm,hhi,_,h₂,_,_⟩ := hJac w hw
    change |iteratedDerivWithin 2 V J w| ≤ 4*ε*κJ^2*A^2*x^(q+1) at h₂
    rw [← intervalJets_subset hToJ (uniqueDiffOn_Icc hWPos)
      (uniqueDiffOn_Icc (hNeg.trans_lt hWPos)) (hVReg.of_le (by norm_num) : ContDiffOn ℝ 2 V J) hw] at h₂
    rw [derivWithin_subset hToJ (uniqueDiffOn_Icc hWPos w hw)
      ((hVReg.differentiableOn (by decide)) w (hToJ hw))]
    exact ⟨⟨hlo.trans hm,hhi⟩,h₂⟩

end CriticalCollapse.Cond
