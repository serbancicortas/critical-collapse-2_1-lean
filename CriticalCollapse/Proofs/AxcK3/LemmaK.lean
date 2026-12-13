module

public import CriticalCollapse.Proofs.AxcK3.TwoStep

@[expose] public section

namespace CriticalCollapse.AxcK3Verified

open Set MeasureTheory Real

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.264): cone
preservation for bounded measurable input on the source's punctured domain.
The value at the corner is arbitrary. -/
theorem gtAxcK2 {η a b κ x y : ℝ} (R : Radius η a b κ)
    {q : ℝ × ℝ → ℝ} (hqField : IsTransportField η q) (Θ S : NNReal)
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) (hz : (x, y) ≠ (0, 0))
    (hq : ∀ t ∈ Icc 0 y, (x, t) ≠ (0, 0) → |q (x, t)| ≤
      (Θ : ℝ) * (1 - Real.sqrt (R.r (0, t) / R.r (x, t))) * (S : ℝ)) :
    |transportP η R.r q ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤
      ratioPSup η R.r * (Θ : ℝ) * (S : ℝ) *
        (Real.sqrt (AxcK.axcRho κ) * (Real.pi / 2) - 1) := by
  have hh := gtAxc_K2 R hx hy hz
    (mul_nonneg Θ.coe_nonneg S.coe_nonneg) hqField
    (fun t ht htz => by convert hq t ht htz using 1; ring)
  convert hh using 1; ring

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K4), L.266-L.278):
the exact flat integral, flat factor, full-range monotonicity and exponential
bound, and the strict numerical contraction at `κ = 1/50`. -/
theorem gtAxcK4 :
    (∫ t in Ioi (0 : ℝ), (Real.sqrt (1 + t) - Real.sqrt t) / (2 * (1 + t))) =
      Real.pi / 2 - 1 ∧
    AxcK.axcLambda 0 = Real.pi / 2 - 1 ∧
    MonotoneOn AxcK.axcLambda (Icc 0 (1 / 2)) ∧
    (∀ κ ∈ Icc (0 : ℝ) (1 / 2), AxcK.axcLambda κ ≤
      Real.exp (20 * κ / 3) * (Real.pi / 2 - 1 + 4 * κ / 3)) ∧
    AxcK.axcLambda (1 / 50) < 653 / 1000 ∧ (653 : ℝ) / 1000 < 2 / 3 := by
  refine ⟨Geom2.gtAxc_contractionConstant, AxcK.axcLambda_zero, ?_, ?_,
    AxcK.axcLambda_one_fiftieth, by norm_num⟩
  · intro x hx y hy hxy
    exact gtAxc_lambda_mono hx.1 hxy hy.2
  · intro κ hκ
    exact gtAxc_lambda_exp_bound hκ.1 hκ.2

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 L.260-L.280):
Lemma K in full. K1 bounds both source transports, K2 preserves the cone,
K3 contracts on bounded measurable inputs, and K4 supplies the exact
full-range numerical factor. -/
theorem gtAxcTwoStep_measurable {η a b κ : ℝ} (R : Radius η a b κ) :
    (∀ (p : ℝ × ℝ → ℝ), IsTransportField η p →
      ∀ (x y : ℝ) (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η)
        (hz : (x, y) ≠ (0, 0)),
        IntervalIntegrable (fun t => radiusA η R.r (t, y) * p (t, y) /
          (2 * Real.sqrt (R.r (t, y)))) volume 0 x ∧
        |transportQ η R.r p ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤
          ratioQSup η R.r *
            (1 - Real.sqrt (R.r (0, y) / R.r (x, y))) * sectionQSup p x y ∧
        IntervalIntegrable (fun t => radiusB η R.r (x, t) * p (x, t) /
          (2 * Real.sqrt (R.r (x, t)))) volume 0 y ∧
        |transportP η R.r p ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤
          ratioPSup η R.r *
            (1 - Real.sqrt (R.r (x, 0) / R.r (x, y))) * sectionPSup p x y) ∧
    (∀ (q : ℝ × ℝ → ℝ), IsTransportField η q →
      ∀ (Θ S : NNReal) (x y : ℝ) (hx : x ∈ Icc 0 η)
        (hy : y ∈ Icc 0 η) (hz : (x, y) ≠ (0, 0)),
        (∀ t ∈ Icc 0 y, (x, t) ≠ (0, 0) → |q (x, t)| ≤
          (Θ : ℝ) * (1 - Real.sqrt (R.r (0, t) / R.r (x, t))) * (S : ℝ)) →
        IntervalIntegrable (fun t => radiusB η R.r (x, t) * q (x, t) /
          (2 * Real.sqrt (R.r (x, t)))) volume 0 y ∧
        |transportP η R.r q ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤
          ratioPSup η R.r * (Θ : ℝ) * (S : ℝ) *
            (Real.sqrt (AxcK.axcRho κ) * (Real.pi / 2) - 1)) ∧
    (∀ (p : ℝ × ℝ → ℝ), IsTransportField η p →
      (∀ (x y : ℝ) (_hx : x ∈ Icc 0 η) (_hy : y ∈ Icc 0 η)
        (_hz : (x, y) ≠ (0, 0)),
        IntervalIntegrable (fun t => radiusB η R.r (x, t) *
          sourceQForComposition η R.r p (x, t) /
            (2 * Real.sqrt (R.r (x, t)))) volume 0 y) ∧
      puncturedSup η (twoStep η R.r p) ≤
        AxcK.axcLambda κ * fieldSup η p) ∧
    ((∫ t in Ioi (0 : ℝ), (Real.sqrt (1 + t) - Real.sqrt t) / (2 * (1 + t))) =
        Real.pi / 2 - 1 ∧
      AxcK.axcLambda 0 = Real.pi / 2 - 1 ∧
      MonotoneOn AxcK.axcLambda (Icc 0 (1 / 2)) ∧
      (∀ κ ∈ Icc (0 : ℝ) (1 / 2), AxcK.axcLambda κ ≤
        Real.exp (20 * κ / 3) * (Real.pi / 2 - 1 + 4 * κ / 3)) ∧
      AxcK.axcLambda (1 / 50) < 653 / 1000 ∧
        (653 : ℝ) / 1000 < 2 / 3) := by
  refine ⟨?_, ?_, ?_, gtAxcK4⟩
  · intro p hp x y hx hy hz
    have hQ := gtAxc_K1Q_of_bounds R hx hy hz hp
      (fun t ht => gtAxc_le_sectionQSup hp hx hy ht)
      (fun t ht => R.le_ratioQSup ⟨⟨ht.1, ht.2.trans hx.2⟩, hy⟩)
    have hP := gtAxc_K1P_of_bounds R hy hx hz hp
      (fun t ht => gtAxc_le_sectionPSup hp hx hy ht)
      (fun t ht => R.le_ratioPSup ⟨hx, ⟨ht.1, ht.2.trans hy.2⟩⟩)
    exact ⟨hQ.1, hQ.2, hP.1, hP.2⟩
  · intro q hq Θ S x y hx hy hz hcone
    have hi := (gtAxc_K1P_of_bounds R hy hx hz hq
      (fun t ht => gtAxc_abs_le_fieldSup hq
        ⟨hx, ⟨ht.1, ht.2.trans hy.2⟩⟩)
      (fun t ht => R.le_ratioPSup ⟨hx, ⟨ht.1, ht.2.trans hy.2⟩⟩)).1
    exact ⟨hi, gtAxcK2 R hq Θ S hx hy hz hcone⟩
  · intro p hp
    exact ⟨(fun x y hx hy hz => gtAxc_twoStep_integrable R hp hx hy hz),
      gtAxc_K3 R hp⟩


/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 L.260-L.280):
Lemma K under the source class of bounded fields continuous off the corner.
The stronger measurable-input form is `gtAxcTwoStep_measurable`. -/
theorem gtAxcTwoStep {η a b κ : ℝ} (R : Radius η a b κ) :
    (∀ (p : ℝ × ℝ → ℝ), IsSourceTransportField η p →
      ∀ (x y : ℝ) (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η)
        (hz : (x, y) ≠ (0, 0)),
        IntervalIntegrable (fun t => radiusA η R.r (t, y) * p (t, y) /
          (2 * Real.sqrt (R.r (t, y)))) volume 0 x ∧
        |transportQ η R.r p ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤
          ratioQSup η R.r *
            (1 - Real.sqrt (R.r (0, y) / R.r (x, y))) * sectionQSup p x y ∧
        IntervalIntegrable (fun t => radiusB η R.r (x, t) * p (x, t) /
          (2 * Real.sqrt (R.r (x, t)))) volume 0 y ∧
        |transportP η R.r p ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤
          ratioPSup η R.r *
            (1 - Real.sqrt (R.r (x, 0) / R.r (x, y))) * sectionPSup p x y) ∧
    (∀ (q : ℝ × ℝ → ℝ), IsSourceTransportField η q →
      ∀ (Θ S : NNReal) (x y : ℝ) (hx : x ∈ Icc 0 η)
        (hy : y ∈ Icc 0 η) (hz : (x, y) ≠ (0, 0)),
        (∀ t ∈ Icc 0 y, (x, t) ≠ (0, 0) → |q (x, t)| ≤
          (Θ : ℝ) * (1 - Real.sqrt (R.r (0, t) / R.r (x, t))) * (S : ℝ)) →
        IntervalIntegrable (fun t => radiusB η R.r (x, t) * q (x, t) /
          (2 * Real.sqrt (R.r (x, t)))) volume 0 y ∧
        |transportP η R.r q ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤
          ratioPSup η R.r * (Θ : ℝ) * (S : ℝ) *
            (Real.sqrt (AxcK.axcRho κ) * (Real.pi / 2) - 1)) ∧
    (∀ (p : ℝ × ℝ → ℝ), IsSourceTransportField η p →
      (∀ (x y : ℝ) (_hx : x ∈ Icc 0 η) (_hy : y ∈ Icc 0 η)
        (_hz : (x, y) ≠ (0, 0)),
        IntervalIntegrable (fun t => radiusB η R.r (x, t) *
          sourceQForComposition η R.r p (x, t) /
            (2 * Real.sqrt (R.r (x, t)))) volume 0 y) ∧
      puncturedSup η (twoStep η R.r p) ≤
        AxcK.axcLambda κ * fieldSup η p) ∧
    ((∫ t in Ioi (0 : ℝ), (Real.sqrt (1 + t) - Real.sqrt t) / (2 * (1 + t))) =
        Real.pi / 2 - 1 ∧
      AxcK.axcLambda 0 = Real.pi / 2 - 1 ∧
      MonotoneOn AxcK.axcLambda (Icc 0 (1 / 2)) ∧
      (∀ κ ∈ Icc (0 : ℝ) (1 / 2), AxcK.axcLambda κ ≤
        Real.exp (20 * κ / 3) * (Real.pi / 2 - 1 + 4 * κ / 3)) ∧
      AxcK.axcLambda (1 / 50) < 653 / 1000 ∧
        (653 : ℝ) / 1000 < 2 / 3) := by
  obtain ⟨h1, h2, h3, h4⟩ := gtAxcTwoStep_measurable R
  refine ⟨?_, ?_, ?_, h4⟩
  · intro p hp x y hx hy hz
    exact h1 p (sourceField_isTransportField R.eta_pos.le hp) x y hx hy hz
  · intro q hq Θ S x y hx hy hz hcone
    exact h2 q (sourceField_isTransportField R.eta_pos.le hq) Θ S x y hx hy hz hcone
  · intro p hp
    exact h3 p (sourceField_isTransportField R.eta_pos.le hp)

end CriticalCollapse.AxcK3Verified
