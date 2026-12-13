module

public import CriticalCollapse.Proofs.AxcK3.TransportSection
public import CriticalCollapse.Proofs.AxcK3.ConeOperator
public import CriticalCollapse.Proofs.AxcK3.FullRange

@[expose] public section

namespace CriticalCollapse.AxcK3Verified

open Set Real MeasureTheory

/-- The two-step source transport on its punctured quadrant domain,
CTMAIN-ORDER §B.3 L.261-L.265. The first transport is fed to the second
through `sourceQForComposition`; its auxiliary corner value is never used. -/
noncomputable def twoStep (η : ℝ) (r p : ℝ × ℝ → ℝ)
    (z : Punctured η) : ℝ :=
  transportP η r (sourceQForComposition η r p) z

/-- The source supremum over the punctured output domain,
CTMAIN-ORDER §B.3 L.265. -/
noncomputable def puncturedSup (η : ℝ) (f : Punctured η → ℝ) : ℝ :=
  sSup (Set.range (fun z => |f z|))

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K3), L.265-L.276):
the opposite coefficient-ratio bounds cancel the two edge slopes. -/
theorem gtAxc_ratioSup_product {η a b κ : ℝ} (R : Radius η a b κ) :
    ratioQSup η R.r * ratioPSup η R.r ≤ AxcK.axcRho κ ^ 2 := by
  have hρ : 0 ≤ AxcK.axcRho κ := by
    apply div_nonneg
    · linarith [R.kappa_nonneg]
    · linarith [R.kappa_le_half]
  exact AxcK.ratioProduct_bound R.a_pos R.b_pos hρ R.ratioSup_nonneg.2
    R.ratioQSup_le R.ratioPSup_le

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 L.260-L.265): the
second, iterated transport integral converges absolutely for every bounded
measurable input, including points on the vertical axis. -/
theorem gtAxc_twoStep_integrable {η a b κ x y : ℝ} (R : Radius η a b κ)
    {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p)
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) (hz : (x, y) ≠ (0, 0)) :
    IntervalIntegrable (fun t => radiusB η R.r (x, t) *
      sourceQForComposition η R.r p (x, t) /
        (2 * Real.sqrt (R.r (x, t)))) volume 0 y := by
  have h0 : (0, 0) ∈ quadrant η :=
    ⟨⟨le_rfl, R.eta_pos.le⟩, ⟨le_rfl, R.eta_pos.le⟩⟩
  have hS : 0 ≤ fieldSup η p :=
    (abs_nonneg _).trans (gtAxc_abs_le_fieldSup hp h0)
  have hM : 0 ≤ ratioQSup η R.r * fieldSup η p :=
    mul_nonneg R.ratioSup_nonneg.1 hS
  have hcone : ∀ t ∈ Icc 0 y,
      |sourceQForComposition η R.r p (x, t)| ≤
        (ratioQSup η R.r * fieldSup η p) *
          (1 - Real.sqrt (R.r (0, t) / R.r (x, t))) := by
    intro t ht
    exact sourceQForComposition_cone R hp hx ⟨ht.1, ht.2.trans hy.2⟩
  by_cases hx0 : x = 0
  · subst x
    exact gtAxc_K2_axis_integrable R hy
      (fun t ht _ => hcone t ht)
  · exact (gtAxc_K2_pos R hx (lt_of_le_of_ne hx.1 (Ne.symm hx0)) hy hM hz
      (sourceQForComposition_measurable_slice R hp hx hy) hcone).1

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K3), L.265):
the two-step estimate at every point of the source punctured quadrant. -/
theorem gtAxc_K3_pointwise {η a b κ x y : ℝ} (R : Radius η a b κ)
    {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p)
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) (hz : (x, y) ≠ (0, 0)) :
    |twoStep η R.r p ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤
      AxcK.axcLambda κ * fieldSup η p := by
  have h0 : (0, 0) ∈ quadrant η :=
    ⟨⟨le_rfl, R.eta_pos.le⟩, ⟨le_rfl, R.eta_pos.le⟩⟩
  have hS : 0 ≤ fieldSup η p :=
    (abs_nonneg _).trans (gtAxc_abs_le_fieldSup hp h0)
  have hM : 0 ≤ ratioQSup η R.r * fieldSup η p :=
    mul_nonneg R.ratioSup_nonneg.1 hS
  have hcone : ∀ t ∈ Icc 0 y,
      |sourceQForComposition η R.r p (x, t)| ≤
        (ratioQSup η R.r * fieldSup η p) *
          (1 - Real.sqrt (R.r (0, t) / R.r (x, t))) := by
    intro t ht
    exact sourceQForComposition_cone R hp hx
      ⟨ht.1, ht.2.trans hy.2⟩
  have hK : |twoStep η R.r p ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤
      ratioPSup η R.r * (ratioQSup η R.r * fieldSup η p) *
        (Real.sqrt (AxcK.axcRho κ) * (Real.pi / 2) - 1) := by
    by_cases hx0 : x = 0
    · subst x
      have hy0 : y ≠ 0 := by
        intro he
        exact hz (by simp [he])
      have hcone0 : ∀ t ∈ Icc 0 y, t ≠ 0 →
          |sourceQForComposition η R.r p (0, t)| ≤
            (ratioQSup η R.r * fieldSup η p) *
              (1 - Real.sqrt (R.r (0, t) / R.r (0, t))) := by
        intro t ht _
        exact hcone t ht
      change |transportP η R.r (sourceQForComposition η R.r p)
        ⟨(0, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤ _
      rw [gtAxc_K2_axis R hy hy0 hcone0, abs_zero]
      exact mul_nonneg (mul_nonneg R.ratioSup_nonneg.2 hM)
        (gtAxc_lambda0_nonneg R.kappa_nonneg R.kappa_le_half)
    · exact (gtAxc_K2_pos R hx (lt_of_le_of_ne hx.1 (Ne.symm hx0)) hy hM hz
        (sourceQForComposition_measurable_slice R hp hx hy) hcone).2
  have hlambda := gtAxc_lambda0_nonneg R.kappa_nonneg R.kappa_le_half
  have hm := mul_le_mul_of_nonneg_right (gtAxc_ratioSup_product R)
    (mul_nonneg hlambda hS)
  unfold AxcK.axcLambda
  calc
    |twoStep η R.r p ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤
        ratioPSup η R.r * (ratioQSup η R.r * fieldSup η p) *
          (Real.sqrt (AxcK.axcRho κ) * (Real.pi / 2) - 1) := hK
    _ = (ratioQSup η R.r * ratioPSup η R.r) *
        ((Real.sqrt (AxcK.axcRho κ) * (Real.pi / 2) - 1) * fieldSup η p) := by ring
    _ ≤ AxcK.axcRho κ ^ 2 *
        ((Real.sqrt (AxcK.axcRho κ) * (Real.pi / 2) - 1) * fieldSup η p) := hm
    _ = _ := by ring

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K3), L.265):
the bounded-measurable two-step operator has the exact `λ(κ)` norm bound. -/
theorem gtAxc_K3 {η a b κ : ℝ} (R : Radius η a b κ)
    {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p) :
    puncturedSup η (twoStep η R.r p) ≤
      AxcK.axcLambda κ * fieldSup η p := by
  apply csSup_le
  · exact ⟨_, ⟨⟨(η, 0), ⟨⟨⟨R.eta_pos.le, le_rfl⟩,
      ⟨le_rfl, R.eta_pos.le⟩⟩,
      fun he => R.eta_pos.ne' (congrArg Prod.fst he)⟩⟩, rfl⟩⟩
  · rintro v ⟨z, rfl⟩
    rcases z with ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hz⟩⟩
    exact gtAxc_K3_pointwise R hp hx hy hz

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K4), L.266):
the source smallness choice `κ = 1/50` gives a `2/3` contraction. -/
theorem gtAxc_twoStep_two_thirds {η a b : ℝ} (R : Radius η a b (1 / 50))
    {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p) :
    puncturedSup η (twoStep η R.r p) ≤ (2 / 3) * fieldSup η p := by
  have h0 : (0, 0) ∈ quadrant η :=
    ⟨⟨le_rfl, R.eta_pos.le⟩, ⟨le_rfl, R.eta_pos.le⟩⟩
  have hS : 0 ≤ fieldSup η p :=
    (abs_nonneg _).trans (gtAxc_abs_le_fieldSup hp h0)
  have hlambda : AxcK.axcLambda (1 / 50) ≤ 2 / 3 := by
    have hh := AxcK.axcLambda_one_fiftieth
    linarith
  exact (gtAxc_K3 R hp).trans (mul_le_mul_of_nonneg_right hlambda hS)

end CriticalCollapse.AxcK3Verified
