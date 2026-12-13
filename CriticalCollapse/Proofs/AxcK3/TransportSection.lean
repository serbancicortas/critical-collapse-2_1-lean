module

public import CriticalCollapse.Proofs.AxcK3.TransportBounds

@[expose] public section

namespace CriticalCollapse.AxcK3Verified

open Set MeasureTheory Real

/-- An auxiliary function used only as an integrand for `T_P T_Q`. It agrees
with the source operator on the punctured quadrant; its zero value elsewhere
does not enter any source integral (CTMAIN-ORDER §B.3 L.260-L.265). -/
noncomputable def sourceQForComposition (η : ℝ) (r p : ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) : ℝ := by
  classical
  exact if hz : z ∈ quadrant η ∧ z ≠ (0, 0) then
    transportQ η r p ⟨z, hz⟩ else 0

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 L.261): the composition
integrand agrees with the source transport on its domain. -/
theorem sourceQForComposition_eq {η : ℝ} {r p : ℝ × ℝ → ℝ}
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) (hn : z ≠ (0, 0)) :
    sourceQForComposition η r p z = transportQ η r p ⟨z, hz, hn⟩ := by
  classical
  simp [sourceQForComposition, hz, hn]

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.263): the
horizontal transport has the source cone envelope, including the harmless
zero auxiliary value at the corner. -/
theorem sourceQForComposition_cone {η a b κ x y : ℝ} (R : Radius η a b κ)
    {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p)
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    |sourceQForComposition η R.r p (x, y)| ≤
      (ratioQSup η R.r * fieldSup η p) *
        (1 - Real.sqrt (R.r (0, y) / R.r (x, y))) := by
  by_cases hz : (x, y) = (0, 0)
  · have hx0 : x = 0 := congrArg Prod.fst hz
    have hy0 : y = 0 := congrArg Prod.snd hz
    subst x; subst y
    have hS : 0 ≤ fieldSup η p :=
      (abs_nonneg _).trans (gtAxc_abs_le_fieldSup hp
        (show (0, 0) ∈ quadrant η from ⟨hx, hy⟩))
    simpa [sourceQForComposition, R.corner] using
      mul_nonneg R.ratioSup_nonneg.1 hS
  · rw [sourceQForComposition_eq ⟨hx, hy⟩ hz]
    have hK := (gtAxc_K1Q_of_bounds R hx hy hz hp
      (fun t ht => gtAxc_abs_le_fieldSup hp ⟨⟨ht.1, ht.2.trans hx.2⟩, hy⟩)
      (fun t ht => R.le_ratioQSup ⟨⟨ht.1, ht.2.trans hx.2⟩, hy⟩)).2
    convert hK using 1; ring

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 L.260-L.265): the
integrand, cut to the source quadrant, is jointly measurable. -/
theorem measurable_sourceQ_integrand {η a b κ : ℝ} (R : Radius η a b κ)
    {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p) :
    Measurable (fun z : ℝ × ℝ =>
      Set.indicator (quadrant η) (radiusA η R.r) z *
        Set.indicator (quadrant η) p z /
          (2 * Real.sqrt (Set.indicator (quadrant η) R.r z))) := by
  classical
  have hQ : MeasurableSet (quadrant η) := by
    exact measurableSet_Icc.prod measurableSet_Icc
  have hA : Measurable (Set.indicator (quadrant η) (radiusA η R.r)) := by
    convert R.continuous_A.measurable_piecewise
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (0 : ℝ)) (quadrant η)ᶜ) hQ
      using 1
    funext z
    by_cases hz : z ∈ quadrant η <;> simp [Set.indicator, Set.piecewise, hz]
  have hr : Measurable (Set.indicator (quadrant η) R.r) := by
    convert R.regular.continuousOn.measurable_piecewise
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (0 : ℝ)) (quadrant η)ᶜ) hQ
      using 1
    funext z
    by_cases hz : z ∈ quadrant η <;> simp [Set.indicator, Set.piecewise, hz]
  exact (hA.mul hp.1).div (measurable_const.mul hr.sqrt)

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K3), L.265): every
vertical section of the first transport is measurable, as needed by the
second source integral. -/
theorem sourceQForComposition_measurable_slice {η a b κ x y : ℝ}
    (R : Radius η a b κ) {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p)
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    AEStronglyMeasurable
      (fun t => sourceQForComposition η R.r p (x, t))
      (volume.restrict (Ioo 0 y)) := by
  let F : ℝ × ℝ → ℝ := fun z =>
    Set.indicator (quadrant η) (radiusA η R.r) z *
      Set.indicator (quadrant η) p z /
        (2 * Real.sqrt (Set.indicator (quadrant η) R.r z))
  have hF : Measurable F := measurable_sourceQ_integrand R hp
  have hswap : Measurable (fun z : ℝ × ℝ => F (z.2, z.1)) :=
    hF.comp measurable_swap
  have hInt : Measurable (fun t : ℝ => ∫ s in Ioc 0 x, F (s, t)) :=
    hswap.stronglyMeasurable.integral_prod_right'.measurable
  have hroot : AEStronglyMeasurable (fun t => Real.sqrt (R.r (x, t)))
      (volume.restrict (Ioo 0 y)) := by
    have hm : MapsTo (fun t : ℝ => (x, t)) (Ioo 0 y) (quadrant η) :=
      fun t ht => ⟨hx, ⟨ht.1.le, ht.2.le.trans hy.2⟩⟩
    exact ((R.regular.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hm).sqrt).aestronglyMeasurable
        (μ := volume) measurableSet_Ioo
  have haux : AEStronglyMeasurable
      (fun t => (∫ s in Ioc 0 x, F (s, t)) / Real.sqrt (R.r (x, t)))
      (volume.restrict (Ioo 0 y)) :=
    hInt.aestronglyMeasurable.div₀ hroot
  apply haux.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htη : t ∈ Icc 0 η := ⟨ht.1.le, ht.2.le.trans hy.2⟩
  have hne : (x, t) ≠ (0, 0) := fun he => ht.1.ne' (congrArg Prod.snd he)
  rw [sourceQForComposition_eq ⟨hx, htη⟩ hne]
  have hI : (∫ s in Ioc 0 x, F (s, t)) =
      ∫ s in Ioc 0 x, radiusA η R.r (s, t) * p (s, t) /
        (2 * Real.sqrt (R.r (s, t))) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hsQ : (s, t) ∈ quadrant η :=
      ⟨⟨hs.1.le, hs.2.trans hx.2⟩, htη⟩
    simp [F, Set.indicator_of_mem hsQ]
  rw [hI, ← intervalIntegral.integral_of_le hx.1]
  rfl

end CriticalCollapse.AxcK3Verified
