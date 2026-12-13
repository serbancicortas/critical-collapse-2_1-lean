module

public import CriticalCollapse.Proofs.AxcK.LemmaK
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

@[expose] public section

namespace CriticalCollapse.AxcK3Verified

open Set MeasureTheory

/-- The quadrant `Q_η = [0,η]²` in `(x,y)` coordinates, CTMAIN-ORDER §B.1 L.216
and §B.3 L.250. These are pure analysis coordinates, with `x = u_* - u`. -/
def quadrant (η : ℝ) : Set (ℝ × ℝ) := Icc 0 η ×ˢ Icc 0 η

/-- `A = ∂_y r` within `Q_η`, CTMAIN-ORDER §B.3 L.250. The frozen `partialV`
is the derivative in the second coordinate. -/
noncomputable def radiusA (η : ℝ) (r : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialV (quadrant η) r

/-- `B = ∂_x r` within `Q_η`, CTMAIN-ORDER §B.3 L.250. Here the frozen
first-coordinate derivative acts on `(x,y)`, so it represents `-∂_u r`. -/
noncomputable def radiusB (η : ℝ) (r : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialU (quadrant η) r

/-- The unfrozen radius hypotheses of Lemma G, CTMAIN-ORDER §B.3 L.250-L.252:
classical `C¹` on the closed quadrant, corner value zero, positive edge slopes,
and the two-sided derivative bounds for `κ ∈ [0,1/2]`. -/
structure Radius (η a b κ : ℝ) where
  r : ℝ × ℝ → ℝ
  eta_pos : 0 < η
  a_pos : 0 < a
  b_pos : 0 < b
  kappa_nonneg : 0 ≤ κ
  kappa_le_half : κ ≤ 1 / 2
  regular : ContDiffOn ℝ 1 r (quadrant η)
  corner : r (0, 0) = 0
  bound_A : ∀ z ∈ quadrant η, (1 - κ) * a ≤ radiusA η r z ∧
    radiusA η r z ≤ (1 + κ) * a
  bound_B : ∀ z ∈ quadrant η, (1 - κ) * b ≤ radiusB η r z ∧
    radiusB η r z ≤ (1 + κ) * b

/-- Bounded measurable transport inputs on `Q_η`, as required by CTMAIN-ORDER
§B.3 L.260-L.265 and its bounded-measurable step-7 use at L.333-L.337. -/
def IsTransportField (η : ℝ) (p : ℝ × ℝ → ℝ) : Prop :=
  Measurable (Set.indicator (quadrant η) p) ∧
    ∃ S : ℝ, ∀ z ∈ quadrant η, |p z| ≤ S

/-- The original input class of Lemma K: bounded on `Q_η` and continuous
off its corner, CTMAIN-ORDER §B.3 L.260-L.261. -/
def IsSourceTransportField (η : ℝ) (p : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn p (quadrant η \ {(0, 0)}) ∧
    ∃ S : ℝ, ∀ z ∈ quadrant η, |p z| ≤ S

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 L.260-L.265): the
source continuous-off-corner class embeds in the bounded-measurable class
needed by the step-7 consumer. -/
theorem sourceField_isTransportField {η : ℝ} (hη : 0 ≤ η)
    {p : ℝ × ℝ → ℝ} (hp : IsSourceTransportField η p) :
    IsTransportField η p := by
  classical
  let S := quadrant η \ {(0, 0)}
  have hQ : MeasurableSet (quadrant η) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hS : MeasurableSet S := hQ.diff (measurableSet_singleton (0, 0))
  have hSm : Measurable (Set.indicator S p) := by
    convert hp.1.measurable_piecewise
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (0 : ℝ)) Sᶜ) hS
      using 1
    funext z
    change Set.indicator S p z = Set.piecewise S p (fun _ => 0) z
    by_cases hz : z ∈ S <;> simp [Set.indicator, Set.piecewise, hz]
  have hm : Measurable (fun z : ℝ × ℝ =>
      if z = (0, 0) then p (0, 0) else Set.indicator S p z) :=
    Measurable.ite (measurableSet_singleton (0, 0)) measurable_const hSm
  have heq : Set.indicator (quadrant η) p =
      (fun z : ℝ × ℝ => if z = (0, 0) then p (0, 0) else Set.indicator S p z) := by
    funext z
    by_cases hc : z = (0, 0)
    · subst z
      have h0 : (0, 0) ∈ quadrant η := ⟨⟨le_rfl, hη⟩, ⟨le_rfl, hη⟩⟩
      simp [Set.indicator_of_mem h0]
    · by_cases hq : z ∈ quadrant η
      · have hs : z ∈ S := ⟨hq, hc⟩
        simp [hc, Set.indicator_of_mem hq, Set.indicator_of_mem hs]
      · have hs : z ∉ S := fun h => hq h.1
        simp [hc, Set.indicator_of_notMem hq, Set.indicator_of_notMem hs]
  exact ⟨heq ▸ hm, hp.2⟩

/-- The source supremum over the full quadrant, CTMAIN-ORDER §B.3 L.263-L.265.
The input field may have an independent finite value at the corner. -/
noncomputable def fieldSup (η : ℝ) (p : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun z => |p z|) '' quadrant η)

/-- The punctured quadrant, the exact domain of the transport operators in
CTMAIN-ORDER §B.3 L.260-L.261. -/
def Punctured (η : ℝ) := {z : ℝ × ℝ // z ∈ quadrant η ∧ z ≠ (0, 0)}

/-- `T_Q` on its source domain `Q_η \ {c}`, CTMAIN-ORDER §B.3 L.261. -/
noncomputable def transportQ (η : ℝ) (r p : ℝ × ℝ → ℝ) (z : Punctured η) : ℝ :=
  (∫ t in (0 : ℝ)..z.1.1, radiusA η r (t, z.1.2) * p (t, z.1.2) /
    (2 * Real.sqrt (r (t, z.1.2)))) / Real.sqrt (r z.1)

/-- `T_P` on its source domain `Q_η \ {c}`, CTMAIN-ORDER §B.3 L.261. -/
noncomputable def transportP (η : ℝ) (r q : ℝ × ℝ → ℝ) (z : Punctured η) : ℝ :=
  (∫ t in (0 : ℝ)..z.1.2, radiusB η r (z.1.1, t) * q (z.1.1, t) /
    (2 * Real.sqrt (r (z.1.1, t)))) / Real.sqrt (r z.1)

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 L.263): a bounded field
is bounded pointwise by its quadrant supremum. -/
theorem gtAxc_abs_le_fieldSup {η : ℝ} {p : ℝ × ℝ → ℝ}
    (hp : IsTransportField η p) {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    |p z| ≤ fieldSup η p := by
  rcases hp.2 with ⟨S, hS⟩
  apply le_csSup
  · refine ⟨S, ?_⟩
    rintro v ⟨w, hw, rfl⟩
    exact hS w hw
  · exact ⟨z, hz, rfl⟩

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 L.260-L.265): a horizontal
section of a bounded measurable field is measurable on every open source
integration interval. -/
theorem measurable_sliceQ {η : ℝ} {p : ℝ × ℝ → ℝ}
    (hp : IsTransportField η p) {x y : ℝ}
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    AEStronglyMeasurable (fun t => p (t, y)) (volume.restrict (Ioo 0 x)) := by
  have hm : Measurable (fun t : ℝ => Set.indicator (quadrant η) p (t, y)) :=
    hp.1.comp (measurable_id.prodMk measurable_const)
  apply hm.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hmem : (t, y) ∈ quadrant η := ⟨⟨ht.1.le, ht.2.le.trans hx.2⟩, hy⟩
  simp [Set.indicator_of_mem hmem]

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 L.260-L.265): a vertical
section of a bounded measurable field is measurable on every open source
integration interval. -/
theorem measurable_sliceP {η : ℝ} {p : ℝ × ℝ → ℝ}
    (hp : IsTransportField η p) {x y : ℝ}
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    AEStronglyMeasurable (fun t => p (x, t)) (volume.restrict (Ioo 0 y)) := by
  have hm : Measurable (fun t : ℝ => Set.indicator (quadrant η) p (x, t)) :=
    hp.1.comp (measurable_const.prodMk measurable_id)
  apply hm.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hmem : (x, t) ∈ quadrant η := ⟨hx, ⟨ht.1.le, ht.2.le.trans hy.2⟩⟩
  simp [Set.indicator_of_mem hmem]

end CriticalCollapse.AxcK3Verified
