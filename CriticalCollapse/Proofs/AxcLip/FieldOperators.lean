module

public import CriticalCollapse.Proofs.AxcLip.TransportContinuity
public import CriticalCollapse.Proofs.AxcLip.Transpose

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory AxcK3Verified

/-- The actual topological subtype used for bounded continuous fields,
CTMAIN-ORDER §B.4 L.292,L.330. -/
abbrev Domain (η : ℝ) := {z : ℝ × ℝ // z ∈ quadrant η ∧ z ≠ (0, 0)}

/-- The coordinate swap on the punctured function domain, CTMAIN-ORDER
§B.3 L.263 and §B.4 L.316. -/
def swapPoint {η : ℝ} (z : Domain η) : Domain η :=
  ⟨(z.1.2, z.1.1), ⟨z.2.1.2, z.2.1.1⟩,
    fun he => z.2.2 (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))⟩

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.316):
the coordinate swap is continuous on the punctured quadrant. -/
theorem swapPoint_continuous (η : ℝ) : Continuous (swapPoint (η := η)) :=
  (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _

/-- Transposition of a bounded continuous input, CTMAIN-ORDER §B.4 L.316. -/
noncomputable def swapField {η : ℝ} (f : Field η) : Field η :=
  f.compContinuous ⟨swapPoint, swapPoint_continuous η⟩

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.316):
transposition preserves the field norm bound. -/
theorem swapField_norm_le {η : ℝ} (f : Field η) : ‖swapField f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
    (fun z => f.norm_coe_le_norm (swapPoint z))

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.316):
the transposed field has the transposed zero representative. -/
theorem representative_swapField {η : ℝ} (f : Field η) :
    representative (swapField f) = fun z => representative f (z.2, z.1) := by
  classical
  funext z
  by_cases hz : z ∈ quadrant η ∧ z ≠ (0, 0)
  · have hs : (z.2, z.1) ∈ quadrant η ∧ (z.2, z.1) ≠ (0, 0) :=
      ⟨⟨hz.1.2, hz.1.1⟩, fun he => hz.2 (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))⟩
    simp only [representative, dite_eq_left hz, dite_eq_left hs]
    rfl
  · have hs : ¬((z.2, z.1) ∈ quadrant η ∧ (z.2, z.1) ≠ (0, 0)) := by
      intro h
      apply hz
      exact ⟨⟨h.1.2, h.1.1⟩, fun he => h.2 (by rw [he])⟩
    simp only [representative, dite_eq_right hz, dite_eq_right hs]

/-- T_Q as a bounded continuous field operator, CTMAIN-ORDER §B.3
L.261-L.263 and §B.4 L.299-L.307. Continuity is proved by domination. -/
noncomputable def qField {η a b : ℝ} (R : Radius η a b (1 / 50)) (f : Field η) : Field η :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : Domain η => transportQ η R.r (representative f) ⟨z.1, z.2⟩)
    (by
      have hc := transportQ_continuousOn R (representative_sourceField f)
      have h := hc.comp_continuous continuous_subtype_val (fun z : Domain η => z.2)
      convert h using 1
      funext z
      exact (sourceQForComposition_eq z.2.1 z.2.2).symm)
    (ratioQSup η R.r * ‖f‖)
    (fun z => by
      rw [Real.norm_eq_abs]
      exact transportQ_abs_le R (sourceField_isTransportField R.eta_pos.le (representative_sourceField f))
        R.ratioSup_nonneg.1 (norm_nonneg f) (fun w _ => representative_abs_le_norm f w)
        (fun _ hw => R.le_ratioQSup hw) ⟨z.1, z.2⟩)

/-- T_P as a bounded continuous field operator, by the exact symmetry in
CTMAIN-ORDER §B.3 L.263 and §B.4 L.316. -/
noncomputable def pField {η a b : ℝ} (R : Radius η a b (1 / 50)) (f : Field η) : Field η :=
  swapField (qField (transposeRadius R) (swapField f))

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.3 L.261):
the bundled horizontal operator evaluates to the source integral. -/
theorem qField_apply {η a b : ℝ} (R : Radius η a b (1 / 50)) (f : Field η)
    (z : Domain η) : qField R f z = transportQ η R.r (representative f) ⟨z.1, z.2⟩ := rfl

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.3 L.261):
the bundled vertical operator evaluates to the source integral. -/
theorem pField_apply {η a b : ℝ} (R : Radius η a b (1 / 50)) (f : Field η)
    (z : Domain η) : pField R f z = transportP η R.r (representative f) ⟨z.1, z.2⟩ := by
  change transportQ η (transposeRadius R).r (representative (swapField f))
    ⟨(z.1.2, z.1.1), (swapPoint z).2⟩ = _
  rw [representative_swapField]
  exact transportQ_swap R (representative f) ⟨z.1, z.2⟩

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.307-L.318):
the horizontal operator has norm bound 2 gamma. -/
theorem qField_norm_le {η a b γ : ℝ} (R : Radius η a b (1 / 50))
    (hγ : 0 ≤ γ) (hab : a / b ≤ γ) (f : Field η) :
    ‖qField R f‖ ≤ 2 * γ * ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  rw [Real.norm_eq_abs, qField_apply]
  exact transportQ_abs_le R (sourceField_isTransportField R.eta_pos.le (representative_sourceField f))
    (by positivity) (norm_nonneg f) (fun w _ => representative_abs_le_norm f w)
    (fun _ hw => radius_Qratio_le R hγ hab hw) ⟨z.1, z.2⟩

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.307-L.318):
the vertical operator has norm bound 2 gamma. -/
theorem pField_norm_le {η a b γ : ℝ} (R : Radius η a b (1 / 50))
    (hγ : 0 ≤ γ) (hba : b / a ≤ γ) (f : Field η) :
    ‖pField R f‖ ≤ 2 * γ * ‖f‖ := by
  exact (swapField_norm_le _).trans ((qField_norm_le (transposeRadius R) hγ hba _).trans
    (mul_le_mul_of_nonneg_left (swapField_norm_le f) (by positivity)))

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.316):
the horizontal radius-perturbation estimate holds in the actual Banach norm. -/
theorem qField_radius_norm_le {η a b m γ d : ℝ}
    (R S : Radius η a b (1 / 50)) (hm : 0 < m) (hmb : m ≤ b)
    (hγ : 1 ≤ γ) (hab : a / b ≤ γ) (hd : 0 ≤ d)
    (hΔr : ∀ z ∈ quadrant η, |R.r z - S.r z| ≤ z.1 * z.2 * d)
    (hΔA : ∀ z ∈ quadrant η, |radiusA η R.r z - radiusA η S.r z| ≤ z.1 * d)
    (f : Field η) : ‖qField R f - qField S f‖ ≤ 6 * γ * ‖f‖ * η * d / m := by
  have hη := R.eta_pos.le
  have hγ0 : 0 ≤ γ := by linarith
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  change |qField R f z - qField S f z| ≤ _
  rw [qField_apply, qField_apply]
  exact gtAxcLipschitz_transportQ_radius R S hm hmb hγ hab (norm_nonneg f) hd
    (sourceField_isTransportField R.eta_pos.le (representative_sourceField f))
    (fun w _ => representative_abs_le_norm f w) hΔr hΔA ⟨z.1, z.2⟩

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.316):
the vertical radius-perturbation estimate holds in the actual Banach norm. -/
theorem pField_radius_norm_le {η a b m γ d : ℝ}
    (R S : Radius η a b (1 / 50)) (hm : 0 < m) (hma : m ≤ a)
    (hγ : 1 ≤ γ) (hba : b / a ≤ γ) (hd : 0 ≤ d)
    (hΔr : ∀ z ∈ quadrant η, |R.r z - S.r z| ≤ z.1 * z.2 * d)
    (hΔB : ∀ z ∈ quadrant η, |radiusB η R.r z - radiusB η S.r z| ≤ z.2 * d)
    (f : Field η) : ‖pField R f - pField S f‖ ≤ 6 * γ * ‖f‖ * η * d / m := by
  have hη := R.eta_pos.le
  have hγ0 : 0 ≤ γ := by linarith
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  change |pField R f z - pField S f z| ≤ _
  rw [pField_apply, pField_apply]
  exact gtAxcLipschitz_transportP_radius R S hm hma hγ hba (norm_nonneg f) hd
    (sourceField_isTransportField R.eta_pos.le (representative_sourceField f))
    (fun w _ => representative_abs_le_norm f w) hΔr hΔB ⟨z.1, z.2⟩

end CriticalCollapse.AxcLip
