module

public import CriticalCollapse.Proofs.AxcEU.IFSystem

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set MeasureTheory

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
smaller closed quadrants are contained in larger ones. -/
theorem quadrant_mono {η θ : ℝ} (h : η ≤ θ) : quadrant η ⊆ quadrant θ :=
  fun _ hz => ⟨⟨hz.1.1, hz.1.2.trans h⟩, ⟨hz.2.1, hz.2.2.trans h⟩⟩

/-- Restriction of a punctured source field to a smaller quadrant,
CTMAIN-ORDER §B.5 L.350 and review C-4. -/
noncomputable def restrictField {η θ : ℝ} (h : η ≤ θ) (f : Field θ) : Field η :=
  f.compContinuous ⟨(fun z => ⟨z.1, quadrant_mono h z.2.1, z.2.2⟩),
    continuous_subtype_val.subtype_mk _⟩

/-- Restriction of the three source fields, CTMAIN-ORDER §B.5 L.350. -/
noncomputable def restrictInput {η θ : ℝ} (h : η ≤ θ) (U : Input θ) : Input η :=
  ⟨restrictField h U.gr, restrictField h U.gω, restrictField h U.p⟩

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
restriction never increases a source sup norm. -/
theorem restrictField_norm_le {η θ : ℝ} (h : η ≤ θ) (f : Field θ) :
    ‖restrictField h f‖ ≤ ‖f‖ := BoundedContinuousFunction.norm_compContinuous_le _ _

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
any given upper bounds remain valid on every smaller quadrant. -/
theorem restrictInput_inBall {η θ PiBound G : ℝ} (h : η ≤ θ) {U : Input θ}
    (hU : InBall PiBound G U) : InBall PiBound G (restrictInput h U) :=
  ⟨(restrictField_norm_le h U.gr).trans hU.1,
    (restrictField_norm_le h U.gω).trans hU.2.1,
    (restrictField_norm_le h U.p).trans hU.2.2⟩

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
the zero representatives of a field and its restriction agree everywhere
in the smaller quadrant, including the arbitrarily assigned corner value. -/
theorem representative_restrict {η θ : ℝ} (h : η ≤ θ) (f : Field θ)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    representative (restrictField h f) z = representative f z := by
  classical
  by_cases hn : z = (0, 0)
  · simp [representative, hn]
  · unfold representative
    rw [dite_eq_left (show z ∈ quadrant η ∧ z ≠ (0, 0) from ⟨hz, hn⟩),
      dite_eq_left (show z ∈ quadrant θ ∧ z ≠ (0, 0) from ⟨quadrant_mono h hz, hn⟩)]
    rfl

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
rectangular integrals depend only on the values in the smaller quadrant. -/
theorem rectangleIntegral_congr_on {η : ℝ} {f g : ℝ × ℝ → ℝ}
    (heq : EqOn f g (quadrant η)) {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    rectangleIntegral f z = rectangleIntegral g z := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hz.1.1] at hs
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hz.2.1] at ht
  exact heq (x := (s, t)) ⟨⟨hs.1, hs.2.trans hz.1.2⟩, ⟨ht.1, ht.2.trans hz.2.2⟩⟩

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
the I-r reconstruction commutes with restriction. -/
theorem reconstructedR_restrict {η θ : ℝ} (h : η ≤ θ) (e : Edges) (U : Input θ)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    reconstructedR e (restrictInput h U) z = reconstructedR e U z := by
  unfold reconstructedR
  dsimp only [restrictInput]
  rw [rectangleIntegral_congr_on (fun _ hw => representative_restrict h U.gr hw) hz]

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
the I-omega reconstruction commutes with restriction. -/
theorem reconstructedOmega_restrict {η θ : ℝ} (h : η ≤ θ) (e : Edges) (U : Input θ)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    reconstructedOmega e (restrictInput h U) z = reconstructedOmega e U z := by
  unfold reconstructedOmega
  dsimp only [restrictInput]
  rw [rectangleIntegral_congr_on (fun _ hw => representative_restrict h U.gω hw) hz]

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
the explicit derivative A in T-Q commutes with restriction. -/
theorem coefficientA_restrict {η θ : ℝ} (h : η ≤ θ) (e : Edges) (ηe : ℝ) (U : Input θ)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    coefficientA e ηe (restrictInput h U) z = coefficientA e ηe U z := by
  unfold coefficientA
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hz.1.1] at ht
  exact representative_restrict h U.gr ⟨⟨ht.1, ht.2.trans hz.1.2⟩, hz.2⟩

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
the explicit derivative B in T-P commutes with restriction. -/
theorem coefficientB_restrict {η θ : ℝ} (h : η ≤ θ) (e : Edges) (ηe : ℝ) (U : Input θ)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    coefficientB e ηe (restrictInput h U) z = coefficientB e ηe U z := by
  unfold coefficientB
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hz.2.1] at ht
  exact representative_restrict h U.gr ⟨hz.1, ⟨ht.1, ht.2.trans hz.2.2⟩⟩

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.350):
restriction preserves all four joint IF equations. Each integral stays
inside the smaller quadrant, so no regularity of either solution is needed. -/
theorem ifSystem_restrict {η θ ηe Λ : ℝ} {e : Edges} {U : Input θ} {Q : Field θ}
    (hsize : η ≤ θ) (h : IsIFSystem e ηe Λ U Q) :
    IsIFSystem e ηe Λ (restrictInput hsize U) (restrictField hsize Q) := by
  let embed : Domain η → Domain θ := fun z => ⟨z.1, quadrant_mono hsize z.2.1, z.2.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [reconstructedR_restrict hsize e U z.2.1]
    exact h.radius_pos (embed z)
  · intro z
    rw [reconstructedR_restrict hsize e U z.2.1,
      reconstructedOmega_restrict hsize e U z.2.1]
    exact h.source_r (embed z)
  · intro z
    rw [reconstructedOmega_restrict hsize e U z.2.1]
    exact h.source_omega (embed z)
  · intro z
    rw [reconstructedR_restrict hsize e U z.2.1]
    change Real.sqrt (reconstructedR e U z.1) * U.p (embed z) = _
    rw [h.transport_p (embed z)]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le z.2.1.2.1] at ht
    have hw : (z.1.1, t) ∈ quadrant η := ⟨z.2.1.1, ⟨ht.1, ht.2.trans z.2.1.2.2⟩⟩
    dsimp only [embed]
    rw [coefficientB_restrict hsize e ηe U hw,
      reconstructedR_restrict hsize e U hw, representative_restrict hsize Q hw]
  · intro z
    rw [reconstructedR_restrict hsize e U z.2.1]
    change Real.sqrt (reconstructedR e U z.1) * Q (embed z) = _
    rw [h.transport_q (embed z)]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le z.2.1.1.1] at ht
    have hw : (t, z.1.2) ∈ quadrant η := ⟨⟨ht.1, ht.2.trans z.2.1.1.2⟩, z.2.1.2⟩
    dsimp only [embed]
    rw [coefficientA_restrict hsize e ηe U hw,
      reconstructedR_restrict hsize e U hw]
    have hrep : representative (restrictInput hsize U).p (t, z.1.2) =
        representative U.p (t, z.1.2) := representative_restrict hsize U.p hw
    rw [hrep]

end CriticalCollapse.AxcEU
