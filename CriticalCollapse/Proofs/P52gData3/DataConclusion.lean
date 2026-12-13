module

public import CriticalCollapse.Proofs.P52gData3.RadiusData

@[expose] public section

namespace CriticalCollapse.P52gData

open Set

/-- P52-GAPS L.157: the supremum P of the absolute outgoing radius
derivative on the closed data edge. -/
noncomputable def radiusDerivativeSup {k : ℕ} {ε w C_H T : ℝ}
    {d : EdgeCoefficients k ε w C_H} (e : RadiusEdge d T) : ℝ :=
  sSup ((fun V => |derivWithin e.radius (Icc 0 T) V|) '' Icc 0 T)

/-- Graph node P52G-DATAR (P52-GAPS L.157): a uniform pointwise outgoing
bound is also the stated bound on the supremum P. -/
theorem radiusDerivativeSup_le {k : ℕ} {ε w C_H T B : ℝ}
    {d : EdgeCoefficients k ε w C_H} (e : RadiusEdge d T) (hT : 0 < T)
    (hbound : ∀ V ∈ Icc 0 T, |derivWithin e.radius (Icc 0 T) V| ≤ B) :
    radiusDerivativeSup e ≤ B := by
  apply csSup_le
  · exact ⟨_, ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩⟩
  · rintro _ ⟨V, hV, rfl⟩
    exact hbound V hV

/-- Graph node P52G-DATAR (P52-GAPS L.156–157): the lapse
increment is expressed with within-edge derivatives and the original Taylor
coefficient, including order zero. -/
theorem EdgeCoefficients.lapse_increments_within {k : ℕ} {ε w C_H T : ℝ}
    (d : EdgeCoefficients k ε w C_H) (hT : 0 < T) (hT1 : T ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : 0 ≤ w) (hCH : 0 ≤ C_H)
    {i : ℕ} (hi : i ≤ k) {V : ℝ} (hV : V ∈ Icc 0 T) :
    |iteratedDerivWithin i (Ode.taylorPoly k d.logLapse) (Icc 0 T) V - d.logLapse i| ≤
      ((k + 1) * C_H) * ε ^ ((i + 1) * w) * V := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
    (((Ode.contDiff_taylorPoly k d.logLapse).of_le (by simp)).contDiffAt) hV]
  have hh := (d.iteratedIncrement_bounds (m := i) hε hε1 hw hCH
    ⟨hV.1, hV.2.trans hT1⟩).1
  rw [iteratedTaylor_at_zero k d.logLapse hi] at hh
  simpa only [Nat.cast_add, Nat.cast_one] using hh

/-- P52G-DATAR's full amended conclusion (P52-GAPS L.156–157 and source
L.1971–1978). `backgroundJet` is the original radius trace jet at the corner;
the lapse Taylor coefficients are the original lapse trace jets. The final
field states the multiplicative C-4 error without asymptotic shorthand. -/
structure DatarEstimates {k : ℕ} {ε w C_H T : ℝ}
    {d : EdgeCoefficients k ε w C_H} (e : RadiusEdge d T)
    (κ δ C : ℝ) (backgroundJet : ℕ → ℝ) : Prop where
  absorption : C * ε ^ w ≤ 1 / 2
  supremum : radiusDerivativeSup e ≤ C * ε ^ (w + 1)
  radius : ∀ V ∈ Icc 0 T, e.radius V ≤ 2 * ε
  outgoing : ∀ V ∈ Icc 0 T,
    |derivWithin e.radius (Icc 0 T) V| ≤ C * ε ^ (w + 1)
  radiusIncrement : ∀ V ∈ Icc 0 T,
    |e.radius V - backgroundJet 0| ≤ C * ε ^ (w + 1) * V
  derivatives : ∀ j ≤ k + 1, ∀ V ∈ Icc 0 T,
    |iteratedDerivWithin j e.radius (Icc 0 T) V| ≤ C * ε ^ (j * w + 1)
  corner : ∀ j ≤ k + 1, iteratedDerivWithin j e.radius (Icc 0 T) 0 = backgroundJet j
  derivativeIncrements : ∀ i ≤ k - 1, ∀ V ∈ Icc 0 T,
    |iteratedDerivWithin (i + 1) e.radius (Icc 0 T) V - backgroundJet (i + 1)| ≤
      C * ε ^ ((i + 2) * w + 1) * V
  lapseIncrements : ∀ i ≤ k - 1, ∀ V ∈ Icc 0 T,
    |iteratedDerivWithin i (Ode.taylorPoly k d.logLapse) (Icc 0 T) V - d.logLapse i| ≤
      C * ε ^ ((i + 1) * w) * V
  radiusC4 : ∀ V ∈ Icc 0 T, |e.radius V - ε / 2| ≤ C * ε ^ (w + 1)
  outgoingC4 : ∀ V ∈ Icc 0 T, ∃ error : ℝ, |error| ≤ C * ε ^ δ ∧
    derivWithin e.radius (Icc 0 T) V = (κ / 2) * ε ^ (w + 1) * (1 + error)

/-- Graph node P52G-DATAR (C-4, source L.1976): an absolute error at the
leading scale is the source multiplicative error, because kappa is positive. -/
theorem datar_relative_error {p κ ε w δ B : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hbound : |p - (κ / 2) * ε ^ (w + 1)| ≤ B * ε ^ (w + 1) * ε ^ δ) :
    ∃ error : ℝ, |error| ≤ (2 / κ * B) * ε ^ δ ∧
      p = (κ / 2) * ε ^ (w + 1) * (1 + error) := by
  let lead := (κ / 2) * ε ^ (w + 1)
  have hlead : 0 < lead := by dsimp [lead]; positivity
  refine ⟨(p - lead) / lead, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hlead]
    apply (div_le_iff₀ hlead).mpr
    have he : ((2 / κ * B) * ε ^ δ) * lead = B * ε ^ (w + 1) * ε ^ δ := by
      dsimp [lead]
      field_simp
    rw [he]
    exact hbound
  · change p = lead * (1 + (p - lead) / lead)
    field_simp
    ring

end CriticalCollapse.P52gData
