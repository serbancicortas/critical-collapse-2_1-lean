module

public import CriticalCollapse.Proofs.P52gData3.RadiusBound
public import CriticalCollapse.Proofs.P52gData3.Smallness

@[expose] public section

namespace CriticalCollapse.P52gData

open Set

/-- The unfrozen radius edge of source L.1958–1964: a classical `C^(k+1)`
function on the closed interval satisfying the radius ODE with the prescribed
Taylor scalar and log-lapse data. Initial values are supplied separately.
No regularity outside the interval is required. -/
structure RadiusEdge {k : ℕ} {ε w C_H : ℝ}
    (d : EdgeCoefficients k ε w C_H) (T : ℝ) where
  radius : ℝ → ℝ
  regular : ContDiffOn ℝ (k + 1) radius (Icc 0 T)
  equation : ∀ V ∈ Icc 0 T,
    derivWithin (derivWithin radius (Icc 0 T)) (Icc 0 T) V =
      deriv (Ode.taylorPoly k d.logLapse) V * derivWithin radius (Icc 0 T) V -
        (deriv (Ode.taylorPoly k d.scalar) V) ^ 2 * radius V

/-- P52-GAPS L.157: explicit uniform first-radius-derivative constant.
The source kappa is determined by `(n, |Lambda|)`. -/
noncomputable def radiusBoundConstant (k : ℕ) (C_H κ : ℝ) : ℝ :=
  2 * (κ / 2 + C_H + ((k + 1) * C_H) ^ 2)

/-- P52-GAPS L.157: explicit constant for the outgoing derivative increment,
depending only on the Taylor order, the hypothesis constant and kappa. -/
noncomputable def radiusIncrementConstant (k : ℕ) (C_H κ : ℝ) : ℝ :=
  ((k + 1) * C_H) * radiusBoundConstant k C_H κ +
    ((k + 1) * C_H) ^ 2 * (1 + radiusBoundConstant k C_H κ)

/-- P52G-DATAR (P52-GAPS L.156–157): the actual Taylor
radius edge satisfies the uniform ODE bound and both first increments, once
the explicitly displayed small coefficient has been absorbed. -/
theorem RadiusEdge.first_bounds {k : ℕ} (hk : 1 ≤ k) {ε w C_H κ δ T : ℝ}
    {d : EdgeCoefficients k ε w C_H} (e : RadiusEdge d T)
    (hT : 0 < T) (hT1 : T ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hw : 0 ≤ w) (hCH : 0 ≤ C_H) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hsmallq : C_H * ε ^ w ≤ 1 / 4)
    (hsmall : (((k + 1) * C_H) + ((k + 1) * C_H) ^ 2) * ε ^ w ≤ 1 / 2)
    (hH5 : |e.radius 0 - ε / 2| ≤ C_H * ε ^ (w + 1))
    (hH7 : |derivWithin e.radius (Icc 0 T) 0 - (κ / 2) * ε ^ (w + 1)| ≤
      C_H * ε ^ (w + 1) * ε ^ δ) :
    ∀ V ∈ Icc 0 T,
      |derivWithin e.radius (Icc 0 T) V| ≤ radiusBoundConstant k C_H κ * ε ^ (w + 1) ∧
      |e.radius V - e.radius 0| ≤ radiusBoundConstant k C_H κ * ε ^ (w + 1) * V ∧
      |derivWithin e.radius (Icc 0 T) V - derivWithin e.radius (Icc 0 T) 0| ≤
        radiusIncrementConstant k C_H κ * ε ^ (2 * w + 1) * V := by
  have hud := uniqueDiffOn_Icc hT
  have hq : DifferentiableOn ℝ e.radius (Icc 0 T) :=
    e.regular.differentiableOn (by norm_cast)
  have hp : DifferentiableOn ℝ (derivWithin e.radius (Icc 0 T)) (Icc 0 T) :=
    (e.regular.derivWithin hud (m := 1) (by norm_cast; omega)).differentiableOn (by norm_num)
  have hinit := datar_initial_radius_bounds hε hsmallq hH5
  have hq0 : |e.radius 0| ≤ ε := by
    rw [abs_of_nonneg (by linarith [hinit.1] : 0 ≤ e.radius 0)]
    exact hinit.2
  have hp0 := datar_initial_outgoing_bound hε hε1 hδ hCH hκ hH7
  have hpow : ε ^ (w + 1) = ε * ε ^ w := by
    rw [Real.rpow_add hε w 1, Real.rpow_one, mul_comm]
  have hp0' : |derivWithin e.radius (Icc 0 T) 0| ≤ (κ / 2 + C_H) * ε * ε ^ w := by
    simpa only [hpow, mul_assoc] using hp0
  have hL : 0 ≤ (k + 1 : ℝ) * C_H := by positivity
  have ha : ∀ x ∈ Icc 0 T, |deriv (Ode.taylorPoly k d.logLapse) x| ≤
      ((k + 1) * C_H) * ε ^ w := by
    intro x hx
    exact (d.derivative_bounds hε hε1 hw hCH ⟨hx.1, hx.2.trans hT1⟩).1
  have hb : ∀ x ∈ Icc 0 T, |(deriv (Ode.taylorPoly k d.scalar) x) ^ 2| ≤
      ((k + 1) * C_H) ^ 2 * (ε ^ w) ^ 2 := by
    intro x hx
    have hh := (d.derivative_bounds hε hε1 hw hCH ⟨hx.1, hx.2.trans hT1⟩).2
    rw [abs_pow]
    calc
      |deriv (Ode.taylorPoly k d.scalar) x| ^ 2 ≤ (((k + 1) * C_H) * ε ^ w) ^ 2 := by
        gcongr
      _ = _ := by ring
  have hh := datar_scaled_system_bound hT hT1 hε.le (Real.rpow_nonneg hε.le w)
    (Real.rpow_le_one hε.le hε1 hw) hL (by positivity : 0 ≤ κ / 2 + C_H)
    hsmall hq hp (fun _ _ => rfl) e.equation ha hb hq0 hp0'
  have hpow2 : ε ^ (2 * w + 1) = ε * (ε ^ w) ^ 2 := by
    rw [Real.rpow_add hε (2 * w) 1, Real.rpow_one, mul_comm]
    congr 1
    rw [mul_comm (2 : ℝ) w, Real.rpow_mul hε.le, Real.rpow_two]
  intro V hV
  simpa only [radiusBoundConstant, radiusIncrementConstant, hpow, hpow2,
    Nat.cast_add, Nat.cast_one, mul_assoc, add_assoc] using hh V hV

end CriticalCollapse.P52gData
