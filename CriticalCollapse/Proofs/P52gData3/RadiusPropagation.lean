module

public import CriticalCollapse.Proofs.P52gData3.RadiusJets
public import CriticalCollapse.Proofs.P52gData3.TaylorOde
public import CriticalCollapse.Proofs.P52gData3.RadiusAsymptotics

@[expose] public section

namespace CriticalCollapse.P52gData

open Set

/-- P52-GAPS L.157: one constant dominates the finitely many radius
derivative constants through the source order k+1. -/
noncomputable def radiusAllConstant (k : ℕ) (L D : ℝ) : ℝ :=
  1 + ∑ j ∈ Finset.range (k + 2), radiusJetConstant L D j

/-- Graph node P52G-DATAR (P52-GAPS L.157): a single positive constant
controls all derivative orders required by the source. -/
theorem radiusAllConstant_bounds {k : ℕ} {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) :
    0 < radiusAllConstant k L D ∧
      ∀ j ≤ k + 1, radiusJetConstant L D j ≤ radiusAllConstant k L D := by
  have hsum : 0 ≤ ∑ j ∈ Finset.range (k + 2), radiusJetConstant L D j :=
    Finset.sum_nonneg (fun j _ => radiusJetConstant_nonneg hL hD j)
  constructor
  · dsimp [radiusAllConstant]; linarith
  · intro j hj
    have hh := Finset.single_le_sum
      (fun i (_ : i ∈ Finset.range (k + 2)) => radiusJetConstant_nonneg hL hD i)
      (show j ∈ Finset.range (k + 2) by simp only [Finset.mem_range]; omega)
    dsimp [radiusAllConstant]
    linarith

/-- Graph node P52G-DATAR (P52-GAPS L.157): the uniform first
radius bounds propagate to all within-domain radius derivatives through
order k+1, by the commuted ODE and the amended Taylor bounds. -/
theorem RadiusEdge.derivative_bounds {k : ℕ} {ε w C_H T D : ℝ}
    {d : EdgeCoefficients k ε w C_H} (e : RadiusEdge d T)
    (hT : 0 < T) (hT1 : T ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hw : 0 ≤ w) (hCH : 0 ≤ C_H) (hD : 0 ≤ D)
    (hq0 : ∀ V ∈ Icc 0 T, |e.radius V| ≤ 2 * ε)
    (hq1 : ∀ V ∈ Icc 0 T, |derivWithin e.radius (Icc 0 T) V| ≤ D * ε ^ (w + 1)) :
    ∀ V ∈ Icc 0 T, ∀ j ≤ k + 1,
      |iteratedDerivWithin j e.radius (Icc 0 T) V| ≤
        radiusAllConstant k ((k + 1) * C_H) D * ε ^ (j * w + 1) := by
  let s := Icc (0 : ℝ) T
  let a := deriv (Ode.taylorPoly k d.logLapse)
  let b := fun V => (deriv (Ode.taylorPoly k d.scalar) V) ^ 2
  let L : ℝ := (k + 1) * C_H
  have hs := uniqueDiffOn_Icc hT
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have ha : ContDiffOn ℝ (k - 1 : ℕ) a s :=
    ((Ode.contDiff_deriv_taylorPoly k d.logLapse).of_le (by simp)).contDiffOn
  have hb : ContDiffOn ℝ (k - 1 : ℕ) b s :=
    (((Ode.contDiff_deriv_taylorPoly k d.scalar).pow 2).of_le (by simp)).contDiffOn
  have heq : EqOn (derivWithin (derivWithin e.radius s) s)
      (a * derivWithin e.radius s - b * e.radius) s := e.equation
  have hpow (j : ℕ) : ε ^ ((j : ℝ) * w + 1) = ε * (ε ^ w) ^ j := by
    rw [Real.rpow_add hε, Real.rpow_one, mul_comm]
    congr 1
    rw [mul_comm (j : ℝ) w, Real.rpow_mul hε.le, Real.rpow_natCast]
  have hp : ∀ V ∈ s, |derivWithin e.radius s V| ≤ D * ε * ε ^ w := by
    intro V hV
    have hh := hq1 V hV
    rw [Real.rpow_add hε w 1, Real.rpow_one] at hh
    nlinarith
  have hj := datar_radius_jets hs hε.le (Real.rpow_nonneg hε.le w) hL hD
    e.regular ha hb heq
    (fun i _ V hV => (d.firstDerivative_jets hs hV ⟨hV.1, hV.2.trans hT1⟩
      hε hε1 hw hCH i).1)
    (fun i _ V hV => d.squareDerivative_jets hs hV ⟨hV.1, hV.2.trans hT1⟩
      hε hε1 hw hCH i) hq0 hp
  intro V hV j hjk
  have hh := hj V hV j hjk
  have hC := (radiusAllConstant_bounds (k := k) hL hD).2 j hjk
  rw [hpow]
  apply hh.trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hε.le) (pow_nonneg (Real.rpow_nonneg hε.le w) j)

/-- Graph node P52G-DATAR (P52-GAPS L.157): integration of the next
radius derivative gives the V factor in every radius-jet increment. -/
theorem RadiusEdge.derivative_increments {k : ℕ} {ε w C_H T C : ℝ}
    {d : EdgeCoefficients k ε w C_H} (e : RadiusEdge d T)
    (hk : 1 ≤ k) (hT : 0 < T)
    (hbound : ∀ V ∈ Icc 0 T, ∀ j ≤ k + 1,
      |iteratedDerivWithin j e.radius (Icc 0 T) V| ≤ C * ε ^ (j * w + 1)) :
    ∀ i ≤ k - 1, ∀ V ∈ Icc 0 T,
      |iteratedDerivWithin (i + 1) e.radius (Icc 0 T) V -
        iteratedDerivWithin (i + 1) e.radius (Icc 0 T) 0| ≤
      C * ε ^ ((i + 2) * w + 1) * V := by
  intro i hi V hV
  have hi2 : i + 2 ≤ k + 1 := by omega
  have hdiff := e.regular.differentiableOn_iteratedDerivWithin
    (m := i + 1) (by exact_mod_cast (show i + 1 < k + 1 by omega)) (uniqueDiffOn_Icc hT)
  have hdb : ∀ x ∈ Icc 0 T,
      ‖derivWithin (iteratedDerivWithin (i + 1) e.radius (Icc 0 T)) (Icc 0 T) x‖ ≤
        C * ε ^ ((i + 2) * w + 1) := by
    intro x hx
    rw [Real.norm_eq_abs, ← iteratedDerivWithin_succ]
    simpa only [Nat.add_assoc, Nat.reduceAdd, Nat.cast_add, Nat.cast_ofNat] using hbound x hx (i + 2) hi2
  have hh := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_derivWithin_le hdiff hdb
    ⟨le_rfl, hT.le⟩ hV
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hV.1] using hh

end CriticalCollapse.P52gData
