module

public import CriticalCollapse.Proofs.Reg41b.ScalarU

@[expose] public section

namespace CriticalCollapse.B0

open Set

/-- Graph node B0-REG41#R0-order01, R0.5:
the logarithmic lapse u derivative satisfies the V transport equation. -/
theorem reg41_lapse_VU {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    EqOn (partialV (toUV n '' regionII n Λ uIn)
      (partialU (toUV n '' regionII n Λ uIn) (fun q => Real.log (Ω2 q))))
      (fun p => -(partialU (toUV n '' regionII n Λ uIn) φ p *
        partialV (toUV n '' regionII n Λ uIn) φ p) + Λ / 2 * Ω2 p)
      (toUV n '' regionII n Λ uIn) := by
  obtain ⟨_, hU, hΩ, _, _, hpos, heqs⟩ := h.smoothSolution 2 le_rfl
  intro p hp
  rw [Calc.partialV_partialU_comm hU (reg41_subset_closure_interior hn hΛ)
    (hΩ.log fun q hq => (hpos q hq).ne') hp]
  have := (heqs p hp).2.2.1
  dsimp only
  linarith

/-- Graph node B0-REG41#R0-order01, R0.5:
the first u derivative of the logarithmic lapse extends continuously to the cone. -/
theorem b0Reg41R0_lapseU {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) {uIn : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    Reg41Ext (toUV n '' regionII n Λ uIn) (coneC0minus uIn)
      (partialU (toUV n '' regionII n Λ uIn) (fun q => Real.log (Ω2 q))) := by
  let R := toUV n '' regionII n Λ uIn
  let C := coneC0minus uIn
  obtain ⟨_, hU, hΩ, _, _, hpos, _⟩ := h.smoothSolution 3 (by norm_num)
  obtain ⟨pu, hpuc, hpue⟩ := b0Reg41R0_scalarU hn hΛ h
  obtain ⟨pv, hpvc, hpve⟩ := (h.pureVExtensions 1 le_rfl (by norm_num)).1
  have hpve' : EqOn pv (partialV R φ) R := hpve
  obtain ⟨_, Ω', _, _, _, hΩc, hΩe, _, _, _⟩ := b0Reg41R0_lapsePhi hn hΛ h
  have hHc : ContinuousOn (fun p => -(pu p * pv p) + Λ / 2 * Ω' p) (R ∪ C) :=
    (hpuc.mul hpvc).neg.add (continuousOn_const.mul hΩc)
  have hHe : EqOn (fun p => -(pu p * pv p) + Λ / 2 * Ω' p)
      (partialV R (partialU R (fun q => Real.log (Ω2 q)))) R := by
    intro p hp
    rw [reg41_lapse_VU (by omega) hΛ h hp]
    dsimp only
    rw [hpue hp, hpve' hp, hΩe hp]
  exact reg41_extend_of_partialV (by omega) hΛ
    ((Calc.contDiffOn_partialU hU (hΩ.log fun p hp => (hpos p hp).ne')).differentiableOn
      (by norm_num)) hHc hHe

/-- Graph node B0-REG41#R0-order01, R0.6:
the expanded u Raychaudhuri constraint supplies the second radius u derivative. -/
theorem reg41_radius_UU {n : ℕ} {Λ uIn : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    EqOn (partialU (toUV n '' regionII n Λ uIn) (partialU (toUV n '' regionII n Λ uIn) r))
      (fun p => partialU (toUV n '' regionII n Λ uIn) r p *
        partialU (toUV n '' regionII n Λ uIn) (fun q => Real.log (Ω2 q)) p -
        r p * (partialU (toUV n '' regionII n Λ uIn) φ p ^ 2))
      (toUV n '' regionII n Λ uIn) := by
  obtain ⟨_, hU, hΩ, hr, _, hpos, heqs⟩ := h.smoothSolution 2 le_rfl
  intro p hp
  exact reg41_ray_expanded hU (hΩ.differentiableOn (by norm_num))
    ((Calc.contDiffOn_partialU hU hr).differentiableOn (by norm_num)) hpos hp (1, 0) (r p)
    (partialU (toUV n '' regionII n Λ uIn) φ p) ((heqs p hp).2.2.2.1)

/-- Graph node B0-REG41#R0-order01, R0.6:
the second pure-u radius derivative extends continuously to the cone. -/
theorem b0Reg41R0_radiusUU {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) {uIn : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    Reg41Ext (toUV n '' regionII n Λ uIn) (coneC0minus uIn)
      (partialU (toUV n '' regionII n Λ uIn) (partialU (toUV n '' regionII n Λ uIn) r)) := by
  have hru := b0Reg41R0_radiusU hn hΛ h
  have hlu := b0Reg41R0_lapseU hn hΛ h
  have hpu := b0Reg41R0_scalarU hn hΛ h
  obtain ⟨r', _, hrc, hre, _, _⟩ := b0Reg41R0_radius hn hΛ h
  have hrext : Reg41Ext (toUV n '' regionII n Λ uIn) (coneC0minus uIn) r := ⟨r', hrc, hre⟩
  have hh := reg41Ext_add (reg41Ext_mul hru hlu)
    (reg41Ext_neg (reg41Ext_mul hrext (reg41Ext_mul hpu hpu)))
  apply reg41Ext_congr _ hh
  intro p hp
  rw [reg41_radius_UU h hp]
  dsimp only
  ring

end CriticalCollapse.B0
