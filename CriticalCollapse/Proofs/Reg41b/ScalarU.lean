module

public import CriticalCollapse.Proofs.Reg41b.LocalTransport
public import CriticalCollapse.Proofs.Reg41b.RadiusU

@[expose] public section

namespace CriticalCollapse.B0

open Set

/-- Graph node B0-REG41#R0-order01, R0.4:
the rectangle lower bound gives positive radius strictly above the curve. -/
theorem reg41_radius_pos_strict {n : ℕ} {Λ uIn : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : Reg41Inputs n Λ uIn Ω2 r φ) {u V : ℝ} (hu : uIn ≤ u) (hu0 : u < 0)
    (hV : b0VC n Λ u < V) (hV0 : V < 0) : 0 < r (u, V) := by
  obtain ⟨c, hc, hcr⟩ := h.radiusLowerBoundOnRectangles u hu0 V ⟨hV, hV0⟩
  exact hc.trans_le (hcr _ ⟨⟨hu, le_rfl⟩, le_rfl, hV0⟩)

/-- Graph node B0-REG41#R0-order01, R0.4:
the weighted scalar u derivative satisfies the nonsingular slice transport equation. -/
theorem reg41_scalarU_slice {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ)
    {u V : ℝ} (hu : uIn ≤ u) (hu0 : u < 0) (hV : b0VC n Λ u < V) (hV0 : V < 0) :
    HasDerivAt (fun t => Real.sqrt (r (u, t)) * partialU (toUV n '' regionII n Λ uIn) φ (u, t))
      (-(partialU (toUV n '' regionII n Λ uIn) r (u, V) *
        partialV (toUV n '' regionII n Λ uIn) φ (u, V)) / (2 * Real.sqrt (r (u, V)))) V := by
  let R := toUV n '' regionII n Λ uIn
  obtain ⟨_, hU, _, hr, hφ, _, heqs⟩ := h.smoothSolution 3 (by norm_num)
  have hp := reg41_mem_R_of hn hΛ hu hu0 hV hV0
  have hr0 := reg41_radius_pos_strict h hu hu0 hV hV0
  have hrd := reg41_slice_hasDerivAt hn hΛ (hr.differentiableOn (by norm_num)) hu hu0 hV hV0
  have hφd := reg41_slice_hasDerivAt hn hΛ
    ((Calc.contDiffOn_partialU hU hφ).differentiableOn (by norm_num)) hu hu0 hV hV0
  have hd := (hrd.sqrt hr0.ne').mul hφd
  apply hd.congr_deriv
  have hcomm := Calc.partialV_partialU_comm hU (reg41_subset_closure_interior hn hΛ)
    (hφ.of_le (by norm_num)) hp
  have he := (heqs _ hp).1
  rw [← hcomm] at he
  have hs := Real.sq_sqrt hr0.le
  have hsp : 0 < Real.sqrt (r (u, V)) := Real.sqrt_pos.2 hr0
  field_simp
  rw [hs]
  linarith

/-- Graph node B0-REG41#R0-order01, R0.4:
the scalar u derivative extends continuously to the cone. -/
theorem b0Reg41R0_scalarU {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) {uIn : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    Reg41Ext (toUV n '' regionII n Λ uIn) (coneC0minus uIn)
      (partialU (toUV n '' regionII n Λ uIn) φ) := by
  let R := toUV n '' regionII n Λ uIn
  let C := coneC0minus uIn
  obtain ⟨_, hU, _, hr, hφ, _, _⟩ := h.smoothSolution 3 (by norm_num)
  obtain ⟨r', _, hrc, hre, _, _⟩ := b0Reg41R0_radius hn hΛ h
  obtain ⟨ru, hruc, hrue⟩ := b0Reg41R0_radiusU hn hΛ h
  obtain ⟨φv, hφvc, hφve⟩ := (h.pureVExtensions 1 le_rfl (by norm_num)).1
  have hφve' : EqOn φv (partialV R φ) R := hφve
  have hsub : reg41Strip n Λ uIn ⊆ R ∪ C := by
    intro p hp
    rcases lt_or_eq_of_le hp.2.2.2 with hp0 | hp0
    · exact Or.inl ((reg41_region_iff (by omega) hΛ).2 ⟨hp.1, hp.2.1, hp.2.2.1.le, hp0⟩)
    · exact Or.inr ⟨hp.1, hp.2.1, hp0⟩
  have hrpos := reg41_radiusExtension_pos_strip (by omega) hΛ h hrc hre
  let H := fun p => -(ru p * φv p) / (2 * Real.sqrt (r' p))
  have hHc : ContinuousOn H (reg41Strip n Λ uIn) :=
    ((hruc.mono hsub).mul (hφvc.mono hsub)).neg.div
      (continuousOn_const.mul (hrc.mono hsub).sqrt)
      (fun p hp => mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hrpos p hp)).ne')
  have hder : ∀ u, uIn ≤ u → u < 0 → ∀ V, b0VC n Λ u < V → V < 0 →
      HasDerivAt (fun t => Real.sqrt (r (u, t)) * partialU R φ (u, t)) (H (u, V)) V := by
    intro u hu hu0 V hV hV0
    have hp := reg41_mem_R_of (by omega) hΛ hu hu0 hV hV0
    convert reg41_scalarU_slice (by omega) hΛ h hu hu0 hV hV0 using 1
    dsimp [H]
    rw [hrue hp, hφve' hp, hre hp]
  obtain ⟨Z, hZc, hZe⟩ := reg41_extend_of_slice (by omega) hΛ
    (hr.continuousOn.sqrt.mul (Calc.contDiffOn_partialU hU hφ).continuousOn) hder hHc
  apply reg41_extend_of_strip (by omega) hΛ (Calc.contDiffOn_partialU hU hφ).continuousOn
    ((hZc.mono hsub).div (hrc.mono hsub).sqrt
      (fun p hp => (Real.sqrt_pos.2 (hrpos p hp)).ne'))
  intro p hp hpVC
  change Z p / Real.sqrt (r' p) = _
  rw [hZe hp, hre hp]
  simp only [Pi.mul_apply]
  have hr0 : 0 < r p := reg41_radius_pos_strict h (reg41_R_props hp).1
    (reg41_R_props hp).2.1 hpVC (reg41_R_props hp).2.2
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hr0).ne'

end CriticalCollapse.B0
