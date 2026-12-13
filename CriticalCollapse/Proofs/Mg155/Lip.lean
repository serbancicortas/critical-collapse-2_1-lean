module

public import CriticalCollapse.Proofs.Mg155.Reg

@[expose] public section

namespace CriticalCollapse.Mg155

open Set

/-- the compact remainder
`Q_rem := {0 ≤ u ≤ u₀, u ≤ v ≤ u*}`. -/
def remainderRegion (u0 ustar : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ q.1 ≤ u0 ∧ q.1 ≤ q.2 ∧ q.2 ≤ ustar}

/-- The integrand of `K_rem`:
`|∂_uφ| + |∂_vφ| + Ω² + Ω⁻² + ∂_v r + (∂_v r)⁻¹ + |∂_u r| + |∂_u r|⁻¹`. -/
noncomputable def remainderIntegrand (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ :=
  |partialU D φ q| + |partialV D φ q| + Ω2 q + (Ω2 q)⁻¹ + partialV D r q +
    (partialV D r q)⁻¹ + |partialU D r q| + |partialU D r q|⁻¹

lemma remainderRegion_isCompact (u0 ustar : ℝ) : IsCompact (remainderRegion u0 ustar) := by
  have hc : IsClosed (remainderRegion u0 ustar) := by
    unfold remainderRegion
    have h1 : IsClosed {q : ℝ × ℝ | 0 ≤ q.1} := isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {q : ℝ × ℝ | q.1 ≤ u0} := isClosed_le continuous_fst continuous_const
    have h3 : IsClosed {q : ℝ × ℝ | q.1 ≤ q.2} := isClosed_le continuous_fst continuous_snd
    have h4 : IsClosed {q : ℝ × ℝ | q.2 ≤ ustar} := isClosed_le continuous_snd continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hb : Bornology.IsBounded (remainderRegion u0 ustar) := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := max |u0| |ustar|)).subset ?_
    intro q hq
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [hq.1, le_max_left |u0| |ustar|, abs_nonneg u0]
      · linarith [hq.2.1, le_abs_self u0, le_max_left |u0| |ustar|]
    · rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [hq.1, hq.2.2.1, le_max_left |u0| |ustar|, abs_nonneg u0, abs_nonneg ustar,
          le_max_right |u0| |ustar|]
      · linarith [hq.2.2.2, le_abs_self ustar, le_max_right |u0| |ustar|]
  exact Metric.isCompact_of_isClosed_isBounded hc hb

/-- Graph node MG-LIP#remainder (part (b)): for a `C^k`
development (`k ≥ 2`, hence `C^1` fields), if the closure of
`Q_rem = {0 ≤ u ≤ u₀, u ≤ v ≤ u*}` lies in `D`, and `Ω² > 0`, `∂_v r > 0`, `∂_u r < 0` on
`D ∩ {v ≤ 2ρ₀}` with `u* ≤ 2ρ₀` (so `Q_rem ⊆ D_{ρ₀}`), then `K_rem := sup_{Q_rem}(…)` is
finite. Here `Ω² > 0` is part of `IsDevelopment`. -/
theorem mgLip_remainder_finite {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ)
    {ρ₀ u0 ustar : ℝ} (hustar : ustar ≤ 2 * ρ₀)
    (hcl : closure (remainderRegion u0 ustar) ⊆ D)
    (hpos : ∀ p ∈ D, p.2 ≤ 2 * ρ₀ → 0 < partialV D r p ∧ partialU D r p < 0) :
    BddAbove ((remainderIntegrand D Ω2 r φ) '' remainderRegion u0 ustar) := by
  have hsol := h.2.2.2.2.2.1
  have huni := hsol.2.1
  have hk := hsol.1
  have hQD : remainderRegion u0 ustar ⊆ D := subset_closure.trans hcl
  have hQc := remainderRegion_isCompact u0 ustar
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_cast; omega)
  have hφ1 : ContDiffOn ℝ 1 φ D := hsol.2.2.2.2.1.of_le (by norm_cast; omega)
  have hΩc : ContinuousOn Ω2 D := hsol.2.2.1.continuousOn
  have hdu : ContinuousOn (partialU D r) D :=
    (DoubleNull.contDiffOn_partialU (n := 1) hr2 huni).continuousOn
  have hdv : ContinuousOn (partialV D r) D :=
    (DoubleNull.contDiffOn_partialV (n := 1) hr2 huni).continuousOn
  have hpu : ContinuousOn (partialU D φ) D :=
    (DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hφ1) huni).continuousOn
  have hpv : ContinuousOn (partialV D φ) D :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hφ1) huni).continuousOn
  have hQpos : ∀ q ∈ remainderRegion u0 ustar, 0 < partialV D r q ∧ partialU D r q < 0 :=
    fun q hq => hpos q (hQD hq) (by linarith [hq.2.2.2])
  have hcont : ContinuousOn (remainderIntegrand D Ω2 r φ) (remainderRegion u0 ustar) := by
    unfold remainderIntegrand
    have a1 := hpu.mono hQD
    have a2 := hpv.mono hQD
    have a3 := hΩc.mono hQD
    have a4 := hdv.mono hQD
    have a5 := hdu.mono hQD
    have b1 : ContinuousOn (fun q => (Ω2 q)⁻¹) (remainderRegion u0 ustar) :=
      a3.inv₀ (fun q hq => (hsol.2.2.2.2.2.1 q (hQD hq)).ne')
    have b2 : ContinuousOn (fun q => (partialV D r q)⁻¹) (remainderRegion u0 ustar) :=
      a4.inv₀ (fun q hq => (hQpos q hq).1.ne')
    have b3 : ContinuousOn (fun q => |partialU D r q|⁻¹) (remainderRegion u0 ustar) :=
      a5.abs.inv₀ (fun q hq => (abs_pos.mpr (hQpos q hq).2.ne).ne')
    exact ((((((a1.abs.add a2.abs).add a3).add b1).add a4).add b2).add a5.abs).add b3
  exact (hQc.image_of_continuousOn hcont).bddAbove

/-- Graph node MG-LIP#remainder with the positivity hypotheses discharged by node MG-REG
(`mgReg_regularRegion`): only `Λ < 0`, `ρ₀ ∈ (0,R]`, `𝔪(φ_d,ρ₀) < 1`, `u* ≤ 2ρ₀` and
`closure Q_rem ⊆ D` are assumed. -/
theorem mgLip_remainder_finite_of_massGap {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0)
    (h : IsDevelopment k Λ R φd D Ω2 r φ) {ρ₀ u0 ustar : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R)
    (hm : Elem.dataMass Λ R φd ρ₀ < 1) (hustar : ustar ≤ 2 * ρ₀)
    (hcl : closure (remainderRegion u0 ustar) ⊆ D) :
    BddAbove ((remainderIntegrand D Ω2 r φ) '' remainderRegion u0 ustar) :=
  mgLip_remainder_finite h hustar hcl fun p hp hpv =>
    ⟨((mgReg_regularRegion hΛ h hρ₀ hm).2.2 p hp hpv).1,
      ((mgReg_regularRegion hΛ h hρ₀ hm).2.2 p hp hpv).2.1⟩

end CriticalCollapse.Mg155
