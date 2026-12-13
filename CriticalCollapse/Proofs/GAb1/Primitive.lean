module

public import CriticalCollapse.Proofs.Ab3Full.Main

@[expose] public section

namespace CriticalCollapse.GAb1

open Real Set MeasureTheory intervalIntegral Filter Topology YClass
  Abel Abel2 Centre Flat Ab3H Ab3Full

/-- Graph node CTX-AB1: a Y¹ datum has a
C² primitive in Y, with exactly the same weighted seminorm and second
within derivative f′. This transfers the landed Y-class analysis one order down. -/
theorem ctxAb1_primitive {α ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf : MemY1 α ℓ f) :
    ∃ g : ℝ → ℝ, MemY α ℓ g ∧
      EqOn (derivWithin g (Icc 0 ℓ)) f (Icc 0 ℓ) ∧
      EqOn (iteratedDerivWithin 2 g (Icc 0 ℓ)) (derivWithin f (Icc 0 ℓ)) (Icc 0 ℓ) ∧
      ySemi α ℓ g = y1Semi α ℓ f := by
  let fe : ℝ → ℝ := fun x => f (projIcc 0 ℓ hℓ.le x)
  have hfe : Continuous fe := hf.1.continuousOn.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun x => (projIcc 0 ℓ hℓ.le x).2)
  let g : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, fe x
  have hd : ∀ t, HasDerivAt g (fe t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hfe.intervalIntegrable 0 t)
      hfe.stronglyMeasurable.stronglyMeasurableAtFilter hfe.continuousAt
  have heq : EqOn (derivWithin g (Icc 0 ℓ)) f (Icc 0 ℓ) := by
    intro x hx
    rw [(hd x).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hℓ) x hx)]
    simp only [fe, projIcc_of_mem hℓ.le hx]
  have hg : ContDiffOn ℝ 2 g (Icc 0 ℓ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hℓ)]
    exact ⟨fun x _ => (hd x).differentiableAt.differentiableWithinAt, by simp,
      hf.1.congr heq⟩
  have heq2 : EqOn (iteratedDerivWithin 2 g (Icc 0 ℓ))
      (derivWithin f (Icc 0 ℓ)) (Icc 0 ℓ) := by
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact derivWithin_congr heq (heq hx)
  have hw : wSet 2 α ℓ g = wSet 1 α ℓ f := by
    ext z
    simp only [wSet, iteratedDerivWithin_one]
    constructor <;> rintro ⟨x, y, hx, hxl, hy, hyl, hxy, hxy2, rfl⟩
    · refine ⟨x, y, hx, hxl, hy, hyl, hxy, hxy2, ?_⟩
      rw [heq2 ⟨hx.le, hxl⟩, heq2 ⟨hy, hyl⟩]
    · refine ⟨x, y, hx, hxl, hy, hyl, hxy, hxy2, ?_⟩
      rw [heq2 ⟨hx.le, hxl⟩, heq2 ⟨hy, hyl⟩]
  exact ⟨g, ⟨hg, hw.symm ▸ hf.2⟩, heq, heq2, congrArg sSup hw⟩

/-- Graph node CTX-AB1: the first within derivative
has the source vertex estimate c₁[f]Y¹ x^(α−1/2). -/
theorem ctxAb1_q_vertex {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1) (hℓ : 0 < ℓ)
    {f : ℝ → ℝ} (hf : MemY1 α ℓ f) {x : ℝ} (hx : x ∈ Icc 0 ℓ) :
    |derivWithin f (Icc 0 ℓ) x - derivWithin f (Icc 0 ℓ) 0| ≤
      yc1 α * y1Semi α ℓ f * x ^ (α-1/2) := by
  obtain ⟨g, hg, -, he, hs⟩ := ctxAb1_primitive hℓ hf
  simpa only [he hx, he ⟨le_rfl, hℓ.le⟩, hs] using gtCtY1_vertexBound hα hg hx

/-- Graph node CTX-AB1: the first within derivative
is globally (α−1/2)-Hölder, with source constant c₂[f]Y¹. -/
theorem ctxAb1_q_holder {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1) (hℓ : 0 < ℓ)
    {f : ℝ → ℝ} (hf : MemY1 α ℓ f) {x y : ℝ}
    (hx : x ∈ Icc 0 ℓ) (hy : y ∈ Icc 0 ℓ) :
    |derivWithin f (Icc 0 ℓ) x - derivWithin f (Icc 0 ℓ) y| ≤
      yc2 α * y1Semi α ℓ f * |x-y| ^ (α-1/2) := by
  obtain ⟨g, hg, -, he, hs⟩ := ctxAb1_primitive hℓ hf
  simpa only [he hx, he hy, hs] using gtCtY1_holder hα hg hx hy

/-- Graph node CTX-AB1: the Marchaud
expression is Hölder for weighted Y¹ data. This intermediate bound uses the
landed AB2-plus-correction constant; the source's sharper C_M1 remains separate. -/
theorem ctxAb1_M1_holder_intermediate {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemY1 α ℓ f)
    {x y : ℝ} (hx : x ∈ Icc 0 ℓ) (hy : y ∈ Icc 0 ℓ) :
    |abelM1 (derivWithin f (Icc 0 ℓ)) x - abelM1 (derivWithin f (Icc 0 ℓ)) y| ≤
      gtCtAb3CH α * y1Semi α ℓ f * |x-y| ^ (α-1/2) := by
  obtain ⟨g, hg, -, he, hs⟩ := ctxAb1_primitive hℓ hf
  let q := iteratedDerivWithin 2 g (Icc 0 ℓ)
  have hb : 0 < α-1/2 := by linarith [hα.1]
  have hq : ContinuousOn q (Icc 0 ℓ) :=
    hg.1.continuousOn_iteratedDerivWithin (m := 2) le_rfl (uniqueDiffOn_Icc hℓ)
  have hM : |gtCtAb2M q x - gtCtAb2M q y| ≤
      gtCtAb2CM α * ySemi α ℓ g * |x-y| ^ (α-1/2) := by
    rcases lt_trichotomy x y with h | h | h
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_pos (sub_pos.mpr h)]
      exact gtCtAb2_M_holder hα hℓ hℓ1 hg hx.1 h hy.2
    · subst y
      simp only [sub_self, abs_zero, Real.zero_rpow hb.ne', mul_zero, le_refl]
    · rw [abs_of_pos (sub_pos.mpr h)]
      exact gtCtAb2_M_holder hα hℓ hℓ1 hg hy.1 h hx.2
  have hB := correction_holder hb.le hq
    (mul_nonneg (zero_le_one.trans one_le_yc2) ySemi_nonneg)
    (fun a ha b hb => gtCtY1_holder hα hg ha hb) hx hy
  rw [← M1_congr he hx, ← M1_congr he hy]
  rw [M1_eq_M_sub hα hℓ hℓ1 hg hx, M1_eq_M_sub hα hℓ hℓ1 hg hy]
  have htri : |(gtCtAb2M q x - (1/2) * correction q x) -
      (gtCtAb2M q y - (1/2) * correction q y)| ≤
      |gtCtAb2M q x-gtCtAb2M q y| + (1/2) * |correction q x-correction q y| := by
    have heq : (gtCtAb2M q x - (1/2) * correction q x) -
        (gtCtAb2M q y - (1/2) * correction q y) =
        (gtCtAb2M q x-gtCtAb2M q y) - (1/2) * (correction q x-correction q y) := by ring
    rw [heq]
    simpa only [sub_eq_add_neg, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)] using
      abs_add_le (gtCtAb2M q x-gtCtAb2M q y) (-((1/2) * (correction q x-correction q y)))
  rw [← hs]
  dsimp [gtCtAb3CH]
  nlinarith

/-- Graph node CTX-AB1: the candidate derivative
extends continuously to both endpoints, including the value 2f′(0). -/
theorem ctxAb1_M1_continuous {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemY1 α ℓ f) :
    ContinuousOn (abelM1 (derivWithin f (Icc 0 ℓ))) (Icc 0 ℓ) ∧
      abelM1 (derivWithin f (Icc 0 ℓ)) 0 = 2 * derivWithin f (Icc 0 ℓ) 0 :=
  ⟨continuousOn_of_holder (by linarith [hα.1])
    (fun _ hx _ hy => ctxAb1_M1_holder_intermediate hα hℓ hℓ1 hf hx hy),
    gtCtAb3_M1_zero _⟩

end CriticalCollapse.GAb1
