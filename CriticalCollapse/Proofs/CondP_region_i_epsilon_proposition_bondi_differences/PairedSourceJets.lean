module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.RadialConversion
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull

/-- Differentiate a scaled difference on the common source domain and
identify each background derivative with the one on the full strip. -/
theorem paired_source_jets {D E : Set (ℝ × ℝ)} {f F : ℝ × ℝ → ℝ}
    (hDE : D ⊆ E) (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E)
    (hf : ContDiffOn ℝ 2 f E) (hF : ContDiffOn ℝ 2 F D) (c : ℝ) :
    let δ := fun q => F q-c*f q
    ∀ p ∈ D,
        partialV D δ p = partialV D F p-c*partialV E f p ∧
        partialV D (partialV D δ) p = partialV D (partialV D F) p-c*partialV E (partialV E f) p ∧
        partialU D (partialV D δ) p = partialU D (partialV D F) p-c*partialU E (partialV E f) p := by
  intro δ
  have hfD := hf.mono hDE
  have eV : EqOn (partialV D δ) (fun q => partialV D F q-c*partialV E f q) D := by
    intro q hq
    have df := hfD.differentiableOn (by norm_num) q hq
    dsimp only [δ]
    rw [partialV_sub (hD q hq) (hF.differentiableOn (by norm_num) q hq) (df.const_mul c),
      GT03.partialV_const_mul c (hD q hq) df,
      Model2.partialV_subset hDE hD hq (hf.differentiableOn (by norm_num) q (hDE hq))]
  intro p hp
  have d := differentiableWithinAt_partialV hf hE (hDE hp)
  have dF := differentiableWithinAt_partialV hF hD hp
  have df := d.mono hDE
  refine ⟨eV hp, ?_, ?_⟩
  · rw [partialV_congr eV hp, partialV_sub (hD p hp) dF (df.const_mul c),
      GT03.partialV_const_mul c (hD p hp) df, Model2.partialV_subset hDE hD hp d]
  · rw [partialU_congr eV hp, partialU_sub (hD p hp) dF (df.const_mul c),
      GT03.partialU_const_mul c (hD p hp) df, Model2.partialU_subset hDE hD hp d]

/-- Multiply out the first two radial conversions for use in a paired
difference at fixed double-null coordinates. -/
theorem bondi_radial_inverse_jets {D : Set (ℝ × ℝ)} {r a : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hi : InjOn (Gt36.bondiMap r) D)
    (hinv : ContDiffOn ℝ 3 (Function.invFunOn (Gt36.bondiMap r) D) (Gt36.bondiMap r '' D))
    (hr : ContDiffOn ℝ 3 r D) (ha : ContDiffOn ℝ 3 a D)
    (hP : ∀ p ∈ D, 1/4 ≤ partialV D r p) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let F := a ∘ Function.invFunOn chart D
    ∀ p ∈ D,
      partialV D a p = partialV D r p * partialV B F (chart p) ∧
      partialV D (partialV D a) p =
        (partialV D r p)^2 * partialV B (partialV B F) (chart p) +
          partialV D (partialV D r) p * partialV B F (chart p) := by
  intro chart B F p hp
  obtain ⟨_,e₁,e₂,_⟩ := (bcl_on_bondiImage hD hi hinv hr ha hP).2 p hp
  have hne : partialV D r p ≠ 0 := by linarith only [hP p hp]
  have eq₁ : partialV B F (chart p) = partialV D a p/partialV D r p := e₁
  have eq₂ : partialV B (partialV B F) (chart p) =
      partialV D (partialV D a) p/(partialV D r p)^2 -
        partialV D (partialV D r) p*partialV D a p/(partialV D r p)^3 := e₂
  constructor
  · rw [eq₁]
    field_simp
  · rw [eq₂,eq₁]
    field_simp
    <;> ring

end CriticalCollapse.Cond
