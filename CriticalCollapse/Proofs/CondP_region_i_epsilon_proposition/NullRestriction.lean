module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.BackgroundBondi

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull

/-- Restricted representatives preserve each first derivative and all displayed second derivatives. -/
theorem frozenNull_derivatives {D E : Set (ℝ × ℝ)} (hDE : D ⊆ E)
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f E) (he : EqOn g f D) :
    EqOn (partialU D g) (partialU E f) D ∧
    EqOn (partialV D g) (partialV E f) D ∧
    EqOn (partialU D (partialU D g)) (partialU E (partialU E f)) D ∧
    EqOn (partialU D (partialV D g)) (partialU E (partialV E f)) D ∧
    EqOn (partialV D (partialV D g)) (partialV E (partialV E f)) D := by
  have eqU {F G : ℝ × ℝ → ℝ} (hF : DifferentiableOn ℝ F E) (h : EqOn G F D) :
      EqOn (partialU D G) (partialU E F) D :=
    fun p hp => (partialU_congr h hp).trans (Model2.partialU_subset hDE hD hp (hF _ (hDE hp)))
  have eqV {F G : ℝ × ℝ → ℝ} (hF : DifferentiableOn ℝ F E) (h : EqOn G F D) :
      EqOn (partialV D G) (partialV E F) D :=
    fun p hp => (partialV_congr h hp).trans (Model2.partialV_subset hDE hD hp (hF _ (hDE hp)))
  have hU := eqU (hf.differentiableOn (by norm_num)) he
  have hV := eqV (hf.differentiableOn (by norm_num)) he
  have du := (contDiffOn_partialU (n := 1) hf hE).differentiableOn (by norm_num)
  have dv := (contDiffOn_partialV (n := 1) hf hE).differentiableOn (by norm_num)
  exact ⟨hU, hV, eqU du hU, eqU dv hV, eqV dv hV⟩

/-- First and second derivatives of a difference on the same double-null domain. -/
theorem frozenNull_sub {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D) :
    let h := fun p => f p - g p
    EqOn (partialU D h) (fun p => partialU D f p - partialU D g p) D ∧
    EqOn (partialV D h) (fun p => partialV D f p - partialV D g p) D ∧
    EqOn (partialU D (partialU D h))
      (fun p => partialU D (partialU D f) p - partialU D (partialU D g) p) D ∧
    EqOn (partialU D (partialV D h))
      (fun p => partialU D (partialV D f) p - partialU D (partialV D g) p) D ∧
    EqOn (partialV D (partialV D h))
      (fun p => partialV D (partialV D f) p - partialV D (partialV D g) p) D := by
  intro h
  have df := hf.differentiableOn (by norm_num)
  have dg := hg.differentiableOn (by norm_num)
  have hu : EqOn (partialU D h) (fun p => partialU D f p - partialU D g p) D :=
    fun p hp => partialU_sub (hD p hp) (df p hp) (dg p hp)
  have hv : EqOn (partialV D h) (fun p => partialV D f p - partialV D g p) D :=
    fun p hp => partialV_sub (hD p hp) (df p hp) (dg p hp)
  have dfu := (contDiffOn_partialU (n := 1) hf hD).differentiableOn (by norm_num)
  have dgu := (contDiffOn_partialU (n := 1) hg hD).differentiableOn (by norm_num)
  have dfv := (contDiffOn_partialV (n := 1) hf hD).differentiableOn (by norm_num)
  have dgv := (contDiffOn_partialV (n := 1) hg hD).differentiableOn (by norm_num)
  exact ⟨hu, hv,
    fun p hp => (partialU_congr hu hp).trans (partialU_sub (hD p hp) (dfu p hp) (dgu p hp)),
    fun p hp => (partialU_congr hv hp).trans (partialU_sub (hD p hp) (dfv p hp) (dgv p hp)),
    fun p hp => (partialV_congr hv hp).trans (partialV_sub (hD p hp) (dfv p hp) (dgv p hp))⟩

end CriticalCollapse.Cond
