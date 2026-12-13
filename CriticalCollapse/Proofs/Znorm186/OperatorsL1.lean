module

public import CriticalCollapse.Proofs.Znorm186.Algebra

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull DsS3 Abel GtCt14
open scoped ENNReal

/-- Graph node CTX-L1: a bound on both
first partials bounds the source's exact order-one Z size. -/
theorem weighted_one_le {α : ℝ} {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {B : ℝ≥0∞}
    (h : ∀ j : Bool, zSemi α D (pd D j f) ≤ B) :
    c3xWeightedDerivativeSize 1 α D f ≤ B := by
  unfold c3xWeightedDerivativeSize
  refine iSup_le fun w => ?_
  simpa using h (w 0)

/-- Graph node CTX-L1: a bound on all
second partials bounds the source's exact order-two Z size. -/
theorem weighted_two_le {α : ℝ} {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {B : ℝ≥0∞}
    (h : ∀ i j : Bool, zSemi α D (pd D i (pd D j f)) ≤ B) :
    c3xWeightedDerivativeSize 2 α D f ≤ B := by
  unfold c3xWeightedDerivativeSize
  refine iSup_le fun w => ?_
  obtain ⟨i,j,hw⟩ := word_two w
  rw [hw]
  exact h i j

/-- Graph node CTX-L1: adding rho does not
change any second within-triangle partial. -/
theorem shift_two {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (deltaJ t₀ δ)) (i j : Bool) :
    EqOn (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j (fun p => p.1+g p)))
      (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j g)) (deltaJ t₀ δ) := by
  let D := deltaJ t₀ δ
  have hD := uniqueDiffOn_deltaJ t₀ hδ
  have hfst : DifferentiableOn ℝ (fun p : ℝ × ℝ => p.1) D := differentiable_fst.differentiableOn
  have hgd := hg.differentiableOn (by norm_num)
  have hfirst : EqOn (pd D j (fun p => p.1+g p))
      (fun p => (if j then (1:ℝ) else 0) + pd D j g p) D := by
    intro p hp
    cases j
    · show partialV D (fun p => p.1+g p) p = 0+partialV D g p
      rw [DoubleNull.partialV_add (hD p hp) (hfst p hp) (hgd p hp), partialV_fst hD hp]
    · show partialU D (fun p => p.1+g p) p = 1+partialU D g p
      rw [DoubleNull.partialU_add (hD p hp) (hfst p hp) (hgd p hp), partialU_fst hD hp]
  intro p hp
  rw [GC3.pd_congr hfirst i hp]
  cases i
  · exact partialV_const_add _ _ _
  · exact partialU_const_add _ _ _

/-- Graph node CTX-L1: the DS bound controls
the maximum first derivative Z seminorm of either source operator. -/
theorem operator_first_semi {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) (isS : Bool) {G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (deltaJ t₀ δ)) (hfin : zNorm α (deltaJ t₀ δ) G < ⊤) :
    c3xWeightedDerivativeSize 1 α (deltaJ t₀ δ) (sideOperator isS G) ≤
      ENNReal.ofReal (9*δ^(1-(α-1/2))) * zNorm α (deltaJ t₀ δ) G := by
  apply weighted_one_le
  intro j
  have hsemi : zSemi α (deltaJ t₀ δ) G < ⊤ := lt_of_le_of_lt le_add_self hfin
  have h := c3xDS hδ hδ1 hα hα1 isS j hG hsemi
  cases j <;> exact h.2.1.trans h.2.2.1

/-- Graph node CTX-L1: REP and DS give
the second-radius Z bound with a single source seminorm contribution. -/
theorem radius_second_semi {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 H (deltaJ t₀ δ))
    (hfin : zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) H) < ⊤) :
    c3xWeightedDerivativeSize 2 α (deltaJ t₀ δ) (fun p => p.1+sideD H p) ≤
      zSemi α (deltaJ t₀ δ) H + ENNReal.ofReal (9*δ^(1-(α-1/2))) *
        zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) H) := by
  let D := deltaJ t₀ δ
  have hD := uniqueDiffOn_deltaJ t₀ hδ
  have hDc : ContDiffOn ℝ 2 (sideD H) D :=
    (loc4D_regularityAndWave hδ (m := 2) (by norm_num) hH).1
  have hTc : ContinuousOn (partialV D H) D :=
    (contDiffOn_dirD hD hH : ContDiffOn ℝ 0 (partialV D H) D).continuousOn
  have hDS (j : Bool) : zSemi α D (pd D j (sideD (partialV D H))) ≤
      ENNReal.ofReal (9*δ^(1-(α-1/2))) * zNorm α D (partialV D H) := by
    have h := c3xDS hδ hδ1 hα hα1 false j hTc (lt_of_le_of_lt le_add_self hfin)
    cases j <;> exact h.2.1.trans h.2.2.1
  obtain ⟨e1,e2,e3⟩ := C3xK.c3xRep_dTwo hδ hH
  change EqOn (partialV D (partialV D (sideD H)))
    (partialV D (sideD (partialV D H))) D at e1
  change EqOn (partialU D (partialV D (sideD H)))
    (partialU D (sideD (partialV D H))) D at e2
  change EqOn (partialU D (partialU D (sideD H)))
    (fun p => H p + partialV D (sideD (partialV D H)) p) D at e3
  apply weighted_two_le
  intro i j
  rw [C3Ab3Full.zSemi_congr (shift_two hδ (hDc.of_le (by norm_num)) i j)]
  cases i <;> cases j
  · show zSemi α D (partialV D (partialV D (sideD H))) ≤ _
    rw [C3Ab3Full.zSemi_congr e1]
    exact (hDS false).trans le_add_self
  · show zSemi α D (partialV D (partialU D (sideD H))) ≤ _
    have he : EqOn (partialV D (partialU D (sideD H)))
        (partialU D (partialV D (sideD H))) D := fun p hp =>
      (DoubleNull.partialU_partialV_comm hDc hD hp (subset_closure_interior_deltaJ t₀ hδ hp)).symm
    rw [C3Ab3Full.zSemi_congr he, C3Ab3Full.zSemi_congr e2]
    exact (hDS true).trans le_add_self
  · show zSemi α D (partialU D (partialV D (sideD H))) ≤ _
    rw [C3Ab3Full.zSemi_congr e2]
    exact (hDS true).trans le_add_self
  · show zSemi α D (partialU D (partialU D (sideD H))) ≤ _
    rw [C3Ab3Full.zSemi_congr e3]
    exact (zSemi_add_le α D _ _).trans (add_le_add le_rfl (hDS false))

end CriticalCollapse.Znorm186
