module

public import CriticalCollapse.Proofs.CtxSmall2.GaugeScalar
public import CriticalCollapse.Proofs.GC3.Cls

@[expose] public section

namespace CriticalCollapse.CtxSmall2

open Set DoubleNull Loc4b

/-- The coordinate selected by a null derivative:.
True selects u and false selects v, consistently with the landed pd. -/
def nullCoord (b : Bool) (p : ℝ × ℝ) : ℝ := if b then p.1 else p.2

/-- Graph node CTX-PERS#step0, chain-rule
ingredient: first within-domain null partials under a diagonal interval map. -/
theorem ctxPersStep0_local_pd_pullback {D E : Set (ℝ × ℝ)} {I : Set ℝ}
    (hE : UniqueDiffOn ℝ E) {g : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hcoord : ∀ p ∈ E, p.1 ∈ I ∧ p.2 ∈ I)
    (hmap : MapsTo (fun p : ℝ × ℝ => (g p.1,g p.2)) E D)
    (hg : DifferentiableOn ℝ g I) (hf : DifferentiableOn ℝ f D)
    (b : Bool) {p : ℝ × ℝ} (hp : p ∈ E) :
    pd E b (fun q => f (g q.1,g q.2)) p =
      derivWithin g I (nullCoord b p) * pd D b f (g p.1,g p.2) := by
  have hh := partial_comp_reparam (hE p hp) (fun p hp => (hcoord p hp).1)
    (fun p hp => (hcoord p hp).2) hmap
    (hg p.1 (hcoord p hp).1).hasDerivWithinAt
    (hg p.2 (hcoord p hp).2).hasDerivWithinAt (hf _ (hmap hp))
  cases b
  · exact hh.2
  · exact hh.1

/-- Graph node CTX-PERS#step0, chain-rule
ingredient: a one-coordinate lift has zero derivative in the other direction. -/
theorem ctxPersStep0_local_pd_lift {E : Set (ℝ × ℝ)} {I : Set ℝ}
    (hE : UniqueDiffOn ℝ E) (hcoord : ∀ p ∈ E, p.1 ∈ I ∧ p.2 ∈ I)
    {g : ℝ → ℝ} (hg : DifferentiableOn ℝ g I) (b c : Bool)
    {p : ℝ × ℝ} (hp : p ∈ E) :
    pd E b (fun q => g (nullCoord c q)) p =
      if b = c then derivWithin g I (nullCoord c p) else 0 := by
  have hU := partialU_comp_fst (hE p hp) (fun p hp => (hcoord p hp).1)
    (hg p.1 (hcoord p hp).1).hasDerivWithinAt
  have hV := partialV_comp_snd (hE p hp) (fun p hp => (hcoord p hp).2)
    (hg p.2 (hcoord p hp).2).hasDerivWithinAt
  cases b <;> cases c <;> simpa [pd,nullCoord] using (by first | exact hU.1 | exact hU.2 | exact hV.1 | exact hV.2)

/-- Graph node CTX-PERS#step0: the exact
second-null-partial chain rule. It uses C2 only on the specified domains,
including their boundaries. -/
theorem ctxPersStep0_local_pd_pullback_two {D E : Set (ℝ × ℝ)} {I : Set ℝ}
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E) (hI : UniqueDiffOn ℝ I)
    {g : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hcoord : ∀ p ∈ E, p.1 ∈ I ∧ p.2 ∈ I)
    (hmap : MapsTo (fun p : ℝ × ℝ => (g p.1,g p.2)) E D)
    (hg : ContDiffOn ℝ 2 g I) (hf : ContDiffOn ℝ 2 f D)
    (b c : Bool) {p : ℝ × ℝ} (hp : p ∈ E) :
    pd E b (pd E c (fun q => f (g q.1,g q.2))) p =
      (if b = c then iteratedDerivWithin 2 g I (nullCoord c p) else 0) *
        pd D c f (g p.1,g p.2) +
      derivWithin g I (nullCoord c p) * derivWithin g I (nullCoord b p) *
        pd D b (pd D c f) (g p.1,g p.2) := by
  have hg1 := hg.differentiableOn (by norm_num)
  have hf1 := hf.differentiableOn (by norm_num)
  have he : EqOn (pd E c (fun q => f (g q.1,g q.2)))
      (fun q => derivWithin g I (nullCoord c q) * pd D c f (g q.1,g q.2)) E :=
    fun q hq => ctxPersStep0_local_pd_pullback hE hcoord hmap hg1 hf1 c hq
  have hgc : ContDiffOn ℝ 1 (derivWithin g I) I := hg.derivWithin hI (by norm_num)
  have hclift : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => derivWithin g I (nullCoord c q)) E := by
    cases c
    · exact hgc.comp contDiffOn_snd (fun q hq => (hcoord q hq).2)
    · exact hgc.comp contDiffOn_fst (fun q hq => (hcoord q hq).1)
  have hfc : ContDiffOn ℝ 1 (pd D c f) D := GC3.pd_contDiffOn hD hf c
  have hdiag : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => (g q.1,g q.2)) E :=
    ((hg.of_le (by norm_num)).comp contDiffOn_fst (fun q hq => (hcoord q hq).1)).prodMk
      ((hg.of_le (by norm_num)).comp contDiffOn_snd (fun q hq => (hcoord q hq).2))
  have hcomp := hfc.comp hdiag hmap
  rw [GC3.pd_congr he b hp]
  have hprod := GC3.pd_mul hE (hclift.differentiableOn one_ne_zero)
    (hcomp.differentiableOn one_ne_zero) b hp
  change pd E b (fun q => derivWithin g I (nullCoord c q) * pd D c f (g q.1,g q.2)) p = _ at hprod
  rw [hprod]
  dsimp only [Pi.add_apply,Pi.mul_apply]
  simp only [Function.comp_def]
  rw [ctxPersStep0_local_pd_lift hE hcoord (hgc.differentiableOn one_ne_zero) b c hp,
    ctxPersStep0_local_pd_pullback hE hcoord hmap hg1 (hfc.differentiableOn one_ne_zero) b hp]
  simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero]
  ring

end CriticalCollapse.CtxSmall2
