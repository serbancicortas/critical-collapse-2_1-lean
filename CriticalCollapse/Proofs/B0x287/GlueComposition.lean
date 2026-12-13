module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.B0x287

open Set

/-- Graph node B0-SOL#glue-across-C,
finite chain-rule bookkeeping: the coefficient of order n in Taylor composition
uses only coefficients through order n of the two series. -/
theorem glue_taylorComp_congr {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p1 p2 : FormalMultilinearSeries ℝ E F}
    {q1 q2 : FormalMultilinearSeries ℝ F G} {n : ℕ}
    (hp : ∀ j ≤ n, p1 j = p2 j) (hq : ∀ j ≤ n, q1 j = q2 j) :
    q1.taylorComp p1 n = q2.taylorComp p2 n := by
  unfold FormalMultilinearSeries.taylorComp
  apply Finset.sum_congr rfl
  intro c _
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  rw [hq c.length c.length_le]
  congr 1
  funext i
  exact hp (c.partSize i) (c.partSize_le i)

/-- Graph node B0-SOL#glue-across-C,
nonlinear-source intermediate: equal finite within-domain jets on two source
sides remain equal after any common smooth local nonlinearity. No smoothness
away from the common value is required. This is the chain-rule step used for the
rational and exponential wave sources in the jet induction. -/
theorem glue_compositionJets {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D1 D2 : Set E} {x : E} {f1 f2 : E → F} {g : F → G} {m : ℕ}
    (hD1 : UniqueDiffOn ℝ D1) (hD2 : UniqueDiffOn ℝ D2)
    (hx1 : x ∈ D1) (hx2 : x ∈ D2)
    (hf1 : ContDiffWithinAt ℝ m f1 D1 x)
    (hf2 : ContDiffWithinAt ℝ m f2 D2 x)
    (hg : ContDiffAt ℝ m g (f1 x))
    (hval : f1 x = f2 x)
    (hjets : ∀ j ≤ m, iteratedFDerivWithin ℝ j f1 D1 x =
      iteratedFDerivWithin ℝ j f2 D2 x) :
    ∀ j ≤ m, iteratedFDerivWithin ℝ j (g ∘ f1) D1 x =
      iteratedFDerivWithin ℝ j (g ∘ f2) D2 x := by
  intro j hj
  have hg2 : ContDiffAt ℝ m g (f2 x) := hval ▸ hg
  rw [iteratedFDerivWithin_comp hg.contDiffWithinAt hf1 uniqueDiffOn_univ hD1 hx1
      (mapsTo_univ _ _) (by exact_mod_cast hj),
    iteratedFDerivWithin_comp hg2.contDiffWithinAt hf2 uniqueDiffOn_univ hD2 hx2
      (mapsTo_univ _ _) (by exact_mod_cast hj)]
  apply glue_taylorComp_congr
  · intro k hk
    exact hjets k (hk.trans hj)
  · intro k _
    rw [hval]

end CriticalCollapse.B0x287
