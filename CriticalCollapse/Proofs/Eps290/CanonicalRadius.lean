module

public import CriticalCollapse.Proofs.Eps290.InteriorRadiusSource

@[expose] public section
namespace CriticalCollapse.Eps290
open Set MeasureTheory

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-interior
(source L2333, L2351–2352): the threshold and quadratic-error constant
depend only on n and |Lambda|. They precede even the positive choice of c
satisfying the canonical relation, as well as the cone and epsilon. -/
theorem futureNonCollapsingProposition_duREpsilonInterior_canonical
    (n : ℕ) (hn : 4 ≤ n) (Lambda : ℝ) (hLambda : Lambda < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, 0 < c →
      c^2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ OmegaSq r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Lambda (regionI c Lambda uIn) OmegaSq r phi →
      HasCenterData (regionI c Lambda uIn) (phiCenterLog c) OmegaSq r phi →
      ∀ eps ∈ Icc (0 : ℝ) 1, ∀ a v : ℝ,
      (a, v) ∈ regionI c Lambda uIn →
      let D := regionI c Lambda uIn
      let gamma := fun t => OmegaSq (a, t) / partialV D r (a, t)
      let radius := fun t => r (a, t)
      let rv := fun t => partialV D r (a, t)
      incomingRadiusTrace a Lambda eps gamma radius rv v =
        -1 / 2 + ∫ t in a..v,
          Lambda / 2 * (2 : ℝ) ^ (eps * (2 - eps)) *
            (gamma t) ^ ((1 - eps)^2) * radius t * rv t ∧
      |incomingRadiusTrace a Lambda eps gamma radius rv v + 1 / 2| ≤ C * |a|^2 := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 3 / 4 ≤ q := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2 * n)).2
    linarith
  have hq1 : q < 1 := by
    apply (div_lt_one (by positivity : (0:ℝ) < 2 * n)).2
    linarith
  let c0 := Real.sqrt q
  have hc0sq : c0^2 = q := Real.sq_sqrt (by linarith)
  have hc0 : 0 ≤ c0 := Real.sqrt_nonneg q
  obtain ⟨U, hU, C, hC, H⟩ := futureNonCollapsingProposition_duREpsilonInterior_dataFunctional
    Lambda hLambda c0 (by rw [hc0sq]; exact hq0) (by rw [hc0sq]; exact hq1)
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hc hcn
  have heq : c = c0 := by change c^2 = q at hcn; nlinarith
  subst c
  exact H

end CriticalCollapse.Eps290
