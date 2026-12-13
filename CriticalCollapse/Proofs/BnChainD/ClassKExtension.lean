module

public import CriticalCollapse.Proofs.BnChainD.ModelExtension
public import CriticalCollapse.Proofs.BnChainD.CentreExtension
public import CriticalCollapse.Proofs.BnChainD.SolutionCongruence

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181

/-- Graph node BNC-05#extension:
extend the SAME compactness-limit triple (Omega2,r,phi) to the closed
polygon. Every extended jet is its actual one-sided derivative; all
five equations, the centre conditions at the vertex, both lower bounds
and the original second-jet Lipschitz constant hold for these same
witnesses. Uniform continuity is precisely the source input for this
step. No equation, centre condition or bound on the extension is assumed. -/
theorem bnc05_classK_extension {a u X Λ m c : ℝ} (hu : a < u) (hX : u < X)
    (hm : 0 < m) (hc : 0 < c) {L : NNReal}
    {f : Fin 3 → ℝ × ℝ → ℝ} {datum : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (bnc05OpenPolygon a u X) (f 0) (f 1) (f 2))
    (huc : ∀ j, UniformContinuousOn (f j) (bnc05OpenPolygon a u X) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        UniformContinuousOn (iteratedFDerivWithin ℝ k (f j) (bnc05OpenPolygon a u X))
          (bnc05OpenPolygon a u X))
    (hlip : ∀ j, LipschitzOnWith L
      (iteratedFDerivWithin ℝ 2 (f j) (bnc05OpenPolygon a u X)) (bnc05OpenPolygon a u X))
    (hlowΩ : ∀ p ∈ bnc05OpenPolygon a u X, m ≤ f 0 p)
    (hlowr : ∀ p ∈ bnc05OpenPolygon a u X, c ≤ partialV (bnc05OpenPolygon a u X) (f 1) p)
    (hdatum : ContinuousOn datum (Icc a u))
    (hcentre : ∀ t ∈ Ico a u,
      f 1 (t,t) = 0 ∧ partialV (bnc05OpenPolygon a u X) (f 1) (t,t) = 1/2 ∧
      f 0 (t,t) = 1 ∧ f 2 (t,t) = datum t) :
    ∃ g : Fin 3 → ℝ × ℝ → ℝ,
      (∀ j, EqOn (g j) (f j) (bnc05OpenPolygon a u X)) ∧
      (∀ j, ContDiffOn ℝ 2 (g j) (bnc04Domain a u X)) ∧
      (∀ j, ∀ k ≤ 2, EqOn
        (iteratedFDerivWithin ℝ k (g j) (bnc04Domain a u X))
        (iteratedFDerivWithin ℝ k (f j) (bnc05OpenPolygon a u X)) (bnc05OpenPolygon a u X)) ∧
      IsDoubleNullSolution 2 Λ (bnc04Domain a u X) (g 0) (g 1) (g 2) ∧
      (∀ p ∈ bnc04Domain a u X ∩ centerLine,
        g 1 p = 0 ∧ partialV (bnc04Domain a u X) (g 1) p = 1/2 ∧
          g 0 p = 1 ∧ g 2 p = datum p.1) ∧
      (∀ p ∈ bnc04Domain a u X, m ≤ g 0 p) ∧
      (∀ p ∈ bnc04Domain a u X, c ≤ partialV (bnc04Domain a u X) (g 1) p) ∧
      ∀ j, LipschitzOnWith L (iteratedFDerivWithin ℝ 2 (g j) (bnc04Domain a u X))
        (bnc04Domain a u X) := by
  classical
  let s := bnc05OpenPolygon a u X
  let T := bnc04Domain a u X
  have hreg (j : Fin 3) : ContDiffOn ℝ 2 (f j) s := by
    fin_cases j
    · exact hsol.2.2.1
    · exact hsol.2.2.2.1.of_le (by norm_num)
    · exact hsol.2.2.2.2.1
  have hext (j : Fin 3) := bnc05_polygon_classical_extension hu hX (hreg j) (huc j).1 (huc j).2
  choose g he hg using hext
  have hsT : s ⊆ T := fun p hp => ⟨hp.1,hp.2.1.le,hp.2.2.1,hp.2.2.2.le⟩
  have hUs := (bnc05_open_polygon_uniqueDiff hu hX).2
  have hUT := Cext206.bn17_uniqueDiff hu hX
  have hTs : T ⊆ closure s := by rw [(bnc05_polygon_dense hu hX).2]
  have hjet (j : Fin 3) (k : ℕ) (hk : k ≤ 2) (p : ℝ × ℝ) (hp : p ∈ s) :
      iteratedFDerivWithin ℝ k (g j) T p = iteratedFDerivWithin ℝ k (f j) s p := by
    rw [← iteratedFDerivWithin_subset hsT hUs hUT ((hg j).of_le (by exact_mod_cast hk)) hp]
    exact iteratedFDerivWithin_congr (𝕜 := ℝ) (he j) hp k
  have hsolg : IsDoubleNullSolution 2 Λ s (g 0) (g 1) (g 2) :=
    bnc05_solution_congr hsol (he 0) (he 1) (he 2)
  have hlowΩg (p : ℝ × ℝ) (hp : p ∈ s) : m ≤ g 0 p := by
    rw [he 0 hp]
    exact hlowΩ p hp
  have hlowrg (p : ℝ × ℝ) (hp : p ∈ s) : c ≤ partialV s (g 1) p := by
    rw [Calc.partialV_congr (he 1) hp]
    exact hlowr p hp
  obtain ⟨hmodel,hlΩ,hlr,_⟩ := bnc05_solution_on_closure hm hc hUs hUT
    (Cext206.bn17_mem_closure_interior hu hX) hsT hTs hsolg (hg 0) (hg 1) (hg 2) hlowΩg hlowrg
  have hcentreg (t : ℝ) (ht : t ∈ Ico a u) :
      g 1 (t,t) = 0 ∧ partialV s (g 1) (t,t) = 1/2 ∧
      g 0 (t,t) = 1 ∧ g 2 (t,t) = datum t := by
    have hp : (t,t) ∈ s := ⟨ht.1,ht.2,le_rfl,ht.2.trans hX⟩
    rw [he 1 hp,Calc.partialV_congr (he 1) hp,he 0 hp,he 2 hp]
    exact hcentre t ht
  refine ⟨g,he,hg,hjet,hmodel,
    bnc05_centre_on_closed_polygon hu hX (hg 0) (hg 1) (hg 2) hdatum hcentreg,hlΩ,hlr,?_⟩
  intro j
  apply bnc05_second_jet_on_closed_polygon hu hX (hg j)
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  rw [iteratedFDerivWithin_congr (he j) hp,iteratedFDerivWithin_congr (he j) hq]
  exact (hlip j).dist_le_mul p hp q hq

end CriticalCollapse.BnChainD
