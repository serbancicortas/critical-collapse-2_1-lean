module

public import Mathlib

@[expose] public section

/-!
# Centre datum for the epsilon perturbation

Graph node P:non-collapsing-data-definition#centre-datum, source
`source/amendments/main-2026-12-04.tex` L.2372-L.2376.  The datum is carried
as a scalar function on the centre parameter interval.
-/

namespace CriticalCollapse
namespace NCData

/-- Source L.2372-L.2376: the centre segment `Γ_ε={(u,u):u_in≤u≤u_ε}`. -/
def gammaEps (uIn uEps : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ p.2 = p.1}

/-- Source L.2372-L.2376: `φ_ε(u,u)=-c_ε log(-u)`, with `c_ε=(1-ε)c`. -/
noncomputable def centreDatum (c eps u : ℝ) : ℝ := -((1 - eps) * c) * Real.log (-u)

/-- Graph node P:non-collapsing-data-definition#centre-datum: the prescribed value
on the centre is the source formula. -/
theorem centreDatum_formula (c eps u : ℝ) :
    centreDatum c eps u = -((1 - eps) * c) * Real.log (-u) := rfl

/-- Graph node P:non-collapsing-data-definition#centre-datum
(`main-2026-12-04.tex` L.2372-L.2376): the scalar datum has the prescribed
value at every point of the centre segment. -/
theorem centreDatum_onGamma {c eps uIn uEps : ℝ} (p : ℝ × ℝ)
    (hp : p ∈ gammaEps uIn uEps) :
    centreDatum c eps p.2 = -((1 - eps) * c) * Real.log (-p.1) := by
  rcases hp with ⟨_, _, hdiag⟩
  rw [hdiag]
  exact centreDatum_formula c eps p.1

/-- Graph node P:non-collapsing-data-definition#centre-datum
(`main-2026-12-04.tex` L.2372-L.2376): the centre datum is smooth on a closed
negative-u segment. -/
theorem centreDatum_smoothOn {c eps uIn uEps : ℝ}
    (hEps : uEps < 0) :
    ContDiffOn ℝ ⊤ (fun u : ℝ => centreDatum c eps u) (Set.Icc uIn uEps) := by
  have hmap : Set.MapsTo (fun u : ℝ => -u) (Set.Icc uIn uEps) ({0}ᶜ) := by
    intro u hu
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    have hu0 : u < 0 := lt_of_le_of_lt hu.2 hEps
    exact (neg_ne_zero.mpr hu0.ne)
  have hlog : ContDiffOn ℝ ⊤ Real.log ({0}ᶜ) := Real.contDiffOn_log
  have hneg : ContDiffOn ℝ ⊤ (fun u : ℝ => -u) (Set.Icc uIn uEps) :=
    contDiffOn_id.neg
  have hcomp : ContDiffOn ℝ ⊤ (fun u : ℝ => Real.log (-u)) (Set.Icc uIn uEps) := by
    simpa only [Function.comp_def] using hlog.comp hneg hmap
  unfold centreDatum
  apply ContDiffOn.mul
  · exact contDiffOn_const
  · exact hcomp

end NCData
end CriticalCollapse
