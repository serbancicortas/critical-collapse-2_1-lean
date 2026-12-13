module

public import Mathlib
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section

/-!
# Difference operators in the epsilon-dependent `V` chart

Graph node P:region-ii-epsilon-part-1-proposition#difference-operators, source
`source/amendments/main-2026-12-04.tex` L.2567-L.2572.  The functions are
compared at the same `(u,V)` label; derivatives use the frozen within-domain
partials.  The chart multiplier is written using `v=-|V|^(2n)` and
`c²=1-1/(2n)`.
-/

namespace CriticalCollapse
namespace NCData

/-- Source L.2567-L.2572: `n_ε=1/(2(1-c_ε²))` with `c²=1-1/(2n)` and
`c_ε=(1-ε)c`. -/
noncomputable def nEps (n : ℕ) (eps : ℝ) : ℝ :=
  1 / (2 * (1 - (1 - eps) ^ 2 * (1 - 1 / (2 * (n : ℝ)))))

/-- Source L.2567-L.2572: the `V` derivative conversion factor
`(n_ε/n)|v|^(c² ε(ε-2))`, with `v=-|V|^(2n)`. -/
noncomputable def vEpsFactor (n : ℕ) (eps V : ℝ) : ℝ :=
  (nEps n eps / (n : ℝ)) *
    Real.rpow (|B0.b0vOfV n V|)
      ((1 - 1 / (2 * (n : ℝ))) * eps * (eps - 2))

/-- Graph node P:region-ii-epsilon-part-1-proposition#difference-operators
(`main-2026-12-04.tex` L.2567-L.2572): the chart multiplier exponent obeys
`c_ε²-c²=c² ε(ε-2)` when `c²=1-1/(2n)`. -/
theorem cSquaredEpsDifference (n : ℕ) (eps : ℝ) :
    (1 - eps) ^ 2 * (1 - 1 / (2 * (n : ℝ))) -
      (1 - 1 / (2 * (n : ℝ))) =
        (1 - 1 / (2 * (n : ℝ))) * eps * (eps - 2) := by
  ring

/-- Source L.2567-L.2572: `D_u(ψ_ε,ψ)=∂_u ψ_ε-∂_u ψ` at the same chart label. -/
noncomputable def differenceU (D : Set (ℝ × ℝ)) (psiEps psi : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  partialU D psiEps p - partialU D psi p

/-- Source L.2567-L.2572: `D_V(ψ_ε,ψ)=∂_{V^ε}ψ_ε-∂_Vψ` at the same chart label. -/
noncomputable def differenceV (D : Set (ℝ × ℝ)) (n : ℕ) (eps : ℝ)
    (psiEps psi : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  vEpsFactor n eps p.2 * partialV D psiEps p - partialV D psi p

/-- Graph node P:region-ii-epsilon-part-1-proposition#difference-operators:
the defined operators have the two displayed source forms. -/
theorem differenceOperators_formula (D : Set (ℝ × ℝ)) (n : ℕ) (eps : ℝ)
    (psiEps psi : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    differenceU D psiEps psi p = partialU D psiEps p - partialU D psi p ∧
    differenceV D n eps psiEps psi p =
      vEpsFactor n eps p.2 * partialV D psiEps p - partialV D psi p := by
  exact ⟨rfl, rfl⟩

end NCData
end CriticalCollapse
