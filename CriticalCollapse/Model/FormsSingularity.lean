module

public import CriticalCollapse.Model.DomainOfDependence

@[expose] public section

namespace CriticalCollapse

/-- A development `D` of finite-cone data forms a singularity: it is not the whole domain of
dependence of the initial cone. (Its negation, `D = domainOfDependence r_in`, is "regular in the
domain of dependence" / "does not form singularities".) -/
def FormsSingularity (rIn : ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  D ≠ domainOfDependence rIn

end CriticalCollapse
