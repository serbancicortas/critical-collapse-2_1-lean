module

public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace CriticalCollapse.RiEps
open Set

/-- P63-65-RERUNS §3.3, Unknowns: delta phi=phi_epsilon-(1-epsilon)phi. -/
def scalarDifference (phi phiE : ℝ × ℝ → ℝ) (eps : ℝ) (p : ℝ × ℝ) : ℝ :=
  phiE p-(1-eps)*phi p

/-- P63-65-RERUNS §3.3, Unknowns: delta r=r_epsilon-r. -/
def radiusDifference (r rE : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := rE p-r p

/-- P63-65-RERUNS §3.3, Unknowns, in the normalized logarithmic form
used by RIEPS-CLOSE §4.3: delta ell=log gamma_epsilon-log gamma^s. -/
noncomputable def logarithmicGammaDifference (g ge : ℝ × ℝ → ℝ) (eps : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  Real.log (ge p)-(eps*(2-eps)*Real.log 2+(1-eps)^2*Real.log (g p))

/-- P63-65-RERUNS §3.3, D-r: a=gamma_epsilon/gamma-1. -/
noncomputable def relativeGamma (g ge : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ge p/g p-1

/-- P63-65-RERUNS §3.3, D-r: b=partial_v(delta r)/partial_v r. -/
noncomputable def relativeRadiusV (D : Set (ℝ × ℝ)) (r rE : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := partialV D (radiusDifference r rE) p/partialV D r p

/-- P63-65-RERUNS §3.3, D-r: the coefficient denoted c=delta r/r. -/
noncomputable def relativeRadius (r rE : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  radiusDifference r rE p/r p

/-- RR-63D-64C1 §1.5: Pi=(1+a)(1+b)(1+c)-1 in the radius difference equation. -/
noncomputable def radiusDifferenceProduct (D : Set (ℝ × ℝ))
    (r rE g ge : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1+relativeGamma g ge p)*(1+relativeRadiusV D r rE p)*(1+relativeRadius r rE p)-1

/-- P63-65-RERUNS §3.3, D-phi, and RR-63D-64C1 §1.7a, I1:
the source forcing F_delta, with phi^s=(1-epsilon)phi. -/
noncomputable def scalarDifferenceForcing (D : Set (ℝ × ℝ))
    (r rE phi : ℝ × ℝ → ℝ) (eps : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(2*radiusDifference r rE p*partialU D (partialV D (fun q => (1-eps)*phi q)) p+
    partialU D (radiusDifference r rE) p*partialV D (fun q => (1-eps)*phi q) p+
    partialV D (radiusDifference r rE) p*partialU D (fun q => (1-eps)*phi q) p)

end CriticalCollapse.RiEps
