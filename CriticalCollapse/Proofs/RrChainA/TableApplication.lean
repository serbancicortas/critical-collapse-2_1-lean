module

public import CriticalCollapse.Proofs.RrChainA.TableConversion
public import CriticalCollapse.Proofs.RrChainA.TableExponents

@[expose] public section
namespace CriticalCollapse.RrChainA
open Elem NCData Rrx294

/-- Graph node R63B-2, Table T2 analytic application (L94–126): every finite
selection of the actual table weights transfers with 2^50. All exponent
restrictions are discharged from the source parameter interval, rather than
left as separate Lipschitz premises. Coordinate/log-width and radius geometry
are retained as analytic inputs for application on the source domain. -/
theorem r63b2_tableApplication (s : Finset (Fin 13))
    {c eps rho0 rho u0 U v C Qbg Qeps coeff : ℝ}
    (hc0 : (7/8 : ℝ) ≤ c^2) (hc1 : c^2 < 1) (heps : 0 < eps) (heps1 : eps ≤ 1/16)
    (hr0 : 0 ≤ rho0) (hrr : rho0 ≤ rho) (hu0 : 0 ≤ u0) (huU : u0 ≤ U)
    (hU : 0 < U) (hv : 0 < v) (hUcut : |uEps eps| ≤ U) (hU1 : U ≤ 1)
    (hvwidth : eps*|Real.log v| ≤ 4*Real.log 2)
    (hC : 0 ≤ C) (hcoeff : |coeff| ≤ 1) (hscale : Qeps = coeff*Qbg)
    (hQ : |Qbg| ≤ C*∑ i ∈ s,
      rho0^(tableT2Radius i)*u0^(tableT2U (c^2) i)*v^(tableT2V (c^2) i)) :
    |Qeps| ≤ (2 : ℝ)^(50 : ℕ)*C*∑ i ∈ s,
      rho^(tableT2Radius i)*U^(tableT2U ((cEps c eps)^2) i)*v^(tableT2V ((cEps c eps)^2) i) := by
  have hpar := rrP_parameterShifts hc0 hc1 heps.le heps1
  have htab := r63b2_tableExponents hpar.2.2.2.1.le hpar.2.2.2.2.1 hc1.le
    heps.le hpar.2.2.1
  exact r63b2_finiteSumConversion s tableT2Radius (tableT2U (c^2))
    (tableT2U ((cEps c eps)^2)) (tableT2V (c^2)) (tableT2V ((cEps c eps)^2))
    hr0 hrr hu0 huU hU hv heps hUcut hU1 hvwidth
    (fun i _ => (htab i).1) (fun i _ => (htab i).2.2.1)
    (fun i _ => (htab i).2.2.2.2.1) (fun i _ => (htab i).2.2.2.2.2)
    hC hcoeff hscale hQ

end CriticalCollapse.RrChainA
