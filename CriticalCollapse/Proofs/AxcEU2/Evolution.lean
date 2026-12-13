module

public import CriticalCollapse.Proofs.AxcEU.JointRegularity

@[expose] public section

namespace CriticalCollapse.AxcEU2

open AxcEU AxcLip AxcK3Verified Set

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4(b), L.294,L.332):
the joint IF reconstruction has C2 radius and C1 metric and solves both
nondivided evolution equations, independently of scalar corner compatibility.
The radius equation holds at c as well; the metric mixed equation holds
off c, as in the source C1-class convention. -/
theorem gtAxcExistence_evolution {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (Q : Field η) (h : IsIFSystem e ηe Λ U Q) :
    ContDiffOn ℝ 2 (reconstructedR e U) (quadrant η) ∧
      ContDiffOn ℝ 1 (reconstructedOmega e U) (quadrant η) ∧
      (∀ z ∈ quadrant η, HasDerivWithinAt
        (fun x => partialV (quadrant η) (reconstructedR e U) (x, z.2))
        (|Λ| / 2 * Real.exp (reconstructedOmega e U z) * reconstructedR e U z)
        (Icc 0 η) z.1) ∧
      (∀ z : Domain η, HasDerivWithinAt
        (fun x => partialV (quadrant η) (reconstructedOmega e U) (x, z.1.2))
        (U.p z * Q z + |Λ| / 2 * Real.exp (reconstructedOmega e U z.1))
        (Icc 0 η) z.1.1) :=
  ⟨gtAxcExistence_radius_C2 he hη hηe U Q h,
    reconstructedOmega_contDiffOn he hη hηe U,
    fun _ hz => gtAxcExistence_radius_equation he hη hηe U Q h hz,
    fun z => gtAxcExistence_omega_equation he hη hηe U Q h z⟩

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4(b), L.294,L.332):
the metric mixed derivative's actual source is continuous off c, without
any compatibility or continuity premise for P,Q at c. -/
theorem gtAxcExistence_omegaSource_continuous {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (Q : Field η) :
    ContinuousOn (fun z => representative U.p z * representative Q z +
      |Λ| / 2 * Real.exp (reconstructedOmega e U z)) (quadrant η \ {(0, 0)}) :=
  ((representative_sourceField U.p).1.mul (representative_sourceField Q).1).add
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      ((reconstructedOmega_contDiffOn he hη hηe U).continuousOn.mono sdiff_subset)))

end CriticalCollapse.AxcEU2
