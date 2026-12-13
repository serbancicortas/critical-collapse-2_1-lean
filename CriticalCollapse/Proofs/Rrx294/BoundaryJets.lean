module

public import CriticalCollapse.Proofs.Rrx294.Boundary

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set GammaCe

/-- Graph node R63B-1: the actual radius,
scalar and logarithmic gamma boundary identities hold at every tangential
jet order on the closed source interval. Both endpoints use within-domain
jets; no extension or ambient regularity is assumed. -/
theorem r63b1_boundaryJets {a b eps Λ : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (hb : b < 0) (c : ℝ) (k : ℕ) :
    ∀ v ∈ Icc a b,
      iteratedDerivWithin k (fun v => D.radiusEps (a,v)-garfinkleR (a,v)) (Icc a b) v =
        iteratedDerivWithin k (fun v => D.radius (a,v)-garfinkleR (a,v)) (Icc a b) v ∧
      iteratedDerivWithin k (fun v => D.phiEps (a,v)-garfinklePhi ((1-eps)*c) (a,v)) (Icc a b) v =
        (1-eps)*iteratedDerivWithin k (fun v => D.phi (a,v)-garfinklePhi c (a,v)) (Icc a b) v ∧
      iteratedDerivWithin k (fun v =>
        Real.log (D.OmegaEpsSq (a,v)/partialV D.domainEps D.radiusEps (a,v))-
          Real.log (garfinkleGamma ((1-eps)*c) (a,v))) (Icc a b) v =
        (1-eps)^2*iteratedDerivWithin k (fun v =>
          Real.log (D.OmegaSq (a,v)/partialV D.domain D.radius (a,v))-
            Real.log (garfinkleGamma c (a,v))) (Icc a b) v := by
  have hr : EqOn (fun v => D.radiusEps (a,v)-garfinkleR (a,v))
      (fun v => D.radius (a,v)-garfinkleR (a,v)) (Icc a b) := by
    intro v hv
    exact (r63b1_boundaryValues D hb c v hv).1
  have hφ : EqOn (fun v => D.phiEps (a,v)-garfinklePhi ((1-eps)*c) (a,v))
      (fun v => (1-eps)*(D.phi (a,v)-garfinklePhi c (a,v))) (Icc a b) := by
    intro v hv
    exact (r63b1_boundaryValues D hb c v hv).2.1
  have hγ : EqOn (fun v =>
      Real.log (D.OmegaEpsSq (a,v)/partialV D.domainEps D.radiusEps (a,v))-
        Real.log (garfinkleGamma ((1-eps)*c) (a,v)))
      (fun v => (1-eps)^2*(Real.log (D.OmegaSq (a,v)/partialV D.domain D.radius (a,v))-
        Real.log (garfinkleGamma c (a,v)))) (Icc a b) := by
    intro v hv
    exact (r63b1_boundaryValues D hb c v hv).2.2.1
  intro v hv
  exact ⟨iteratedDerivWithin_congr hr hv,
    r63b1_scaledTraceJets hφ k v hv,r63b1_scaledTraceJets hγ k v hv⟩

end CriticalCollapse.Rrx294
