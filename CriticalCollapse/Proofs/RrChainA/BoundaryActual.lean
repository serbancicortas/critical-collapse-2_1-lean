module

public import CriticalCollapse.Proofs.RrChainA.Boundary
public import CriticalCollapse.Proofs.Ria279.UniformInputsSeven

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set GammaCe Ri211 Riabc272 Ria279
open scoped ContDiff

/-- Graph node R63B-1 (RR-63B-STEPS L77–89): actual solution-data
boundary jets, with background smoothness derived from the landed Region I
centre-data theorem. The common cutoff is chosen before every parameter,
cone, epsilon and field; there is no independent smoothness premise. -/
theorem r63b1_boundaryJets_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ c K uIn a b eps : ℝ,
      (c^2,K) ∈ campaignParameters n Λ → uIn < 0 → |uIn| ≤ U →
      ∀ D : NonCollapsingSolutionData a b eps Λ,
      D.domain = regionK (c^2) K uIn →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi → b < 0 →
      (∀ k : ℕ, ∀ v ∈ Icc a b,
      iteratedDerivWithin k (fun v => D.radiusEps (a,v)-garfinkleR (a,v)) (Icc a b) v =
        iteratedDerivWithin k (fun v => D.radius (a,v)-garfinkleR (a,v)) (Icc a b) v ∧
      iteratedDerivWithin k (fun v => D.phiEps (a,v)-garfinklePhi ((1-eps)*c) (a,v)) (Icc a b) v =
        (1-eps)*iteratedDerivWithin k (fun v => D.phi (a,v)-garfinklePhi c (a,v)) (Icc a b) v ∧
      iteratedDerivWithin k (fun v =>
        Real.log (D.OmegaEpsSq (a,v)/partialV D.domainEps D.radiusEps (a,v))-
          Real.log (garfinkleGamma ((1-eps)*c) (a,v))) (Icc a b) v =
        (1-eps)^2*iteratedDerivWithin k (fun v =>
          Real.log (D.OmegaSq (a,v)/partialV D.domain D.radius (a,v))-
            Real.log (garfinkleGamma c (a,v))) (Icc a b) v ∧
      iteratedDerivWithin k (fun v =>
        Real.log (D.OmegaEpsSq (a,v))-Real.log (garfinkleGamma ((1-eps)*c) (a,v)/2)) (Icc a b) v =
        (1-eps)^2*iteratedDerivWithin k (fun v =>
          Real.log (D.OmegaSq (a,v))-Real.log (garfinkleGamma c (a,v)/2)) (Icc a b) v +
        iteratedDerivWithin k (fun v =>
          eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))) (Icc a b) v) ∧
    eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,a)) = 0 := by
  obtain ⟨C0,hC0,U,hU,hU1,HI⟩ := rr63aU_inputs7 hn hΛ
  refine ⟨U,hU,hU1,?_⟩
  intro c K uIn a b eps hparam hu hcut D hdom hcentre hb
  have hs2 : IsDoubleNullSolution 2 Λ D.domain D.OmegaSq D.radius D.phi :=
    ⟨le_rfl,D.solution.2.1,D.solution.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.1.of_le (by norm_num),D.solution.2.2.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.2.2⟩
  have hpos : ∀ p ∈ D.domain, p.1 < p.2 → 0 < D.radius p := by
    intro p hp hlt
    exact lt_of_le_of_ne (hcentre.1 p hp).1
      (fun he => hlt.ne ((hcentre.1 p hp).2.mp he.symm))
  have hc : ∀ t, (t,t) ∈ D.domain → D.radius (t,t) = 0 ∧
      partialV D.domain D.radius (t,t) = 1/2 ∧ D.OmegaSq (t,t) = 1 ∧
      D.phi (t,t) = phiCenterLog c t := by
    intro t ht
    have hh := hcentre.2 (t,t) ht rfl
    exact ⟨(hcentre.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
  rw [hdom] at hs2 hpos hc
  have H := (HI c K uIn hparam hu hcut).2 D.OmegaSq D.radius D.phi hs2 hpos hc
  have hΩ : ContDiffOn ℝ ∞ D.OmegaSq D.domain := by
    rw [hdom]
    exact H.2.2.2.2.1
  have hr : ContDiffOn ℝ ∞ D.radius D.domain := by
    rw [hdom]
    exact H.2.2.2.2.2.1
  exact r63b1_allBoundaryJets D hb c hΩ hr

end CriticalCollapse.RrChainA
