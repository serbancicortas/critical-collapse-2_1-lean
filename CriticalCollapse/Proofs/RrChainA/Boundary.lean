module

public import CriticalCollapse.Proofs.Rrx294.BoundaryJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set GammaCe Rrx294
open scoped ContDiff

/-- Graph node R63B-1, regularity intermediate (RR-63B-STEPS L77–89):
the frozen Garfinkle logarithmic lapse is smooth on the closed outgoing trace. -/
theorem r63b1_garfinkleLogTrace {a b : ℝ} (hb : b < 0) (c : ℝ) :
    ContDiffOn ℝ ∞ (fun v => Real.log (garfinkleGamma c (a,v) / 2)) (Icc a b) := by
  have hpath : ContDiffOn ℝ ∞ (fun v : ℝ => ((a,v) : ℝ × ℝ)) (Icc a b) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hm : MapsTo (fun v : ℝ => ((a,v) : ℝ × ℝ)) (Icc a b) GarfExact.D0 :=
    fun v hv => ⟨hv.1,hv.2.trans_lt hb⟩
  apply ((GarfExact.garfExact_lapse_smooth c).1.comp hpath hm).congr
  intro v hv
  rw [LocexRi184.garfinkleGamma_eq c (show (a,v) ∈ garfinkleDomain from hm hv)]
  simp [GarfExact.gamma,GarfExact.lapse]

/-- Graph node R63B-1, tangential-jet intermediate (RR-63B-STEPS L77–89):
all four identities hold at every within-interval jet order whenever the
background squared lapse and radius have the source interior smoothness.
The perturbed lapse needs only its prescribed C3 solution/data carrier. -/
theorem r63b1_allBoundaryJets {a b eps Λ : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (hb : b < 0) (c : ℝ)
    (hΩ : ContDiffOn ℝ ∞ D.OmegaSq D.domain)
    (hr : ContDiffOn ℝ ∞ D.radius D.domain) :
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
  have hpath : ContDiffOn ℝ ∞ (fun v : ℝ => ((a,v) : ℝ × ℝ)) (Icc a b) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hOtrace := hΩ.comp hpath D.cone
  have hOlog := hOtrace.log (fun v hv =>
    (D.solution.2.2.2.2.2.1 (a,v) (D.cone v hv)).ne')
  have hd : ContDiffOn ℝ ∞ (partialV D.domain D.radius) D.domain :=
    DoubleNull.contDiffOn_partialV (n := (⊤ : ℕ∞)) (by simpa using hr) D.solution.2.1
  have hd2 : ContDiffOn ℝ ∞ (fun v => 2*partialV D.domain D.radius (a,v)) (Icc a b) :=
    contDiffOn_const.mul (hd.comp hpath D.cone)
  have hH : ContDiffOn ℝ ∞ (fun v => eps*(2-eps)*Real.log
      (2*partialV D.domain D.radius (a,v))) (Icc a b) :=
    contDiffOn_const.mul (hd2.log
      (fun v hv => (mul_pos (by norm_num) (D.dRadius_pos v hv)).ne'))
  have hL := hOlog.sub (r63b1_garfinkleLogTrace hb c)
  have hscaled : ContDiffOn ℝ ∞ (fun v => (1-eps)^2*
      (Real.log (D.OmegaSq (a,v))-Real.log (garfinkleGamma c (a,v)/2))) (Icc a b) :=
    contDiffOn_const.mul hL
  constructor
  · intro k v hv
    obtain ⟨hR,hφ,hγ⟩ := Rrx294.r63b1_boundaryJets D hb c k v hv
    refine ⟨hR,hφ,hγ,?_⟩
    have heq : EqOn (fun v =>
        Real.log (D.OmegaEpsSq (a,v))-Real.log (garfinkleGamma ((1-eps)*c) (a,v)/2))
        (fun v => (1-eps)^2*(Real.log (D.OmegaSq (a,v))-
          Real.log (garfinkleGamma c (a,v)/2)) +
          eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))) (Icc a b) :=
      fun v hv => (r63b1_boundaryValues D hb c v hv).2.2.2
    rw [iteratedDerivWithin_congr heq hv,
      iteratedDerivWithin_fun_add hv (uniqueDiffOn_Icc D.hab)
        ((contDiffOn_infty.mp hscaled k) v hv)
        ((contDiffOn_infty.mp hH k) v hv),
      iteratedDerivWithin_const_mul_field]
  · exact r63b1_anomalyVertex eps D.dRadius_vertex

end CriticalCollapse.RrChainA
