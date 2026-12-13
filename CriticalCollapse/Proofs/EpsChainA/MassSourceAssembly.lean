module

public import CriticalCollapse.Proofs.EpsChainA.Mass
public import CriticalCollapse.Proofs.Eps290.RadiusWaveBridge

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set MeasureTheory

/-- Graph node P:future-non-collapsing-proposition#hawking-mass-on-c-eps
(source L2347–2357), actual-field assembly on the two covering cone pieces.
The incoming-radius trace inputs retain their integral clauses; they are
analytic restrictions on supplied fields, not complete uniform node exports. The gamma identities and positive perturbed derivatives are
derived from the source data. The quadratic interior error is converted to
the common c²+1 rate. The single coefficient is exactly 4 max(CI,CE).
Complete source development and predecessor instantiation remain open. -/
theorem futureNonCollapsingProposition_hawkingMassOnCEps_of_radiusInputs
    {c a eps Lambda vC VC V0 CI CE : ℝ}
    (ha1 : |a| ≤ 1) (hc : c^2 ≤ 1)
    (D : GammaCe.NonCollapsingInteriorData a eps Lambda)
    (E : GammaCe.NonCollapsingExteriorData D vC VC V0)
    (hInteriorTrace : ∀ v ∈ Icc a vC,
      partialU D.domainEps D.radiusEps (a,v) = -1/2+
        ∫ t in a..v, Lambda/2*(2 : ℝ)^(eps*(2-eps))*
          (D.OmegaSq (a,t)/partialV D.domain D.radius (a,t))^((1-eps)^2)*
            D.radius (a,t)*partialV D.domain D.radius (a,t) ∧
      |partialU D.domainEps D.radiusEps (a,v)+1/2| ≤ CI*|a|^2)
    (hExteriorTrace : ∀ V ∈ Icc VC V0, ∃ eI : ℝ,
      |eI| ≤ CI*|a|^2 ∧
      partialU E.domainEps E.radiusEps (a,V) = -1/2+
        (∫ t in VC..V, Lambda/2*(2 : ℝ)^(eps*(2-eps))*
          (E.OmegaSq (a,t)/partialV E.domain E.radius (a,t))^((1-eps)^2)*
            E.radius (a,t)*partialV E.domain E.radius (a,t))+eI ∧
      |partialU E.domainEps E.radiusEps (a,V)+1/2| ≤ CE*|a|^(c^2+1)) :
    ∃ eIn eOut : ℝ → ℝ,
      (∀ v ∈ Icc a vC,
        |eIn v| ≤ (4*max CI CE)*|a|^(c^2+1) ∧
        hawkingMass Lambda D.domainEps D.OmegaEpsSq D.radiusEps (a,v) =
          ((-2+eIn v)/(D.OmegaSq (a,v)/partialV D.domain D.radius (a,v)))*
            (2 : ℝ)^(-eps*(2-eps))*
              (D.OmegaSq (a,v)/partialV D.domain D.radius (a,v))^(eps*(2-eps))-
                Lambda*(D.radius (a,v))^2+1) ∧
      (∀ V ∈ Icc VC V0,
        |eOut V| ≤ (4*max CI CE)*|a|^(c^2+1) ∧
        hawkingMass Lambda E.domainEps E.OmegaEpsSq E.radiusEps (a,V) =
          ((-2+eOut V)/(E.OmegaSq (a,V)/partialV E.domain E.radius (a,V)))*
            (2 : ℝ)^(-eps*(2-eps))*
              (E.OmegaSq (a,V)/partialV E.domain E.radius (a,V))^(eps*(2-eps))-
                Lambda*(E.radius (a,V))^2+1) := by
  have hCI : 0 ≤ CI := by
    have hh := (hInteriorTrace a ⟨le_rfl,E.hvC.1⟩).2
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hh)
      (sq_pos_of_pos (abs_pos.mpr D.ha.ne))
  have hpow : |a|^(2 : ℕ) ≤ |a|^(c^2+1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr D.ha.ne) ha1 (by linarith : c^2+1 ≤ (2 : ℝ))
  have hDrv : ∀ v ∈ Ico a 0,
      partialV D.domainEps D.radiusEps (a,v) = partialV D.domain D.radius (a,v) := by
    intro v hv
    have hb : v/2 ∈ Ioo a 0 := ⟨by linarith [hv.1,hv.2],by linarith [hv.2]⟩
    exact (D.onSegment (v/2) hb).dRadius_eq ⟨hv.1,by linarith [hv.2]⟩
  let SI : Set (ℝ × ℝ) := {p | p.1 = a ∧ p.2 ∈ Icc a vC}
  let SE : Set (ℝ × ℝ) := {p | p.1 = a ∧ p.2 ∈ Icc VC V0}
  have hIn : ∀ p ∈ SI, p ∈ D.domain ∧ p ∈ D.domainEps ∧ p.2 ∈ Ico a 0 := by
    intro p hp
    have hv : p.2 ∈ Ico a 0 := ⟨hp.2.1,hp.2.2.trans_lt E.hvC.2⟩
    have hh : (a,p.2) ∈ D.domain ∧ (a,p.2) ∈ D.domainEps ∧ p.2 ∈ Ico a 0 :=
      ⟨D.cone p.2 hv,D.coneEps p.2 hv,hv⟩
    simpa only [← hp.1,Prod.mk.eta] using hh

  obtain ⟨eI,hI⟩ := hawkingMassOnCEps_of_traceEstimates
    (D := D.domainEps) (S := SI) (Lambda := Lambda) (eps := eps) (a := a)
    (s := c^2+1) (C := max CI CE) (O := D.OmegaEpsSq) (r := D.radiusEps)
    (g := fun p => D.OmegaSq p/partialV D.domain D.radius p)
    (fun p hp => by
      have ht := hIn p hp
      simpa only [← hp.1,Prod.mk.eta] using
        div_pos (D.solution.2.2.2.2.2.1 p ht.1) (D.dRadius_pos p.2 ht.2.2))
    (fun p hp => by
      have ht := hIn p hp
      have hd : partialV D.domainEps D.radiusEps p = partialV D.domain D.radius p := by
        simpa only [← hp.1,Prod.mk.eta] using hDrv p.2 ht.2.2
      rw [hd]
      exact div_pos (D.solutionEps.2.2.2.2.2.1 p ht.2.1)
        (by simpa only [← hp.1,Prod.mk.eta] using D.dRadius_pos p.2 ht.2.2))
    (fun p hp => by
      simpa only [← hp.1,Prod.mk.eta] using GammaCe.gammaFormulaOnCEps_interior D (hIn p hp).2.2)
    (fun p hp => by
      have hh := (hInteriorTrace p.2 hp.2).2
      have hh' := hh.trans (mul_le_mul_of_nonneg_left hpow hCI)
      have hm := mul_le_mul_of_nonneg_right (le_max_left CI CE)
        (Real.rpow_nonneg (abs_nonneg a) (c^2+1))
      simpa only [← hp.1,Prod.mk.eta] using hh'.trans hm)
  obtain ⟨eE,hE⟩ := hawkingMassOnCEps_of_traceEstimates
    (D := E.domainEps) (S := SE) (Lambda := Lambda) (eps := eps) (a := a)
    (s := c^2+1) (C := max CI CE) (O := E.OmegaEpsSq) (r := E.radiusEps)
    (g := fun p => E.OmegaSq p/partialV E.domain E.radius p)
    (fun p hp => by
      simpa only [← hp.1,Prod.mk.eta] using
        div_pos (E.solution.2.2.2.2.2.1 (a,p.2) (E.cone p.2 hp.2)) (E.dRadius_pos p.2 hp.2))
    (fun p hp => by
      have hd : partialV E.domainEps E.radiusEps p = partialV E.domain E.radius p := by
        simpa only [← hp.1,Prod.mk.eta] using E.dRadius_eq hp.2
      rw [hd]
      simpa only [← hp.1,Prod.mk.eta] using
        div_pos (E.solutionEps.2.2.2.2.2.1 (a,p.2) (E.coneEps p.2 hp.2)) (E.dRadius_pos p.2 hp.2))
    (fun p hp => by
      simpa only [← hp.1,Prod.mk.eta] using GammaCe.gammaFormulaOnCEps_exterior E p.2 hp.2)
    (fun p hp => by
      obtain ⟨_e,_ei,_eq,hh⟩ := hExteriorTrace p.2 hp.2
      have hm := mul_le_mul_of_nonneg_right (le_max_right CI CE)
        (Real.rpow_nonneg (abs_nonneg a) (c^2+1))
      simpa only [← hp.1,Prod.mk.eta] using hh.trans hm)
  refine ⟨fun v => eI (a,v),fun V => eE (a,V),?_,?_⟩
  · intro v hv
    have hh := hI (a,v) ⟨rfl,hv⟩
    rw [D.radius_data v ⟨hv.1,hv.2.trans_lt E.hvC.2⟩] at hh
    exact hh
  · intro V hV
    have hh := hE (a,V) ⟨rfl,hV⟩
    rw [E.radius_data V hV] at hh
    exact hh

end CriticalCollapse.EpsChainA
