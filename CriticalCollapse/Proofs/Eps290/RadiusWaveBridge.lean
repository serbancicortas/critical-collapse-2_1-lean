module

public import CriticalCollapse.Proofs.Eps290.InteriorRadius
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.Eps290
open Set MeasureTheory

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-interior
(source L2342, L2351–2352): logarithmic scaling gives the exact multiplicative
formula for positive quotient lapses. -/
theorem gammaScaling_of_log {gamma gammaEps eps : ℝ} (hg : 0 < gamma)
    (hge : 0 < gammaEps)
    (hlog : Real.log gammaEps = (1 - eps)^2 * Real.log gamma + eps * (2 - eps) * Real.log 2) :
    gammaEps = (2 : ℝ) ^ (eps * (2 - eps)) * gamma ^ ((1 - eps)^2) := by
  apply Real.log_injOn_pos hge (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos hg _))
  rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.rpow_pos_of_pos hg _).ne',
    Real.log_rpow (by norm_num), Real.log_rpow hg]
  linarith

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-interior
(source L2351–2352): the actual wave equation on the cone yields the
integrated formula, with frozen within-domain partials. The closure condition
is the precise geometric premise needed for mixed-partial commutation. -/
theorem incomingRadiusTrace_eq_partialU_of_solution
    {a eps Lambda : ℝ} (D : GammaCe.NonCollapsingInteriorData a eps Lambda)
    (hvertex : partialU D.domainEps D.radiusEps (a,a) = -1 / 2)
    (hclosure : ∀ t ∈ Ico a 0, (a,t) ∈ closure (interior D.domainEps)) :
    ∀ v ∈ Ico a 0,
      partialU D.domainEps D.radiusEps (a,v) =
        incomingRadiusTrace a Lambda eps
          (fun t => D.OmegaSq (a,t) / partialV D.domain D.radius (a,t))
          (fun t => D.radius (a,t)) (fun t => partialV D.domain D.radius (a,t)) v := by
  intro v hv
  let gamma := fun t => D.OmegaSq (a,t) / partialV D.domain D.radius (a,t)
  let density := fun t => Lambda / 2 * (2 : ℝ) ^ (eps * (2 - eps)) *
    (gamma t) ^ ((1 - eps)^2) * D.radius (a,t) * partialV D.domain D.radius (a,t)
  have hdensity : ∀ t ∈ Ico a 0,
      density t = Lambda / 2 * D.OmegaEpsSq (a,t) * D.radiusEps (a,t) := by
    intro t ht
    have hb : t/2 ∈ Ioo a 0 := ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
    have heq := (D.onSegment (t/2) hb).dRadius_eq (x := t) ⟨ht.1, by linarith [ht.2]⟩
    change partialV D.domainEps D.radiusEps (a,t) = partialV D.domain D.radius (a,t) at heq
    have hg : 0 < gamma t := div_pos
      (D.solution.2.2.2.2.2.1 (a,t) (D.cone t ht)) (D.dRadius_pos t ht)
    have hge : 0 < D.OmegaEpsSq (a,t) / partialV D.domain D.radius (a,t) := div_pos
      (D.solutionEps.2.2.2.2.2.1 (a,t) (D.coneEps t ht)) (D.dRadius_pos t ht)
    have hlog := GammaCe.gammaFormulaOnCEps_interior D ht
    rw [heq] at hlog
    have hgE := gammaScaling_of_log hg hge hlog
    have hO := (div_eq_iff (D.dRadius_pos t ht).ne').1 hgE
    dsimp [density]
    rw [hO, D.radius_data t ht]
    ring
  have hsub : Icc a v ⊆ Ico a 0 := fun t ht => ⟨ht.1, ht.2.trans_lt hv.2⟩
  have hcone : ∀ t ∈ Icc a v, (a,t) ∈ D.domainEps := fun t ht => D.coneEps t (hsub ht)
  have hr2 : ContDiffOn ℝ 2 D.radiusEps D.domainEps := D.solutionEps.2.2.2.1.of_le (by norm_num)
  have hdu : ContDiffOn ℝ 1 (partialU D.domainEps D.radiusEps) D.domainEps :=
    DoubleNull.contDiffOn_partialU (n := 1) hr2 D.solutionEps.2.1
  have hder : ∀ t ∈ Icc a v,
      HasDerivWithinAt (fun y => partialU D.domainEps D.radiusEps (a,y))
        (density t) (Icc a v) t := by
    intro t ht
    have hp := hcone t ht
    have h := GammaCe.trace_hasDerivWithinAt hcone (hdu.differentiableOn (by norm_num) (a,t) hp)
    have hc := DoubleNull.partialU_partialV_comm hr2 D.solutionEps.2.1 hp (hclosure t (hsub ht))
    have hw := (D.solutionEps.2.2.2.2.2.2 (a,t) hp).2.1
    rw [hdensity t (hsub ht)]
    convert h using 1
    linarith
  have hcont : ContinuousOn density (Icc a v) := by
    have hpair : ContinuousOn (fun t : ℝ => (a,t)) (Icc a v) := by fun_prop
    have hO := D.solutionEps.2.2.1.continuousOn.comp hpair hcone
    have hr := D.solutionEps.2.2.2.1.continuousOn.comp hpair hcone
    exact (((show ContinuousOn (fun _ : ℝ => Lambda / 2) (Icc a v) from continuousOn_const).mul hO).mul hr).congr
      (fun t ht => hdensity t (hsub ht))
  have hint : IntervalIntegrable density volume a v := hcont.intervalIntegrable_of_Icc hv.1
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hv.1
    (fun t ht => (hder t ht).continuousWithinAt)
    (fun t ht => (hder t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))) hint
  rw [hvertex] at he
  change partialU D.domainEps D.radiusEps (a,v) = -1 / 2 + ∫ t in a..v, density t
  linarith

end CriticalCollapse.Eps290
