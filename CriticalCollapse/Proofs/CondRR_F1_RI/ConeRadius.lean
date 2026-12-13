module

public import CriticalCollapse.Proofs.RrChainA.AnomalyLower
public import CriticalCollapse.Proofs.Riabc272.RegionRegular
public import CriticalCollapse.Proofs.Ren227.Taylor

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Elem GammaCe NCData Ri211 Riabc272 RrChainA Rrx294
open scoped Topology

set_option autoImplicit false

/-- Begin the background strip at the characteristic time while keeping
the closed cone in its carrier. -/
theorem rrF1RI_restrictBackgroundToCone {c Λ uIn a z eps : ℝ}
    (hΛ : Λ < 0) (ha : a < 0) (D : NonCollapsingSolutionData a z eps Λ)
    (hDom : D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn)
    (hd : HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi) :
    let Q := regionK (c^2) (curveCoeffEps c Λ 0) a
    Q ⊆ D.domain ∧ UniqueDiffOn ℝ Q ∧
    IsDoubleNullSolution 2 Λ Q D.OmegaSq D.radius D.phi ∧
    HasCenterData Q (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
    ∀ v ∈ Icc a z, (a,v) ∈ Q := by
  let K := curveCoeffEps c Λ 0
  let Q := regionK (c^2) K a
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hz : (a,z) ∈ D.domain := D.cone z ⟨D.hab.le,le_rfl⟩
  have hzR : (a,z) ∈ regionK (c^2) K uIn := hDom ▸ hz
  have hP1 : K*|a|^(c^2+1) < 1 := by
    have hh : K*|a|^(c^2+2) < |a| := by
      have hzTop : z ≤ -(K*|a|^(c^2+2)) := hzR.2.2.2
      conv_rhs => rw [abs_of_neg ha]
      linarith only [hzTop,D.hab]
    have hA : 0 < |a| := abs_pos.mpr ha.ne
    rw [show c^2+2 = (c^2+1)+1 by ring,Real.rpow_add_one hA.ne',← mul_assoc] at hh
    by_contra hbad
    have hge := mul_le_mul_of_nonneg_right (le_of_not_gt hbad) hA.le
    linarith only [hh,hge]
  have hQ : UniqueDiffOn ℝ Q := riaBc_region_uniqueDiff (sq_nonneg c) hK ha hP1
  have hQD : Q ⊆ D.domain := by
    rw [hDom]
    intro p hp
    exact ⟨hzR.1.trans hp.1,hp.2⟩
  have hsD := LocRi191.gtContU_solution_two D.solution
  have hsQ := Model2.isDoubleNullSolution_mono hsD hQD hQ
  have hdQ := LocRi191.hasCenterData_restrict hsD hd hQD hQ
  exact ⟨hQD,hQ,hsQ,hdQ,fun v hv => ⟨le_rfl,ha,hv.1,hv.2.trans hzR.2.2.2⟩⟩

/-- The radius lower estimate depends on the size of the cone itself.
Restriction to its past centre region removes the smallness requirement
on the original initial time. -/
theorem rrF1RI_smallConeRadiusLower {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ b > 0, ∃ U > 0,
    ∀ c uIn a z eps : ℝ,
    c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → a < 0 → |a| ≤ U →
    ∀ D : NonCollapsingSolutionData a z eps Λ,
    D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
    HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
    ∀ v ∈ Icc a z, |v| ≤ |a|/4 →
      b * |Λ| * |a|^(c^2+2)*|v|^(-c^2-1) ≤
      partialV D.domainEps (partialV D.domainEps D.radiusEps) (a,v) := by
  obtain ⟨b,hb,U,hU,_,H⟩ := rrF1H_backgroundRadiusLower hn hΛ
  refine ⟨b,hb,U,hU,?_⟩
  intro c uIn a z eps hc ha haU D hDom hd v hv hFourth
  let Q := regionK (c^2) (curveCoeffEps c Λ 0) a
  obtain ⟨hQD,hQ,hsQ,hdQ,hCone⟩ := rrF1RI_restrictBackgroundToCone hΛ ha D hDom hd
  have hpQ := hCone v hv
  have hLower := H c a hc ha haU D.OmegaSq D.radius D.phi hsQ hdQ (a,v) hpQ hFourth
  have hJet := Ren227.iterate_partialV_subset hQD hQ D.solution.2.1
    (D.solution.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)) (by decide : 2 ≤ 2) hpQ
  change partialV Q (partialV Q D.radius) (a,v) =
    partialV D.domain (partialV D.domain D.radius) (a,v) at hJet
  change _ ≤ partialV Q (partialV Q D.radius) (a,v) at hLower
  have hDiffB := differentiableWithinAt_partialV
    (D.solution.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)) D.solution.2.1 (D.cone v hv)
  have hDiffE := differentiableWithinAt_partialV
    (D.solutionEps.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)) D.solutionEps.2.1 (D.coneEps v hv)
  have hTraceB := trace_hasDerivWithinAt D.cone hDiffB
  have hTraceE := trace_hasDerivWithinAt D.coneEps hDiffE
  have hEq := hTraceB.congr_of_mem (fun _ hw => D.dRadius_eq hw) hv
  have hSecond := (uniqueDiffOn_Icc D.hab v hv).eq_deriv _ hTraceE hEq
  exact hLower.trans_eq (hJet.trans hSecond.symm)

/-- Cone sharpness holds eventually in epsilon uniformly in the
initial time of the prescribed background. -/
theorem rrF1RI_eventuallyConeRadiusLower {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ b > 0, ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ c uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      let a := uEps eps
      let z := epsilonSeam c Λ eps
      ∀ D : NonCollapsingSolutionData a z eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      ∀ v ∈ Icc a z, |v| ≤ |a|/4 →
        b * |Λ| * |a|^(c^2+2)*|v|^(-c^2-1) ≤
        partialV D.domainEps (partialV D.domainEps D.radiusEps) (a,v) := by
  obtain ⟨b,hb,U,hU,H⟩ := rrF1RI_smallConeRadiusLower hn hΛ
  refine ⟨b,hb,?_⟩
  have hu : Filter.Tendsto (fun eps : ℝ => |uEps eps|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,abs_zero] using (continuous_abs.continuousAt.tendsto.comp
      (bn01_tendsto_zero.mono_right nhdsWithin_le_nhds))
  filter_upwards [hu (Iio_mem_nhds hU), self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)]
    with eps hcut he
  intro c uIn hc a z D hd hdata
  exact H c uIn a z eps hc (uEps_neg he) (le_of_lt hcut) D hd hdata

end CriticalCollapse.Cond
