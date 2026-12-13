module

public import CriticalCollapse.Proofs.RrChainB.SourceDeltaSystem
public import CriticalCollapse.Proofs.RrChainB.EnergyFiniteness
public import CriticalCollapse.Proofs.Ria279.UniformEstimatesSeven
public import CriticalCollapse.Proofs.RrChainA.TableActual

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull RiEps NCData GammaCe

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §0.1, (r1),(r2)):
the source background solution and full centre data imply nonnegative
radius, the width-to-radius comparison, and radius monotonicity on
every truncated subtriangle. No numerical radius premise is needed. -/
theorem rr63Dc2I2_backgroundRadiusGeometry {c K Λ uIn uE : ℝ}
    {O r phi : ℝ × ℝ → ℝ} (hK : 0 < K) (hΛ : Λ ≤ 0)
    (hs : IsDoubleNullSolution 2 Λ (Ri211.regionK (c^2) K uIn) O r phi)
    (hd : HasCenterData (Ri211.regionK (c^2) K uIn) (phiCenterLog c) O r phi) :
    ∀ p ∈ Ri211.regionK (c^2) K uIn,
      0 ≤ r p ∧ p.2-p.1 ≤ 4*r p ∧ ∀ q ∈ deltaTriangle uE p, r q ≤ r p := by
  intro p hp
  have htri := Ri211.riaEs_region_triangle (sq_nonneg c) hK hp
  have hr := (hd.1 p hp).1
  refine ⟨hr,?_⟩
  by_cases hlt : p.1 < p.2
  · have hgarf : Ri211.regionK (c^2) K uIn ⊆ GarfExact.D0 := by
      intro q hq
      exact ⟨hq.2.2.1,hq.2.2.2.trans_lt (neg_neg_of_pos
        (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hq.2.1.ne) _)))⟩
    have hc := LocRi191.riaIe_source_centre hlt hs hd hgarf htri
    have H := LocRi191.improveA3_radius_monotonicity hs hΛ hlt htri
      (fun q hq => (hd.1 q (htri hq)).1)
      (fun s hs' => ⟨(hc s hs').1,(hc s hs').2.1,(hc s hs').2.2.1⟩)
    exact ⟨by linarith only [H.2.2,hr],fun q hq => H.2.1 q ⟨hq.1,hq.2.2.1,hq.2.2.2⟩⟩
  · have heq : p.1 = p.2 := le_antisymm hp.2.2.1 (not_lt.mp hlt)
    constructor
    · linarith only [heq,hr]
    intro q hq
    have hqp : q = p := by
      apply Prod.ext
      · linarith only [hq.1,hq.2.2.1,hq.2.2.2,heq]
      · linarith only [hq.1,hq.2.2.1,hq.2.2.2,heq]
    exact hqp ▸ le_rfl

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3, Zero data;
RR-63D-C2 §2.5): the actual scalar difference and its frozen outgoing
derivative vanish on the entire closed prescribed cone. The derivative
uses the epsilon domain for both scalar fields. -/
theorem rr63C_zeroCone {a b eps Λ : ℝ}
    (S : NonCollapsingSolutionData a b eps Λ) (hsub : S.domainEps ⊆ S.domain) :
    ∀ v ∈ Icc a b,
      scalarDifference S.phi S.phiEps eps (a,v) = 0 ∧
      partialV S.domainEps (scalarDifference S.phi S.phiEps eps) (a,v) = 0 := by
  intro v hv
  have hp := S.coneEps v hv
  have hdE := S.solutionEps.2.2.2.2.1.differentiableOn (by norm_num) (a,v) hp
  have hdB := S.solution.2.2.2.2.1.differentiableOn (by norm_num) (a,v) (hsub hp)
  constructor
  · exact sub_eq_zero.mpr (S.scalar_data v hv)
  · unfold scalarDifference
    rw [partialV_sub (S.solutionEps.2.1 _ hp) hdE ((hdB.mono hsub).const_mul _),
      GT03.partialV_const_mul _ (S.solutionEps.2.1 _ hp) (hdB.mono hsub),
      Model2.partialV_subset hsub S.solutionEps.2.1 hp hdB,S.dPhi_eq hv,sub_self]

/-- Graph node RR-63-DC2-I2, background typing (RR-63D-C2 §0.1;
RR-P4(iii)): the actual z-1 background belongs to the compact
parameter set, including the literal coefficient divided by four. -/
theorem rr63Dc2I2_backgroundParameter {n : ℕ} {c Λ : ℝ} (hn : 4 ≤ n)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) :
    (c^2,curveCoeffEps c Λ 0/4) ∈ Riabc272.campaignParameters n Λ := by
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmax : c^2 = 1-1/(2*(n : ℝ)) := by rw [hc]; field_simp
  have hcpos : 0 < c^2 := by linarith only [hc0]
  have hrec : 1/(2*c^2) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith only [hc0])
  have hrec0 : 0 ≤ 1/(2*c^2) := by positivity
  refine ⟨(c^2,-3-1/(2*c^2)),⟨⟨by linarith only [hc0],hmax.le⟩,
    ⟨by linarith only [hrec],by linarith only [hrec0]⟩⟩,?_⟩
  apply Prod.ext
  · rfl
  simp only [curveCoeffEps,zEps,cEps,sub_zero,one_mul]
  rw [show -3-1/(2*c^2) = (-2-1/(2*c^2))-1 by ring,
    Real.rpow_sub (by norm_num : (0 : ℝ) < 4),Real.rpow_one]
  change (4 : ℝ)^(-2-1/(2*c^2))/4*|Λ|^(1/c^2) =
    (4 : ℝ)^(-2-1/(2*c^2))*|Λ|^(1/c^2)/4
  ring

/-- Graph node RR-63-DC2-I2, background radius (RR-63D-C2 §0.1):
the landed uniform Region I result supplies r <= |u| on the actual
z-1 background, with a cutoff chosen before the cone and all fields. -/
theorem rr63Dc2I2_backgroundRadiusUpper {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ c uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn < 0 → |uIn| ≤ U →
      ∀ O r phi : ℝ × ℝ → ℝ,
      let D := Ri211.regionK (c^2) (curveCoeffEps c Λ 0/4) uIn
      IsDoubleNullSolution 2 Λ D O r phi → HasCenterData D (phiCenterLog c) O r phi →
      ∀ p ∈ D, r p ≤ 3*(p.2-p.1)/4 ∧ r p ≤ |p.1| := by
  obtain ⟨C0,_hC0,C,_hC,U,hU,hU1,HU⟩ := Ria279.rr63aU_estimates7 hn hΛ
  refine ⟨U,hU,hU1,?_⟩
  intro c uIn hc hu hcut O r phi D hs hd p hp
  have H := HU c (curveCoeffEps c Λ 0/4) uIn (rr63Dc2I2_backgroundParameter hn hc)
    hu hcut O r phi hs hd
  have hupper := ((H.2.2.1.1 p hp).1).2.2.2.2.2.1
  have hK : 0 < curveCoeffEps c Λ 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hΛ) (by norm_num)
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))
  refine ⟨hupper,?_⟩
  rw [abs_of_neg hp.2.1]
  linarith only [hupper,hv,hp.2.1]

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (RR-63D-C2 §0.1, (r1)):
the actual epsilon solution has outgoing radius derivative at least one
half, and r_epsilon >= (v-u)/2. The cone value is inherited from the
background; the other incoming endpoint lies at the normalized centre.
Both bounds follow from the equations and complete source data. -/
theorem rr63Dc2I2_epsilonRadiusLower {c K Λ eps uIn a b : ℝ}
    (hΛ : Λ ≤ 0) (hK : 0 < K) (hc : cEps c eps ≠ 0) (ha : a < 0)
    (S : NonCollapsingSolutionData a b eps Λ)
    (hdomB : S.domain = Ri211.regionK (c^2) K uIn)
    (hdomE : S.domainEps = regionIEps uIn a c Λ eps)
    (hb : b = vCurveEps c Λ eps a)
    {gB gE : ℝ → ℝ}
    (hdB : HasCenterData S.domain gB S.OmegaSq S.radius S.phi)
    (hdE : HasCenterData S.domainEps gE S.OmegaEpsSq S.radiusEps S.phiEps) :
    ∀ p ∈ S.domainEps, 1/2 ≤ partialV S.domainEps S.radiusEps p ∧
      (p.2-p.1)/2 ≤ S.radiusEps p := by
  have hs2 : IsDoubleNullSolution 2 Λ S.domain S.OmegaSq S.radius S.phi :=
    ⟨le_rfl,S.solution.2.1,S.solution.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.1.of_le (by norm_num),S.solution.2.2.2.2.1.of_le (by norm_num),
      S.solution.2.2.2.2.2⟩
  have hPB : ∀ p ∈ S.domain, 1/2 ≤ partialV S.domain S.radius p := by
    intro p hp
    have hpB : p ∈ Ri211.regionK (c^2) K uIn := hdomB ▸ hp
    have htri := Ri211.riaEs_region_triangle (sq_nonneg c) hK hpB
    have hseg : ∀ s ∈ Icc p.1 p.2, (s,p.2) ∈ S.domain := by
      intro s hs
      rw [hdomB]
      exact htri ⟨hs.1,hs.2,le_rfl⟩
    exact LocRi191.improveA3_partialV_lower hs2 hΛ hpB.2.2.1 hseg
      (fun s hs => (hdB.1 _ (hseg s hs)).1)
      (hdB.2 (p.2,p.2) (hseg p.2 ⟨hpB.2.2.1,le_rfl⟩) rfl).1
  have hPE : ∀ p ∈ S.domainEps, 1/2 ≤ partialV S.domainEps S.radiusEps p := by
    intro p hp
    have hpR : p ∈ regionIEps uIn a c Λ eps := hdomE ▸ hp
    let e := min p.2 a
    have hpe : p.1 ≤ e := le_min hpR.2.2.1 hpR.2.1
    have hseg : ∀ s ∈ Icc p.1 e, (s,p.2) ∈ S.domainEps := by
      intro s hs
      rw [hdomE]
      exact rr63Dc2I2_triangleInRegion hc ha hpR
        ⟨hs.1,hs.2.trans (min_le_right _ _),hs.2.trans (min_le_left _ _),le_rfl⟩
    have hend : 1/2 ≤ partialV S.domainEps S.radiusEps (e,p.2) := by
      by_cases hle : p.2 ≤ a
      · have heq : e = p.2 := min_eq_left hle
        exact (hdE.2 (e,p.2) (hseg e ⟨hpe,le_rfl⟩) heq).1.ge
      · have heq : e = a := min_eq_right (not_le.mp hle).le
        have hvb : p.2 ≤ b := by
          have H : (a,p.2) ∈ regionIEps uIn a c Λ eps := by
            rw [← hdomE]
            simpa only [heq] using hseg e ⟨hpe,le_rfl⟩
          simpa only [hb] using H.2.2.2
        have hv : p.2 ∈ Icc a b := ⟨(not_le.mp hle).le,hvb⟩
        rw [heq,S.dRadius_eq hv]
        exact hPB _ (S.cone _ hv)
    exact hend.trans (rrF1D_outgoingTransport S.solutionEps hΛ hpe hseg
      (fun s hs => (hdE.1 _ (hseg s hs)).1))
  intro p hp
  refine ⟨hPE p hp,?_⟩
  have hpR : p ∈ regionIEps uIn a c Λ eps := hdomE ▸ hp
  have hseg : ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ S.domainEps := by
    intro t ht
    rw [hdomE]
    exact ⟨hpR.1,hpR.2.1,ht.1,ht.2.trans hpR.2.2.2⟩
  have hr1 : ContDiffOn ℝ 1 S.radiusEps S.domainEps :=
    S.solutionEps.2.2.2.1.of_le (by norm_num)
  have hi := Energy2.integral_partialV_segment S.solutionEps.2.1 hr1
    (a := p.1) (b := p.2) (u := p.1)
    (by simpa only [uIcc_of_le hpR.2.2.1] using hseg)
  have hz : S.radiusEps (p.1,p.1) = 0 :=
    (hdE.1 _ (hseg p.1 ⟨le_rfl,hpR.2.2.1⟩)).2.mpr rfl
  have hvcont := (contDiffOn_partialV (n := 1)
    (S.solutionEps.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 S.radiusEps S.domainEps)
    S.solutionEps.2.1).continuousOn
  have hint : IntervalIntegrable (fun t => partialV S.domainEps S.radiusEps (p.1,t))
      volume p.1 p.2 := (hvcont.comp (by fun_prop) hseg).intervalIntegrable_of_Icc hpR.2.2.1
  have H := intervalIntegral.integral_mono_on hpR.2.2.1
    (intervalIntegrable_const (c := (1/2 : ℝ))) hint (fun t ht => hPE _ (hseg t ht))
  rw [hi,hz,sub_zero,intervalIntegral.integral_const] at H
  simpa only [smul_eq_mul,div_eq_mul_inv,one_mul] using H

end CriticalCollapse.RrChainB
