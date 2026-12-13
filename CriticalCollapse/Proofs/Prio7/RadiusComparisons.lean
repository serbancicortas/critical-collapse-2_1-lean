module

public import CriticalCollapse.Proofs.Prio7.RegionIPositivity

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData GammaCe

/-- Graph predecessor R63B-5(c) (RR-63B-STEPS, section 5): integrating
the actual outgoing radius jet gives both radius bounds, including the
regular centre. This uses no quotient at a zero radius. -/
theorem r63b5_radiusFromOutgoing {D : Set (ℝ × ℝ)}
    {r : ℝ × ℝ → ℝ} {u v lo hi : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    (huv : u ≤ v) (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hz : r (u,u) = 0)
    (hb : ∀ t ∈ Icc u v, lo ≤ partialV D r (u,t) ∧
      partialV D r (u,t) ≤ hi) :
    lo*(v-u) ≤ r (u,v) ∧ r (u,v) ≤ hi*(v-u) := by
  have hI : IntervalIntegrable (fun t => partialV D r (u,t))
      MeasureTheory.volume u v :=
    ((contDiffOn_partialV (n := 1) hr hD).continuousOn.comp
      (by fun_prop) hseg).intervalIntegrable_of_Icc huv
  have hFTC := Energy2.integral_partialV_segment (a := u) (b := v) (u := u)
    hD (hr.of_le (by norm_num))
    (by simpa only [uIcc_of_le huv] using hseg)
  rw [hz,sub_zero] at hFTC
  have hl := intervalIntegral.integral_mono_on huv intervalIntegrable_const hI
    (fun t ht => (hb t ht).1)
  have hh := intervalIntegral.integral_mono_on huv hI intervalIntegrable_const
    (fun t ht => (hb t ht).2)
  rw [intervalIntegral.integral_const,hFTC] at hl hh
  simp only [smul_eq_mul] at hl hh
  constructor <;> nlinarith only [hl,hh]

/-- Graph predecessor R63B-5(c) and the RR-63-DC2 radius comparison
input (RR-63D-C2, section 2.3): division-free comparisons follow from
the two outgoing jet ranges. Both radii vanish at the centre; the literal
quotient comparison is asserted only where the denominator is positive.
The outgoing upper bounds remain explicit analytic suppliers. -/
theorem r63b5_divisionFreeComparisons {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L u v : ℝ}
    {gB gE : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    (hdB : HasCenterData D gB O r phi)
    (hdE : HasCenterData D gE OE rE phiE)
    (huv : u ≤ v) (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hb : ∀ t ∈ Icc u v, 1/2 ≤ partialV D r (u,t) ∧
      partialV D r (u,t) ≤ 3/4)
    (hbe : ∀ t ∈ Icc u v, 1/2 ≤ partialV D rE (u,t) ∧
      partialV D rE (u,t) ≤ 3/4) :
    (v-u)/2 ≤ r (u,v) ∧ r (u,v) ≤ 3*(v-u)/4 ∧
    (v-u)/2 ≤ rE (u,v) ∧ rE (u,v) ≤ 3*(v-u)/4 ∧
    2*r (u,v)/3 ≤ rE (u,v) ∧ rE (u,v) ≤ 3*r (u,v)/2 ∧
    (u < v → rE (u,v)/r (u,v) ∈ Icc (2/3 : ℝ) (3/2)) := by
  have h0 := hseg u ⟨le_rfl,huv⟩
  have hr := r63b5_radiusFromOutgoing hs.2.1
    (hs.2.2.2.1.of_le (by norm_num)) huv hseg
    ((hdB.1 (u,u) h0).2.mpr rfl) hb
  have hre := r63b5_radiusFromOutgoing he.2.1
    (he.2.2.2.1.of_le (by norm_num)) huv hseg
    ((hdE.1 (u,u) h0).2.mpr rfl) hbe
  have hc : 2*r (u,v)/3 ≤ rE (u,v) ∧ rE (u,v) ≤ 3*r (u,v)/2 := by
    constructor <;> nlinarith only [hr.1,hr.2,hre.1,hre.2]
  refine ⟨by nlinarith only [hr.1],by nlinarith only [hr.2],
    by nlinarith only [hre.1],by nlinarith only [hre.2],hc.1,hc.2,?_⟩
  intro huv'
  have hrpos : 0 < r (u,v) := by nlinarith only [hr.1,huv']
  constructor
  · exact (le_div_iff₀ hrpos).mpr (by nlinarith only [hc.1])
  · exact (div_le_iff₀ hrpos).mpr (by nlinarith only [hc.2])

/-- Graph node RR-63-B and predecessor R63B-5 (RR-63B-STEPS,
section 5): the prescribed epsilon solution has the stronger lower
radius bound (v-u)/2 everywhere on its actual closed region. The proof
uses only the equations, centre gauge and unchanged outgoing cone data.
It does not use a bootstrap estimate, radius ratio or new cutoff. -/
theorem rr63B_epsilonRadiusLower {c K L eps uIn a b : ℝ}
    (hK : 0 < K) (hL : L ≤ 0) (hc : cEps c eps ≠ 0) (ha : a < 0)
    (S : NonCollapsingSolutionData a b eps L)
    (hdomB : S.domain = Ri211.regionK (c^2) K uIn)
    (hdomE : S.domainEps = regionIEps uIn a c L eps)
    (hb : b = vCurveEps c L eps a)
    {gB gE : ℝ → ℝ}
    (hdB : HasCenterData S.domain gB S.OmegaSq S.radius S.phi)
    (hdE : HasCenterData S.domainEps gE S.OmegaEpsSq S.radiusEps S.phiEps) :
    ∀ p ∈ S.domainEps, (p.2-p.1)/2 ≤ S.radiusEps p := by
  have hout := rr63B_epsilonOutgoingLower hK hL hc ha S hdomB hdomE hb hdB hdE
  intro p hp
  have hpR : p ∈ regionIEps uIn a c L eps := hdomE ▸ hp
  have hseg : ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ S.domainEps := by
    intro t ht
    rw [hdomE]
    exact ⟨hpR.1,hpR.2.1,ht.1,ht.2.trans hpR.2.2.2⟩
  have hI : IntervalIntegrable (fun t => partialV S.domainEps S.radiusEps (p.1,t))
      MeasureTheory.volume p.1 p.2 :=
    ((contDiffOn_partialV (n := 1)
      (S.solutionEps.2.2.2.1.of_le (by norm_num)) S.solutionEps.2.1).continuousOn.comp
        (by fun_prop) hseg).intervalIntegrable_of_Icc hpR.2.2.1
  have hFTC := Energy2.integral_partialV_segment (a := p.1) (b := p.2) (u := p.1)
    S.solutionEps.2.1
    (S.solutionEps.2.2.2.1.of_le (by norm_num))
    (by simpa only [uIcc_of_le hpR.2.2.1] using hseg)
  have hz := (hdE.1 (p.1,p.1) (hseg p.1 ⟨le_rfl,hpR.2.2.1⟩)).2.mpr rfl
  rw [hz,sub_zero] at hFTC
  have H := intervalIntegral.integral_mono_on hpR.2.2.1 intervalIntegrable_const hI
    (fun t ht => (hout (p.1,t) (hseg t ht)).1)
  rw [intervalIntegral.integral_const,hFTC] at H
  simpa only [smul_eq_mul,mul_one_div] using H

end CriticalCollapse.Prio7
