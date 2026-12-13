module

public import CriticalCollapse.Proofs.Ria279.C2SecondA
public import CriticalCollapse.Proofs.Ria279.C2SecondTransport

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node C2PHI-MAIN, C2a/C2b (C2PHI-I L370–426): both
second scalar estimates under H/U/P1 alone. The first is proved by
transport of sqrt(r)*d_v^2 f; the second is extended to Gamma by
within-domain continuity along the P1 outgoing centre tube. -/
theorem c2phiMain_scalarThird_offCentre {Λ c K C uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (hp : ∀ p ∈ (regionK (c^2) K uIn), |partialV (regionK (c^2) K uIn) r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ (regionK (c^2) K uIn), |partialU (regionK (c^2) K uIn) r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2)) :
    let CG := 7*C+8*|Λ| *C^2
    let A := 4*CG+16*C
    let B := 4*CG+2*A
    let T := 1+32*C+4*A+A+B+(4*C+(3/2)*A)
    let L := (4/3)*T+4*T+4*T^2+2*|Λ| *C
    let J := (|Λ|/2)*(C*(1+L)+3*C/4)
    let CF := (2*C+(|Λ|/2)*C)+(2*C+4*J)+4*C
    let CN := CF+3*T+((|Λ|/2)*C)*T+(4*J)*T
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ∀ p ∈ D, p.1 < p.2 →
      |partialU D (partialV D (partialV D f)) p| ≤ 3*CN*|p.1|^(c^2)*|p.2|^(-c^2-1) := by
  intro CG A B T L J CF CN D f
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have HN := c2phiMain_numerator_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hreg := c2phiMain_forcingRegularity_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hf3 : ContDiffOn ℝ 3 f D := hφ3.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0)
  let N := fun q => partialV D (scalarForcing D r c) q-
    3*partialV D r q*partialU D (partialV D f) q-
    partialU D (partialV D r) q*partialV D f q-
    partialV D (partialV D r) q*partialU D f q
  have he : EqOn (fun q => 2*r q*partialU D (partialV D f) q)
      (fun q => scalarForcing D r c q-partialU D r q*partialV D f q-partialV D r q*partialU D f q) D := by
    intro q hqD
    have hh := hreg.2 hqD
    dsimp only at hh ⊢
    linarith only [hh]
  have hcl (q : ℝ × ℝ) (hqD : q ∈ D) : q ∈ closure (interior D) := by
    obtain ⟨a,b,hab,hqT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 q hqD
    exact (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hqT)
  have hnum (q : ℝ × ℝ) (hqD : q ∈ D) :
      |N q| ≤ CN*r q*(|q.1|^(c^2)*|q.2|^(-c^2-1)) := by
    have hh := HN q hqD
    change |N q| ≤ CN*r q*|q.1|^(c^2)*|q.2|^(-c^2-1) at hh
    nlinarith only [hh]
  have hpos (q : ℝ × ℝ) (hqD : q ∈ D) (hlt : q.1 < q.2) : 0 < r q :=
    lt_of_le_of_ne (hdata.1 q hqD).1 (fun he => hlt.ne ((hdata.1 q hqD).2.mp he.symm))
  have HA := c2phiMain_scalarSecondA_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hsecond (q : ℝ × ℝ) (hqD : q ∈ D) :
      |partialV D (partialV D f) q| ≤ 2*CN*r q*(|q.1|^(c^2)*|q.2|^(-c^2-1)) := by
    have hh := HA q hqD
    change |partialV D (partialV D f) q| ≤ 2*CN*r q*|q.1|^(c^2)*|q.2|^(-c^2-1) at hh
    nlinarith only [hh]
  have hthird (p : ℝ × ℝ) (hpD : p ∈ D) (hlt : p.1 < p.2) :
      |partialU D (partialV D (partialV D f)) p| ≤ 3*CN*(|p.1|^(c^2)*|p.2|^(-c^2-1)) := by
    have hgeo := (E p hpD).1
    have hru : |partialU D r p| ≤ 3/4 := abs_le.mpr
      ⟨by linarith only [hgeo.2.2.2.1],by linarith only [hgeo.2.2.1]⟩
    have hcmt := c2phiMain_commutedWave hs.2.1 hs.2.2.2.1 hf3 he hpD (hcl p hpD)
      (hreg.1.differentiableOn (by norm_num) p hpD)
    have heq : 2*r p*partialU D (partialV D (partialV D f)) p =
        N p-partialU D r p*partialV D (partialV D f) p := by
      dsimp only [N]
      linarith only [hcmt]
    have hh := c2phiMain_third_of_second (hpos p hpD hlt)
      (show 0 ≤ |p.1|^(c^2)*|p.2|^(-c^2-1) by positivity) hCN
      (show 0 ≤ 2*CN from mul_nonneg (by norm_num) hCN) hru (hnum p hpD) (hsecond p hpD) heq
    nlinarith only [hh]
  intro p hpD hlt
  have hh := hthird p hpD hlt
  nlinarith only [hh]

end CriticalCollapse.Ria279
