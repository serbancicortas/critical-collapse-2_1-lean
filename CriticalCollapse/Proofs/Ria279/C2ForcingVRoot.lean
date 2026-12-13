module

public import CriticalCollapse.Proofs.Ria279.C2ForcingV
public import CriticalCollapse.Proofs.Ria279.C2ForcingRegularity
public import CriticalCollapse.Proofs.Ria279.C2Commute

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node C2PHI-MAIN, E5 (C2PHI-I L299–334): the actual
forcing derivative on all Region I, including Gamma. Its centre value
is proved from the global C1 wave-expression extension and the scalar
two-jet, with no differentiability or derivative-bound premise added. -/
theorem c2phiMain_forcingV_source {Λ c K C uIn : ℝ}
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
    let CP := 2*C+(|Λ|/2)*C
    let CQ := 2*C+4*J
    let D := regionK (c^2) K uIn
    ∀ p ∈ D,
      |partialV D (scalarForcing D r c) p| ≤
        (CP+CQ+4*C)*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) := by
  intro CG A B T L J CP CQ D
  have H := c2phiMain_forcingV_offCentre hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hreg := c2phiMain_forcingRegularity_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  let f := fun q => φ q-phi c q
  have hf3 : ContDiffOn ℝ 3 f D := hφ3.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0)
  have he : EqOn (fun q => 2*r q*partialU D (partialV D f) q)
      (fun q => scalarForcing D r c q-partialU D r q*partialV D f q-partialV D r q*partialU D f q) D := by
    intro q hqD
    have hh := hreg.2 hqD
    dsimp only at hh ⊢
    linarith only [hh]
  obtain ⟨hjets,hUV⟩ := regionI_scalarJets_of_p1 hK huIn hP1 hs hdata
  intro p hpD
  by_cases hdg : p.1 = p.2
  · have eq : p = (p.1,p.1) := Prod.ext rfl hdg.symm
    have ht : (p.1,p.1) ∈ D := eq ▸ hpD
    have hr0 : r p = 0 := (hdata.1 p hpD).2.mpr hdg
    have ha : partialU D f p = 0 := by rw [eq]; exact (hjets p.1 ht).1
    have hb : partialV D f p = 0 := by rw [eq]; exact (hjets p.1 ht).2.1
    have huv : partialU D (partialV D f) p = 0 := by rw [eq]; exact hUV p.1 ht
    have hvv : partialV D (partialV D f) p = 0 := by rw [eq]; exact (hjets p.1 ht).2.2.2
    obtain ⟨a,b,hab,hpT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 p hpD
    have hcl : p ∈ closure (interior D) :=
      (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hpT)
    have hcmt := c2phiMain_commutedWave hs.2.1 hs.2.2.2.1 hf3 he hpD hcl
      (hreg.1.differentiableOn (by norm_num) p hpD)
    rw [hr0,ha,hb,huv,hvv] at hcmt
    have hF0 : partialV D (scalarForcing D r c) p = 0 := by linarith only [hcmt]
    rw [hF0,hr0,abs_zero,mul_zero,zero_mul,zero_mul]
  · exact H p hpD (lt_of_le_of_ne hpD.2.2.1 hdg)

end CriticalCollapse.Ria279
