module

public import CriticalCollapse.Proofs.Ria279.C2Numerator
public import CriticalCollapse.Proofs.Ria279.C2SecondTransport

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node C2PHI-MAIN, source T weight (C2PHI-I L45–46):
the product power form equals X^d/|v|. -/
theorem c2phiMain_T_weight {U V d : ℝ} (hU : 0 < U) (hV : 0 < V) :
    U^d*V^(-d-1) = (U/V)^d/V := by
  rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv (U^d) (V^d),← Real.rpow_neg hV.le,
    div_eq_mul_inv _ V,← Real.rpow_neg_one V,mul_assoc,← Real.rpow_add hV]
  congr 1

/-- Graph node C2PHI-MAIN, C2a/C2b (C2PHI-I L370–426): the outgoing
second scalar estimate under H/U/P1 alone. It is proved by
transport of sqrt(r)*d_v^2 f; Gamma is handled by the scalar two-jet. -/
theorem c2phiMain_secondTransport_source {Λ c K C uIn : ℝ}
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
      |partialU D (fun q => Real.sqrt (r q)*partialV D (partialV D f) q) p| ≤
        (CN/2)*Real.sqrt (r p)*(|p.1|^(c^2)*|p.2|^(-c^2-1)) := by
  intro CG A B T L J CF CN D f
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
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
  intro p hpD hlt
  have hR := hpos p hpD hlt
  have hS : 0 < Real.sqrt (r p) := Real.sqrt_pos.mpr hR
  have hd := c2phiMain_secondTransport hs.2.1 hs.2.2.2.1 hf3 he hpD (hcl p hpD) hR
    (hreg.1.differentiableOn (by norm_num) p hpD)
  change partialU D (fun q => Real.sqrt (r q)*partialV D (partialV D f) q) p = N p/(2*Real.sqrt (r p)) at hd
  rw [hd,abs_div,abs_of_pos (by positivity : 0 < 2*Real.sqrt (r p))]
  calc
    _ ≤ (CN*r p*(|p.1|^(c^2)*|p.2|^(-c^2-1)))/(2*Real.sqrt (r p)) :=
      div_le_div_of_nonneg_right (hnum p hpD) (by positivity)
    _ = _ := by
      have heR : r p/(2*Real.sqrt (r p)) = Real.sqrt (r p)/2 := by
        apply (div_eq_iff (by positivity : 2*Real.sqrt (r p) ≠ 0)).2
        nlinarith only [Real.sq_sqrt hR.le]
      calc
        _ = (CN*(|p.1|^(c^2)*|p.2|^(-c^2-1)))*(r p/(2*Real.sqrt (r p))) := by ring
        _ = _ := by rw [heR]; ring

end CriticalCollapse.Ria279
