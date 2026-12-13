module

public import CriticalCollapse.Proofs.Ria279.C2TransportSource
public import CriticalCollapse.Proofs.Ria279.C2SecondTransport

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node C2PHI-MAIN, C2a/C2b (C2PHI-I L370–426): the outgoing
second scalar estimate under H/U/P1 alone. It is proved by
transport of sqrt(r)*d_v^2 f; Gamma is handled by the scalar two-jet. -/
theorem c2phiMain_scalarSecondA_source {Λ c K C uIn : ℝ}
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
    ∀ p ∈ D,
      |partialV D (partialV D f) p| ≤ 2*CN*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) := by
  intro CG A B T L J CF CN D f
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have hCN2 : 0 ≤ CN/2 := div_nonneg hCN (by norm_num)
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have Htrans := c2phiMain_secondTransport_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hf3 : ContDiffOn ℝ 3 f D := hφ3.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0)
  have hpos (q : ℝ × ℝ) (hqD : q ∈ D) (hlt : q.1 < q.2) : 0 < r q :=
    lt_of_le_of_ne (hdata.1 q hqD).1 (fun he => hlt.ne ((hdata.1 q hqD).2.mp he.symm))
  intro p hpD
  by_cases hdg : p.1 = p.2
  · have eq : p = (p.1,p.1) := Prod.ext rfl hdg.symm
    have hz := (regionI_scalarJets_of_p1 hK huIn hP1 hs hdata).1 p.1 (eq ▸ hpD)
    have hvv : partialV D (partialV D f) p = 0 := by rw [eq]; exact hz.2.2.2
    rw [hvv,abs_zero]
    have hr := (hdata.1 p hpD).1
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCN) hr)
      (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hlt := lt_of_le_of_ne hpD.2.2.1 hdg
  have hv := (hD0 hpD).2
  have hR := hpos p hpD hlt
  have htri := riaEs_region_triangle (sq_nonneg c) hK hpD
  have hseg (s : ℝ) (ht : s ∈ Icc p.1 p.2) : (s,p.2) ∈ D := htri ⟨ht.1,ht.2,le_rfl⟩
  have hz := riaIe_source_centre hlt hs hdata hD0 htri
  have hm := improveA3_radius_monotonicity hs hΛ.le hlt htri
    (fun q hqT => (hdata.1 q (htri hqT)).1)
    (fun t ht => ⟨(hz t ht).1,(hz t ht).2.1,(hz t ht).2.2.1⟩)
  have hbound (s : ℝ) (ht : s ∈ Ioo p.1 p.2) :
      |partialU D (fun q => Real.sqrt (r q)*partialV D (partialV D f) q) (s,p.2)| ≤
        (CN/2)*Real.sqrt (r p)*(|p.1|^(c^2)*|p.2|^(-c^2-1)) := by
    have hqD := hseg s ⟨ht.1.le,ht.2.le⟩
    have hh := Htrans (s,p.2) hqD ht.2
    change |partialU D (fun q => Real.sqrt (r q)*partialV D (partialV D f) q) (s,p.2)| ≤
      (CN/2)*Real.sqrt (r (s,p.2))*(|s|^(c^2)*|p.2|^(-c^2-1)) at hh
    have htmono : |s|^(c^2)*|p.2|^(-c^2-1) ≤ |p.1|^(c^2)*|p.2|^(-c^2-1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.rpow_le_rpow (abs_nonneg _) _ (sq_nonneg c)
      rw [abs_of_neg (ht.2.trans hv),abs_of_neg hpD.2.1]
      linarith only [ht.1]
    have hsmono : Real.sqrt (r (s,p.2)) ≤ Real.sqrt (r p) :=
      Real.sqrt_le_sqrt (hm.2.1 (s,p.2) ⟨ht.1.le,ht.2.le,le_rfl⟩)
    apply hh.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsmono hCN2) htmono
      (by positivity) (mul_nonneg hCN2 (Real.sqrt_nonneg _))
  have hgap : p.2-p.1 ≤ 4*r p := by linarith only [(E p hpD).1.2.2.2.2.1]
  have hh := c2phiMain_second_of_transport (D := D) (r := r) (f := f)
    (u := p.1) (v := p.2) (R := r p) (T := |p.1|^(c^2)*|p.2|^(-c^2-1)) (H := CN/2) hs.2.1 hs.2.2.2.1 hf3 hlt.le
    (show 0 ≤ |p.1|^(c^2)*|p.2|^(-c^2-1) by positivity)
    hCN2 hR hseg rfl (hz p.2 ⟨hlt.le,le_rfl⟩).1
    (fun s ht => hpos _ (hseg s ⟨ht.1.le,ht.2.le⟩) ht.2) hgap hbound
  convert hh using 1
  ring

end CriticalCollapse.Ria279
