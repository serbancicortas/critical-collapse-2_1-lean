module

public import CriticalCollapse.Proofs.Ria279.C2ThirdOff
public import CriticalCollapse.Proofs.Ria279.C2SecondTransport

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node C2PHI-MAIN, C2a/C2b (C2PHI-I L370–426): both
second scalar estimates under H/U/P1 alone. The first is proved by
transport of sqrt(r)*d_v^2 f; the second is extended to Gamma by
within-domain continuity along the P1 outgoing centre tube. -/
theorem c2phiMain_scalarSecond_source {Λ c K C uIn : ℝ}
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
      |partialV D (partialV D f) p| ≤ 2*CN*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
      |partialU D (partialV D (partialV D f)) p| ≤ 3*CN*|p.1|^(c^2)*|p.2|^(-c^2-1) := by
  intro CG A B T L J CF CN D f
  have HA := c2phiMain_scalarSecondA_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have HB := c2phiMain_scalarThird_offCentre hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hf3 : ContDiffOn ℝ 3 f D := hφ3.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0)
  have hthird (q : ℝ × ℝ) (hqD : q ∈ D) (hlt : q.1 < q.2) :
      |partialU D (partialV D (partialV D f)) q| ≤ 3*CN*(|q.1|^(c^2)*|q.2|^(-c^2-1)) := by
    have hh := HB q hqD hlt
    change |partialU D (partialV D (partialV D f)) q| ≤ 3*CN*|q.1|^(c^2)*|q.2|^(-c^2-1) at hh
    nlinarith only [hh]
  intro p hpD
  refine ⟨HA p hpD,?_⟩
  by_cases hdg : p.1 = p.2
  · have eq : p = (p.1,p.1) := Prod.ext rfl hdg.symm
    obtain ⟨b,h,htb,_hb,hh,htube⟩ := regionI_centreTube (sq_nonneg c) hK huIn hP1
      (show p.1 ∈ Ico uIn 0 from ⟨hpD.1,hpD.2.1⟩)
    have hseg (t : ℝ) (ht : t ∈ Icc p.1 (p.1+h)) : (p.1,t) ∈ D := by
      have hh0 : t-p.1 ∈ Icc (0:ℝ) h := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
      simpa using htube p.1 ⟨le_rfl,htb.le⟩ (t-p.1) hh0
    have hfv2 := contDiffOn_partialV (n := 2) hf3 hs.2.1
    have hfvv1 := contDiffOn_partialV (n := 1) hfv2 hs.2.1
    have hfu0 := contDiffOn_partialU (n := 0) hfvv1 hs.2.1
    have hc : ContinuousOn (fun t => |partialU D (partialV D (partialV D f)) (p.1,t)|) (Icc p.1 (p.1+h)) :=
      hfu0.continuousOn.abs.comp (by fun_prop) hseg
    have hw : ContinuousOn (fun t => 3*CN*|p.1|^(c^2)*|t|^(-c^2-1)) (Icc p.1 (p.1+h)) :=
      (continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl
        (abs_pos.mpr (hD0 (hseg t ht)).2.ne).ne')).const_mul _
    have hclosure : closure (Ioc p.1 (p.1+h)) = Icc p.1 (p.1+h) := closure_Ioc (by linarith only [hh])
    have hbnd (t : ℝ) (ht : t ∈ Ioc p.1 (p.1+h)) :
        |partialU D (partialV D (partialV D f)) (p.1,t)| ≤ 3*CN*|p.1|^(c^2)*|t|^(-c^2-1) := by
      have hb := hthird _ (hseg t ⟨ht.1.le,ht.2⟩) ht.1
      nlinarith only [hb]
    have hx : p.1 ∈ closure (Ioc p.1 (p.1+h)) := by rw [hclosure]; exact ⟨le_rfl,by linarith only [hh]⟩
    have hb := le_on_closure hbnd (by simpa only [hclosure] using hc)
      (by simpa only [hclosure] using hw) hx
    rw [eq]
    exact hb
  · have hh := hthird p hpD (lt_of_le_of_ne hpD.2.2.1 hdg)
    nlinarith only [hh]

end CriticalCollapse.Ria279
