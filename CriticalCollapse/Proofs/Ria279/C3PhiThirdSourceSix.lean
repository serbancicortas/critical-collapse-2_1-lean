module

public import CriticalCollapse.Proofs.Ria279.C3PhiSourceSix
public import CriticalCollapse.Proofs.Ria279.C3PhiBoundarySourceSix
public import CriticalCollapse.Proofs.Ria279.C3PhiSourceContinuousSix
public import CriticalCollapse.Proofs.Ria279.C3PhiSourceRectangleSix
public import CriticalCollapse.Proofs.Ria279.C3PhiTriangleSix
public import CriticalCollapse.Proofs.Ria279.C3PhiLowerSourceSix
public import CriticalCollapse.Proofs.Ria279.LapseCrudeSource
public import CriticalCollapse.Proofs.Ria279.C3PhiRadiusSourceSix
public import CriticalCollapse.Proofs.Ria279.C2SecondSource
public import CriticalCollapse.Proofs.Ria279.F2FinalWeightsFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3PHI, B23b integration (RI-GAPS-B L306–321):
the source H contract gives the weighted third-jet bound with no C4
regularity premise, conditional only on the RIB-F2 predecessor bound. -/
theorem ribC3phi_weightedThird_source_of_inputs6 {Λ c K C Fbound uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    (hunit : |uIn| ≤ 1)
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
    (hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2))
    (hFbound : 0 ≤ Fbound)
    (hF2 : ∀ p ∈ regionK (c^2) K uIn,
      |partialV (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn)
        (scalarForcing (regionK (c^2) K uIn) r c)) p| ≤
        Fbound*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) :
    let CG := 7*C+8*|Λ| *C^2
    let A := 4*CG+16*C
    let B := 4*CG+2*A
    let T := 1+32*C+4*A+A+B+(4*C+(3/2)*A)
    let L := (4/3)*T+4*T+4*T^2+2*|Λ| *C
    let J := (|Λ|/2)*(C*(1+L)+3*C/4)
    let CF := (2*C+(|Λ|/2)*C)+(2*C+4*J)+4*C
    let CN := CF+3*T+((|Λ|/2)*C)*T+(4*J)*T
    let CA := 2*CN
    let CL := C*(1+L)
    let Q19 := T*(1+T)+T+T*(1+CA)+CA+(|Λ|/2)*CL
    let Q20 := 1+|Λ|/2+4*Q19
    let CQl := 4*J*(1+L)+C*Q20+(|Λ|/2+4*Q19)/2
    let CSa := C*(1+T)^2+T+T^2/2
    let CSb := C*(1+T)*(1+CA)+2*T*(1+CA)+2*CA
    let C3R := CSa+2*CSb+CQl
    let C3B := 1+|C3R|
    let QΩ := C*(Q20+(1+L)^2)
    let CU := (|Λ|/2)*C
    let AA := T+CA
    let CS := 4*J+1
    let CH1 := CU+4*J+2
    let CH2 := 6*(4*J)+2*CU*(4*J)+C3B+3*CU+4
    let Q1 := Fbound+CF+4*C+(4*C)*(4*J)
    let Q2 := 3*AA*C+2*AA*CL+2*T*CS*C+2*T*CL+T*QΩ
    let Q3 := AA+4*AA*CH1+2*T*CH2
    let Q := Q1+(|Λ|/4)*Q2+Q3
    let QC := 1+|Q|
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ∀ p ∈ D, p.1 < p.2 →
      |partialV D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
        (8*QC)*Real.sqrt (r p)*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
  intro CG A B T L J CF CN CA CL Q19 Q20 CQl CSa CSb C3R C3B QΩ CU AA CS CH1 CH2 Q1 Q2 Q3 Q QC D f
  have hQC : 0 ≤ QC := add_nonneg zero_le_one (abs_nonneg Q)
  have hQle : Q ≤ QC := (le_abs_self Q).trans (le_add_of_nonneg_left zero_le_one)
  have HP := ribC3phi_weightedSource_of_inputs6 hΛ hc hc1 hK hC huIn hsmall hP1 hunit
    hs hΓ hp hq hrr hφ3 hΩ hFbound hF2
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have HCONT := ribC3phi_boundary_source6 hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hpos (q : ℝ × ℝ) (hqD : q ∈ D) (hlt : q.1 < q.2) : 0 < r q :=
    lt_of_le_of_ne (hdata.1 q hqD).1 (fun he => hlt.ne ((hdata.1 q hqD).2.mp he.symm))
  have hcl (q : ℝ × ℝ) (hqD : q ∈ D) : q ∈ closure (interior D) := by
    obtain ⟨a,b,hab,hqT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 q hqD
    exact (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hqT)
  let G := partialV D (partialV D (partialU D (partialV D (fun q => Real.sqrt (r q)*f q))))
  have hGc := ribC3phi_waveSecond_continuous_off6 (c := c) hs hD0 hpos
  intro p hpD hlt
  have htri : centreTriangle p.1 p.2 ⊆ D := riaEs_region_triangle (sq_nonneg c) hK hpD
  have hc := HCONT p.1 p.2 hlt htri
  apply ribC3phi_triangle_weightedThird6 hlt (hD0 hpD).2 (sq_nonneg c) hQC hc.1
    (hGc.mono (fun q hqT => ⟨htri hqT.1,hqT.2⟩)) (hs.2.2.2.1.continuousOn.mono htri)
    (fun q hqT => (E q (htri hqT)).1.2.2.2.2.1)
    (fun t ht => hc.2 (t,t) ⟨ht.1,le_rfl,ht.2⟩ (hΓ t (htri ⟨ht.1,le_rfl,ht.2⟩)).1)
  · intro q hqT hltq
    have hqD := htri hqT
    have hU : 0 < |q.1| := abs_pos.mpr hqD.2.1.ne
    have hV : 0 < |q.2| := abs_pos.mpr (hD0 hqD).2.ne
    have hS : 0 < Real.sqrt (r q) := Real.sqrt_pos.mpr (hpos q hqD hltq)
    have hh := HP q hqD hltq
    change |G q| ≤ Q*(|q.1|/|q.2|)^(c^2)*|q.1|/(Real.sqrt (r q)*|q.2|^2) at hh
    have he := ribF2_finalWeight (d := c^2) hU hV
    calc
      _ ≤ Q*(|q.1|/|q.2|)^(c^2)*|q.1|/(Real.sqrt (r q)*|q.2|^2) := hh
      _ = (Q/Real.sqrt (r q))*(|q.1|^(c^2+1)*|q.2|^(-c^2-2)) := by rw [← he]; ring
      _ ≤ (QC/Real.sqrt (r q))*(|q.1|^(c^2+1)*|q.2|^(-c^2-2)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hQle hS.le) (by positivity)
  · intro a b l h t hab hbl hlt hth hrect
    exact ribC3phi_source_rectangle6 hs hD0 hφ3 hcl hpos hab hbl hlt hth (hrect.trans htri)

end CriticalCollapse.Ria279
