module

public import CriticalCollapse.Proofs.Ria279.C3PhiMinimalScalarOffSix
public import CriticalCollapse.Proofs.Ria279.C3PhiBackConversionSix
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

/-- Graph node RIB-C3PHI, B23b on the closed source domain
(RI-GAPS-B L306–325): the minimal-C3 scalar bound extends to Gamma
and every edge, conditional only on the verbatim RIB-F2 predecessor. -/
theorem ribC3phi_scalarThird_source_of_inputs6 {Λ c K C Fbound uIn : ℝ}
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
    let BScalar := 8*QC+3*AA+2*(4*J)*AA+T*C3B+T*(4*J)+T
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ∀ p ∈ D,
      |partialV D (partialV D (partialV D f)) p| ≤
        BScalar*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
  intro CG A B T L J CF CN CA CL Q19 Q20 CQl CSa CSb C3R C3B QΩ CU AA CS CH1 CH2 Q1 Q2 Q3 Q QC BScalar D f
  have Hoff := ribC3phi_scalarThird_off_source_of_inputs6 hΛ hc hc1 hK hC huIn hsmall hP1 hunit
    hs hΓ hp hq hrr hφ3 hΩ hFbound hF2
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hf3 : ContDiffOn ℝ 3 f D := hφ3.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0)
  have ha := contDiffOn_partialV (n := 0)
    (contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hf3 hs.2.1) hs.2.1) hs.2.1
  intro p hpD
  by_cases hdg : p.1 = p.2
  · have eq : p = (p.1,p.1) := Prod.ext rfl hdg.symm
    obtain ⟨b,h,htb,_hb,hh,htube⟩ := regionI_centreTube (sq_nonneg c) hK huIn hP1
      (show p.1 ∈ Ico uIn 0 from ⟨hpD.1,hpD.2.1⟩)
    have hseg (t : ℝ) (ht : t ∈ Icc p.1 (p.1+h)) : (p.1,t) ∈ D := by
      have hh0 : t-p.1 ∈ Icc (0:ℝ) h := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
      simpa using htube p.1 ⟨le_rfl,htb.le⟩ (t-p.1) hh0
    have hc0 : ContinuousOn (fun t => |partialV D (partialV D (partialV D f)) (p.1,t)|) (Icc p.1 (p.1+h)) :=
      ha.continuousOn.abs.comp (by fun_prop) hseg
    have hw : ContinuousOn (fun t => BScalar*|p.1|^(c^2+1)*|t|^(-c^2-2)) (Icc p.1 (p.1+h)) :=
      (continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl (abs_pos.mpr (hD0 (hseg t ht)).2.ne).ne')).const_mul _
    have hclosure : closure (Ioc p.1 (p.1+h)) = Icc p.1 (p.1+h) := closure_Ioc (by linarith only [hh])
    have hbnd (t : ℝ) (ht : t ∈ Ioc p.1 (p.1+h)) :
        |partialV D (partialV D (partialV D f)) (p.1,t)| ≤ BScalar*|p.1|^(c^2+1)*|t|^(-c^2-2) :=
      Hoff _ (hseg t ⟨ht.1.le,ht.2⟩) ht.1
    have hx : p.1 ∈ closure (Ioc p.1 (p.1+h)) := by rw [hclosure]; exact ⟨le_rfl,by linarith only [hh]⟩
    have hb := le_on_closure hbnd (by simpa only [hclosure] using hc0)
      (by simpa only [hclosure] using hw) hx
    rw [eq]
    exact hb
  · exact Hoff p hpD (lt_of_le_of_ne hpD.2.2.1 hdg)

end CriticalCollapse.Ria279
