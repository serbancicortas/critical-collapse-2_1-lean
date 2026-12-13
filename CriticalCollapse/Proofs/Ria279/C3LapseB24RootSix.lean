module

public import CriticalCollapse.Proofs.Ria279.C3PhiUniformScalarSix
public import CriticalCollapse.Proofs.Ria279.C3LapseB24SourceFive
public import CriticalCollapse.Proofs.Ria279.F2RootFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3LAPSE, B24 (RI-GAPS-B L330–346):
the literal weighted second outgoing wave-source bound under only source
H/U/P1, with the minimal-C3 RIB-C3PHI predecessor discharged. Its coefficient
is fixed before c,K,time and fields. This exports B24, not B25. -/
theorem ribC3lapse_B24_source6 (Λ C : ℝ) (hΛ : Λ < 0) (hC : 1 ≤ C) :
    ∃ Q > 0, ∀ (c K uIn : ℝ)
    (_hc : 3/4 ≤ c^2) (_hc1 : c^2 < 1) (_hK : 0 < K) (_huIn : uIn < 0)
    (_hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (_hP1 : K*|uIn|^(c^2+1) < 1)
    (_hunit : |uIn| ≤ 1)
    (Ω r φ : ℝ × ℝ → ℝ) (_hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (_hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (_hp : ∀ p ∈ (regionK (c^2) K uIn), |partialV (regionK (c^2) K uIn) r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (_hq : ∀ p ∈ (regionK (c^2) K uIn), |partialU (regionK (c^2) K uIn) r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (_hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (_hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (_hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2))
    , let D := regionK (c^2) K uIn
      ∀ p ∈ D, |partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) p| ≤
        Q*|p.1|^(c^2)*|p.2|^(-c^2-2) := by
  obtain ⟨Cphi,hCphi,Hphi⟩ := ribC3phi_scalar_source6 Λ C hΛ hC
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
  let QΩ := C*(Q20+(1+L)^2)
  let CB := 3*CN
  let C24 := CB*(1+T)+T+2*T*(1+CA)+2*CA+T*(1+Cphi)+Cphi+(|Λ|/2)*QΩ
  let Q0 := 1+|C24|
  refine ⟨Q0,add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg C24),?_⟩
  intro c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hp hq hrr hφ3 hΩ D
  have hThird := Hphi c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hp hq hrr hφ3 hΩ
  have H := ribC3lapse_B24_source_of_inputs5 hΛ hc hc1 hK hC huIn hsmall hP1 hunit
    hs hΓ hp hq hrr hφ3 hΩ hCphi.le hThird
  have hQle : C24 ≤ Q0 := (le_abs_self C24).trans (le_add_of_nonneg_left zero_le_one)
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  intro p hpD
  have hu : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hv : 0 < |p.2| := abs_pos.mpr (hD0 hpD).2.ne
  have hh := H p hpD
  change |partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) p| ≤
    C24*(|p.1|/|p.2|)^(c^2)/|p.2|^2 at hh
  calc
    _ ≤ C24*(|p.1|/|p.2|)^(c^2)/|p.2|^2 := hh
    _ = C24*(|p.1|^(c^2)*|p.2|^(-c^2-2)) := by rw [mul_div_assoc,ribC3lapse_weight hu hv]
    _ ≤ Q0*(|p.1|^(c^2)*|p.2|^(-c^2-2)) := mul_le_mul_of_nonneg_right hQle (by positivity)
    _ = _ := by ring

end CriticalCollapse.Ria279
