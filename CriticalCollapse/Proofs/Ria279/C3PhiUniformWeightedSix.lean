module

public import CriticalCollapse.Proofs.Ria279.C3PhiSourceSix
public import CriticalCollapse.Proofs.Ria279.F2RootFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3PHI, Lemma P-G2 (RI-GAPS-B L276–303):
the weighted-source bound with its coefficient fixed before c,K,time
and fields. The already proved RIB-F2 predecessor is discharged here. -/
theorem ribC3phi_PG2_source6 (Λ C : ℝ) (hΛ : Λ < 0) (hC : 1 ≤ C) :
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
      let f := fun q => φ q-phi c q
      ∀ p ∈ D, p.1 < p.2 →
        |partialV D (partialV D (partialU D (partialV D
          (fun q => Real.sqrt (r q)*f q)))) p| ≤
          Q*(|p.1|/|p.2|)^(c^2)*|p.1|/(Real.sqrt (r p)*|p.2|^2) := by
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
  let CP := 2*C+(|Λ|/2)*C
  let CQ := 2*C+4*J
  let CSF := 4*J+2*C
  let CW := (|Λ|/2)*(CL+3*C/4)
  let CP2 := CSF+CW
  let CQ2 := CSF+C3B
  let QF := CP2+2*CP+4*C+CQ2+2*CQ
  let Fbound := 1+|QF|+|CF/2|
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
  let Q0 := 1+|Q|
  refine ⟨Q0,add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg Q),?_⟩
  intro c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hp hq hrr hφ3 hΩ D f
  have hFbound : 0 ≤ Fbound := add_nonneg (add_nonneg zero_le_one (abs_nonneg QF)) (abs_nonneg (CF/2))
  have hF2 := ribF2_source5 hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ
  change ∀ p ∈ D, |partialV D (partialV D (scalarForcing D r c)) p| ≤
    Fbound*|p.1|^(c^2+1)*|p.2|^(-c^2-2) at hF2
  have H := ribC3phi_weightedSource_of_inputs6 hΛ hc hc1 hK hC huIn hsmall hP1 hunit
    hs hΓ hp hq hrr hφ3 hΩ hFbound hF2
  have hQle : Q ≤ Q0 := (le_abs_self Q).trans (le_add_of_nonneg_left zero_le_one)
  intro p hpD hlt
  have hh := H p hpD hlt
  change |partialV D (partialV D (partialU D (partialV D
    (fun q => Real.sqrt (r q)*f q)))) p| ≤
    Q*(|p.1|/|p.2|)^(c^2)*|p.1|/(Real.sqrt (r p)*|p.2|^2) at hh
  exact hh.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQle
      (Real.rpow_nonneg (by positivity) _)) (abs_nonneg p.1)) (by positivity))

end CriticalCollapse.Ria279
