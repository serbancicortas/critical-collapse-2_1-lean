module

public import CriticalCollapse.Proofs.Ria279.F2PointwiseFive
public import CriticalCollapse.Proofs.Ria279.F2ForcingIdentityFive
public import CriticalCollapse.Proofs.Ria279.F2BackgroundFive
public import CriticalCollapse.Proofs.Ria279.C3RootFive
public import CriticalCollapse.Proofs.Ria279.HigherCoefficientFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-F2, B22 away from Gamma (RI-GAPS-B L219–253):
the actual twice differentiated forcing has the source T2 weight,
with coefficient independent of c,K,uIn and the point. -/
theorem ribF2_offCentre_source5 {Λ c K C uIn : ℝ}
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
    (hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2)) :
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
    let CS := 4*J+2*C
    let CW := (|Λ|/2)*(CL+3*C/4)
    let CP2 := CS+CW
    let CQ2 := CS+C3B
    let QF := CP2+2*CP+4*C+CQ2+2*CQ
    let D := regionK (c^2) K uIn
    ∀ p ∈ D, p.1 < p.2 → |partialV D (partialV D (scalarForcing D r c)) p| ≤
      QF*(|p.1|/|p.2|)^(c^2)*|p.1|/|p.2|^2 := by
  intro CG A B T L J CF CN CA CL Q19 Q20 CQl CSa CSb C3R C3B CP CQ CS CW CP2 CQ2 QF D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCL : 0 ≤ CL := mul_nonneg hC0 (by linarith only [hL])
  have h4J : 0 ≤ 4*J := mul_nonneg (by norm_num) hJ
  have hC3B : 0 ≤ C3B := add_nonneg zero_le_one (abs_nonneg C3R)
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have R := c2phiL_radius_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have O := c2phiL_lapse_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have R3 := ribC3r_source5 hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hcl (q : ℝ × ℝ) (hqD : q ∈ D) : q ∈ closure (interior D) := by
    obtain ⟨a,b,hab,hqT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 q hqD
    exact (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hqT)
  intro p hpD hlt
  have hv := (hD0 hpD).2
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hVU : |p.2| ≤ |p.1| := by
    rw [abs_of_neg hpD.2.1,abs_of_neg hv]
    linarith only [hpD.2.2.1]
  let X := (|p.1|/|p.2|)^(c^2)
  let G := (|p.1| *|p.2|)^(-(1:ℝ)/2)
  have hX : 0 ≤ X := Real.rpow_nonneg (div_pos hU hV).le _
  have hG : 0 ≤ G := Real.rpow_nonneg (mul_pos hU hV).le _
  have hg := (E p hpD).1
  have hrp : 0 < r p := by linarith only [hg.2.2.2.2.1,hlt]
  have hRG : 0 < radius p := (garfExact_radius_sign (hD0 hpD)).2.1.mpr hlt
  have hRU : r p ≤ |p.1| := by
    rw [abs_of_neg hpD.2.1]
    linarith only [hg.2.2.2.2.2.1,hv,hpD.2.1]
  have hRGlo : 2*r p/3 ≤ radius p := hg.2.2.2.2.2.2.1
  have heX : (|p.1|/|p.2|)^(c^2+1) = X*|p.1|/|p.2| := by
    rw [Real.rpow_add_one (div_pos hU hV).ne']; ring
  have hrvv := (R p hpD).2
  change |partialV D (partialV D r) p| ≤ 4*J*r p*(|p.1|/|p.2|)^(c^2+1) at hrvv
  rw [heX] at hrvv
  have hrvv' : |partialV D (partialV D r) p| ≤ 4*J*r p*X*|p.1|/|p.2| := by
    convert hrvv using 1; ring
  have hrvvv := R3 p hpD
  change |partialV D (partialV D (partialV D r)) p| ≤ C3R*|p.1|^(c^2+2)*|p.2|^(-c^2-2) at hrvvv
  have hrvvv' := regionI_higherCoefficient_enlarge
    (Real.rpow_nonneg (abs_nonneg p.1) _) (Real.rpow_nonneg (abs_nonneg p.2) _) hrvvv
  have hweight : |p.1|^(c^2+2)*|p.2|^(-c^2-2) = X*(|p.1|/|p.2|)^2 := by
    dsimp only [X]
    calc
      _ = (|p.1|/|p.2|)^(c^2+2) := by
        rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv,← Real.rpow_neg hV.le,
          show -(c^2+2) = -c^2-2 by ring]
      _ = _ := by rw [Real.rpow_add (div_pos hU hV),Real.rpow_two]
  have hrvvv'' : |partialV D (partialV D (partialV D r)) p| ≤ C3B*X*(|p.1|/|p.2|)^2 := by
    calc
      _ ≤ C3B*|p.1|^(c^2+2)*|p.2|^(-c^2-2) := hrvvv'
      _ = _ := by rw [mul_assoc,hweight]; ring
  have hΩabs : |Ω p| ≤ C*X := by
    rw [abs_of_pos (hs.2.2.2.2.2.1 p hpD)]
    exact hΩ p hpD
  have hΩv := (O p hpD).2
  change |partialV D Ω p| ≤ CL*|p.1|^(c^2)*|p.2|^(-c^2-1) at hΩv
  have hΩv' : |partialV D Ω p| ≤ CL*X/|p.2| := by
    rw [mul_assoc,c2phiMain_T_weight hU hV] at hΩv
    convert hΩv using 1; ring
  have heCoeff := c2phiMain_coefficientDerivatives hs.2.1 hs.2.2.2.1 hpD hRG.ne' (hcl p hpD)
  have eWave : partialU D (partialV D r) p = (Λ/2)*Ω p*r p := by
    linear_combination (hs.2.2.2.2.2.2 p hpD).2.1/2
  rw [eWave] at heCoeff
  have heCoeff2 := ribF2_coefficient_second hs hcl hpD hRG.ne'
  have bg := ribF2_backgroundJets hs.2.1 hD0 hcl
    (show |c| ≤ 1 from abs_le.mpr ⟨by nlinarith only [hc1,sq_nonneg c],by nlinarith only [hc1,sq_nonneg c]⟩) hpD
  have bw := c2phiMain_backgroundWeights (d := c^2) hV hVU (by linarith only [hc])
  exact ribF2_pointwise_of_inputs5 hrp hRG hRGlo hU hV hVU hRU hX hG hC0 h4J hCL hC3B
    bw.1 bw.2.1 (hrr p hpD) (hp p hpD) (hq p hpD) hΩabs hΩv'
    (by rw [abs_of_nonneg (by linarith only [hg.1])]; exact hg.2.1)
    hrvv' hrvvv'' rfl rfl heCoeff.1 heCoeff.2 heCoeff2.1 heCoeff2.2
    bg.1 bg.2.1 bg.2.2.1 bg.2.2.2.1 bg.2.2.2.2.1 bg.2.2.2.2.2
    (ribF2_forcing_second hs hD0 hpD hRG.ne')

end CriticalCollapse.Ria279
