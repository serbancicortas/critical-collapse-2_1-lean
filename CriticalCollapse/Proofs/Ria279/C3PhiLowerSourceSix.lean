module

public import CriticalCollapse.Proofs.Ria279.C2SecondSource
public import CriticalCollapse.Proofs.Ria279.C2ForcingVRoot
public import CriticalCollapse.Proofs.Ria279.LapseCrudeSource
public import CriticalCollapse.Proofs.Ria279.F2FinalWeightsFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3PHI, lower P-G2 source inputs (RI-GAPS-B
L276–303): the actual scalar minima, first forcing bound and crude
lapse jets in normalized source weights, with C(|Lambda|,C0). -/
theorem ribC3phi_lowerSource6 {Λ c K C uIn : ℝ}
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
    let QΩ := C*(Q20+(1+L)^2)
    let AA := T+CA
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ∀ p ∈ D,
      let X := (|p.1|/|p.2|)^(c^2)
      let Z := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
      |partialV D (scalarForcing D r c) p| ≤ CF*r p*X/|p.2| ∧
      |f p| ≤ T*(r p)^3*Z ∧ |f p| ≤ T*(r p)^2*Z*|p.2| ∧
      |partialV D f p| ≤ AA*(r p)^2*Z ∧
      |partialV D (partialV D f) p| ≤ AA*r p*X/|p.2| ∧
      |partialV D Ω p| ≤ CL*X/|p.2| ∧
      |partialV D (partialV D Ω) p| ≤ QΩ*X/|p.2|^2 := by
  intro CG A B T L J CF CN CA CL Q19 Q20 QΩ AA D f
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp only [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hCF : 0 ≤ CF := by dsimp only [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp only [CN]; positivity
  have hCA : 0 ≤ CA := by dsimp only [CA]; positivity
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have S2 := c2phiMain_scalarSecond_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have O := c2phiL_lapse_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have O2 := ribLapse2_crudeLapse_source hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ
  have F1 := c2phiMain_forcingV_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  intro p hpD X Z
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr ((regionK_subset_D0 hK) hpD).2.ne
  have hr0 : 0 ≤ r p := by linarith only [(E p hpD).1.2.2.2.2.1,hpD.2.2.1]
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hTw := c2phiMain_T_weight (d := c^2) hU hV
  have hFv : |partialV D (scalarForcing D r c) p| ≤ CF*r p*X/|p.2| := by
    have hh := F1 p hpD
    change |partialV D (scalarForcing D r c) p| ≤ CF*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) at hh
    rw [mul_assoc,hTw] at hh
    convert hh using 1; ring
  have hf0 := (E p hpD).2.2.2.1
  have hf1 : |f p| ≤ T*(r p)^3*Z :=
    (hf0.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hT)).trans_eq (by ring)
  have hf2 : |f p| ≤ T*(r p)^2*Z*|p.2| :=
    (hf0.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hT)).trans_eq (by ring)
  have hfv : |partialV D f p| ≤ AA*(r p)^2*Z := by
    have hh := (E p hpD).2.2.2.2.2.1
    change |partialV D f p| ≤ T*(r p)^2*Z at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCA) (sq_nonneg (r p))) hZ)
  have hfvv : |partialV D (partialV D f) p| ≤ AA*r p*X/|p.2| := by
    have hh := (S2 p hpD).1
    change |partialV D (partialV D f) p| ≤ CA*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) at hh
    rw [mul_assoc,hTw] at hh
    change |partialV D (partialV D f) p| ≤ CA*r p*(X/|p.2|) at hh
    calc
      _ ≤ CA*r p*(X/|p.2|) := hh
      _ ≤ AA*r p*(X/|p.2|) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hT) hr0) (by positivity)
      _ = _ := by ring
  have hOv : |partialV D Ω p| ≤ CL*X/|p.2| := by
    have hh := (O p hpD).2
    change |partialV D Ω p| ≤ CL*|p.1|^(c^2)*|p.2|^(-c^2-1) at hh
    rw [mul_assoc,hTw] at hh
    convert hh using 1; ring
  have hOvv : |partialV D (partialV D Ω) p| ≤ QΩ*X/|p.2|^2 := by
    have hh := (O2 p hpD).2
    change |partialV D (partialV D Ω) p| ≤ QΩ*|p.1|^(c^2)*|p.2|^(-c^2-2) at hh
    have he : |p.1|^(c^2)*|p.2|^(-c^2-2) = X/|p.2|^2 := by
      rw [show -c^2-2 = (-c^2-1)-1 by ring,Real.rpow_sub_one hV.ne']
      calc
        _ = (|p.1|^(c^2)*|p.2|^(-c^2-1))/|p.2| := by ring
        _ = _ := by rw [hTw]; dsimp only [X]; ring
    rw [mul_assoc,he] at hh
    convert hh using 1; ring
  exact ⟨hFv,hf1,hf2,hfv,hfvv,hOv,hOvv⟩

end CriticalCollapse.Ria279
