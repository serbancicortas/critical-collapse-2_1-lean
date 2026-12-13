module

public import CriticalCollapse.Proofs.Ria279.C2ForcingVRoot
public import CriticalCollapse.Proofs.Ria279.C2SecondAlgebra

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node C2PHI-MAIN, C2a/C2b numerator (C2PHI-I L402–426):
the actual v-commuted scalar numerator is bounded under H, U and P1,
before the second scalar bound is proved. This retains E3b in the last term. -/
theorem c2phiMain_numerator_source {Λ c K C uIn : ℝ}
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
    let N := fun q => partialV D (scalarForcing D r c) q-
      3*partialV D r q*partialU D (partialV D f) q-
      partialU D (partialV D r) q*partialV D f q-
      partialV D (partialV D r) q*partialU D f q
    ∀ p ∈ D, |N p| ≤ CN*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) := by
  intro CG A B T L J CF CN D f N
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have R := c2phiL_radius_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have F := c2phiMain_forcingV_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  intro p hpD
  have hv := (hD0 hpD).2
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hpD.2.1,abs_of_neg hv]; linarith only [hpD.2.2.1]
  let X := (|p.1|/|p.2|)^(c^2)
  let Z := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hg := (E p hpD).1
  have hr0 := (hdata.1 p hpD).1
  have hRU : r p ≤ |p.1| := by rw [abs_of_neg hpD.2.1]; linarith only [hg.2.2.2.2.2.1,hv,hpD.2.1]
  have hrv : |partialV D r p| ≤ 3/4 := abs_le.mpr ⟨by linarith only [hg.1],hg.2.1⟩
  have hsm := riaEs_region_small (sq_nonneg c) hc1 hK hC0 huIn hsmall hpD
  have hmC := mul_le_mul_of_nonneg_right hC (show 0 ≤ |p.1|^2*X by positivity)
  have hsmallp : |p.1|^2*X ≤ 1 := by nlinarith only [hmC,hsm]
  have hs1 : (r p)^2*X ≤ 1 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hRU 2) hX).trans hsmallp
  have hZV := (ribB15_weights (d := c^2) hV hVU).2.2.1
  have hs2 : r p*|p.1| *Z*|p.2| ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hZV (show 0 ≤ r p*|p.1| by positivity)
    have hm := mul_le_mul_of_nonneg_right hRU (show 0 ≤ |p.1| *X by positivity)
    nlinarith only [hh,hm,hsmallp]
  have hZT : Z ≤ X/|p.2| := by
    dsimp only [Z]
    rw [c2phiL_scalar_weight hU hV]
    have hh := mul_le_mul_of_nonneg_left (c2phiMain_backgroundWeights (d := c^2) hV hVU
      (by linarith only [hc])).1 hX
    convert hh using 1; ring
  have heWeight : |p.1|^(c^2)*|p.2|^(-c^2-1) = X/|p.2| := by
    dsimp only [X]
    rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv (|p.1|^(c^2)) (|p.2|^(c^2)),
      ← Real.rpow_neg hV.le,div_eq_mul_inv _ |p.2|,← Real.rpow_neg_one |p.2|,mul_assoc,← Real.rpow_add hV]
    congr 1
  have hF := F p hpD
  change |partialV D (scalarForcing D r c) p| ≤ CF*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) at hF
  have hF' : |partialV D (scalarForcing D r c) p| ≤ CF*r p*X/|p.2| := by
    have he : CF*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) = CF*r p*(|p.1|^(c^2)*|p.2|^(-c^2-1)) := by ring
    rw [he,heWeight] at hF
    convert hF using 1; ring
  have hruv : |partialU D (partialV D r) p| ≤ ((|Λ|/2)*C)*r p*X := by
    have he : partialU D (partialV D r) p = (Λ/2)*Ω p*r p := by
      linear_combination (hs.2.2.2.2.2.2 p hpD).2.1/2
    rw [he,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (hs.2.2.2.2.2.1 p hpD),abs_of_nonneg hr0]
    have hh := mul_le_mul_of_nonneg_left (hΩ p hpD) (show 0 ≤ (|Λ|/2)*r p by positivity)
    nlinarith only [hh]
  have hrvv := (R p hpD).2
  change |partialV D (partialV D r) p| ≤ 4*J*r p*(|p.1|/|p.2|)^(c^2+1) at hrvv
  have heX : (|p.1|/|p.2|)^(c^2+1) = X*|p.1|/|p.2| := by
    dsimp only [X]
    rw [Real.rpow_add_one (ne_of_gt (div_pos hU hV))]
    ring
  rw [heX] at hrvv
  have hrvv' : |partialV D (partialV D r) p| ≤ (4*J)*r p*X*|p.1|/|p.2| := by convert hrvv using 1; ring
  have hb := (E p hpD).2.2.2.2.1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hT)
  change |partialU D f p| ≤ T*(r p*Z*|p.2|) at hb
  have hb' : |partialU D f p| ≤ T*r p*Z*|p.2| := by convert hb using 1; ring
  have huvf := (E p hpD).2.2.2.2.2.2
  have ha := (E p hpD).2.2.2.2.2.1
  change |partialU D (partialV D f) p| ≤ T*r p*Z at huvf
  change |partialV D f p| ≤ T*(r p)^2*Z at ha
  have hh := c2phiMain_secondNumerator hr0 hU.le hV hX hZ hT hCF
    (show 0 ≤ (|Λ|/2)*C by positivity) (show 0 ≤ 4*J by positivity)
    hZT hs1 hs2 hF' hrv huvf ha hb' hruv hrvv' (show N p = _ from rfl)
  change |N p| ≤ CN*r p*X/|p.2| at hh
  calc
    _ ≤ CN*r p*X/|p.2| := hh
    _ = _ := by rw [show CN*r p*X/|p.2| = CN*r p*(X/|p.2|) by ring,← heWeight]; ring

end CriticalCollapse.Ria279
