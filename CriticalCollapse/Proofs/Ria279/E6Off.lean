module

public import CriticalCollapse.Proofs.Ria279.E6Point
public import CriticalCollapse.Proofs.Ria279.C2TransportSource
public import CriticalCollapse.Proofs.Ria279.C2CrudeRadius

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node C2PHI-MAIN, E6 (C2PHI-I L335–369): the weighted
third scalar estimate at positive radius under exactly H/U/P1. -/
theorem c2phiMain_weightedThird_offCentre {Λ c K C uIn : ℝ}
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
    let CW := CN/2+4*T+2*((|Λ|/2)*C)*T+12*J*T
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ∀ p ∈ D, p.1 < p.2 →
      |partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
        CW*Real.sqrt (r p)*|p.1|^(c^2)*|p.2|^(-c^2-1) := by
  intro CG A B T L J CF CN CW D f
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have R := c2phiL_radius_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have H := c2phiMain_secondTransport_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hf3 : ContDiffOn ℝ 3 f D := hφ3.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0)
  intro p hpD hlt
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
  have hR : 0 < r p := lt_of_le_of_ne hr0
    (fun he => hlt.ne ((hdata.1 p hpD).2.mp he.symm))
  let S := Real.sqrt (r p)
  have hS : 0 < S := Real.sqrt_pos.mpr hR
  have hru : |partialU D r p| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hg.2.2.2.1],by linarith only [hg.2.2.1]⟩
  have hrv1 : |partialV D r p| ≤ 1 := hrv.trans (by norm_num)
  have hruv : |partialU D (partialV D r) p| ≤ ((|Λ|/2)*C)*r p*X := by
    have he : partialU D (partialV D r) p = (Λ/2)*Ω p*r p := by
      linear_combination (hs.2.2.2.2.2.2 p hpD).2.1/2
    rw [he,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (hs.2.2.2.2.2.1 p hpD),abs_of_nonneg hr0]
    have hh := mul_le_mul_of_nonneg_left (hΩ p hpD) (show 0 ≤ (|Λ|/2)*r p by positivity)
    nlinarith only [hh]
  have heX : (|p.1|/|p.2|)^(c^2+1) = X*|p.1|/|p.2| := by
    dsimp only [X]
    rw [Real.rpow_add_one (ne_of_gt (div_pos hU hV))]
    ring
  have hrbounds := R p hpD
  change |partialU D (partialV D (partialV D r)) p| ≤ J*(|p.1|/|p.2|)^(c^2+1) ∧
    |partialV D (partialV D r) p| ≤ 4*J*r p*(|p.1|/|p.2|)^(c^2+1) at hrbounds
  rw [heX] at hrbounds
  have hrvv : |partialV D (partialV D r) p| ≤ (4*J)*r p*X*|p.1|/|p.2| := by
    convert hrbounds.2 using 1; ring
  have hruvv : |partialU D (partialV D (partialV D r)) p| ≤ (4*J)*X*|p.1|/|p.2| := by
    apply hrbounds.1.trans
    have hh := mul_le_mul_of_nonneg_right (show J ≤ 4*J by linarith only [hJ])
      (show 0 ≤ X*|p.1|/|p.2| by positivity)
    convert hh using 1; ring
  have ht := H p hpD hlt
  change |partialU D (fun q => Real.sqrt (r q)*partialV D (partialV D f) q) p| ≤
    (CN/2)*S*(|p.1|^(c^2)*|p.2|^(-c^2-1)) at ht
  rw [heWeight] at ht
  have ht' : |partialU D (fun q => Real.sqrt (r q)*partialV D (partialV D f) q) p| ≤ (CN/2)*S*X/|p.2| := by
    convert ht using 1; ring
  have hf1 := (E p hpD).2.2.2.1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hT)
  have hf2 := (E p hpD).2.2.2.1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hT)
  have hb1 := (E p hpD).2.2.2.2.1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hT)
  have hb2 := (E p hpD).2.2.2.2.1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hT)
  have ha := (E p hpD).2.2.2.2.2.1
  have hab := (E p hpD).2.2.2.2.2.2
  change |f p| ≤ T*((r p)^3*Z) at hf1
  change |f p| ≤ T*((r p)^2*Z*|p.2|) at hf2
  change |partialU D f p| ≤ T*((r p)^2*Z) at hb1
  change |partialU D f p| ≤ T*(r p*Z*|p.2|) at hb2
  change |partialV D f p| ≤ T*(r p)^2*Z at ha
  change |partialU D (partialV D f) p| ≤ T*r p*Z at hab
  have hh := c2phiMain_weightedThird_pointwise hs.2.1 hs.2.2.2.1 hf3 hpD hR
    hU.le hV hX hZ hT (show 0 ≤ (|Λ|/2)*C by positivity)
    (show 0 ≤ 4*J by positivity) (show 0 ≤ CN/2 by positivity) hZT hs1 hs2 ht'
    (by nlinarith only [hf1]) (by nlinarith only [hf2]) ha
    (by nlinarith only [hb1]) (by nlinarith only [hb2]) hab hrv1 hru hruv hrvv hruvv
  calc
    _ ≤ (CN/2+4*T+2*((|Λ|/2)*C)*T+3*(4*J)*T)*S*X/|p.2| := hh
    _ = CW*Real.sqrt (r p)*(|p.1|^(c^2)*|p.2|^(-c^2-1)) := by rw [heWeight]; dsimp only [CW,S]; ring
    _ = _ := by ring

end CriticalCollapse.Ria279
