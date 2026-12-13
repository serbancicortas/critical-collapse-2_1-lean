module

public import CriticalCollapse.Proofs.Ria279.C2CrudeRadius
public import CriticalCollapse.Proofs.Ria279.C2CoefficientBounds
public import CriticalCollapse.Proofs.Ria279.C2ForcingDerivative
public import CriticalCollapse.Proofs.Ria279.C2BackgroundWeights
public import CriticalCollapse.Proofs.GarfEight.Bounds

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node C2PHI-MAIN, E5 off Gamma (C2PHI-I L299–334):
the actual derivative of F has its exact r*T weight, using H and U alone.
The coefficient is uniform in c,K and uIn. -/
theorem c2phiMain_forcingV_offCentre {Λ c K C uIn : ℝ}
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
    let CP := 2*C+(|Λ|/2)*C
    let CQ := 2*C+4*J
    let D := regionK (c^2) K uIn
    ∀ p ∈ D, p.1 < p.2 →
      |partialV D (scalarForcing D r c) p| ≤
        (CP+CQ+4*C)*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) := by
  intro CG A B T L J CP CQ D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCP : 0 ≤ CP := by dsimp [CP]; positivity
  have hCQ : 0 ≤ CQ := by dsimp [CQ]; positivity
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have R := c2phiL_radius_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hcl (q : ℝ × ℝ) (hqD : q ∈ D) : q ∈ closure (interior D) := by
    obtain ⟨a,b,hab,hqT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 q hqD
    exact (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hqT)
  intro p hpD hlt
  have hv := (hD0 hpD).2
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hpD.2.1,abs_of_neg hv]; linarith only [hlt]
  let X := (|p.1|/|p.2|)^(c^2)
  let X1 := (|p.1|/|p.2|)^(c^2+1)
  let G := (|p.1| *|p.2|)^(-(1:ℝ)/2)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hratio : 1 ≤ |p.1|/|p.2| := (one_le_div hV).2 hVU
  have hX1 : X ≤ X1 := Real.rpow_le_rpow_of_exponent_le hratio (by linarith)
  have heX : X1 = X*|p.1|/|p.2| := by
    dsimp only [X1,X]
    rw [Real.rpow_add_one (ne_of_gt (div_pos hU hV))]
    ring
  have hg := (E p hpD).1
  have hr0 := (hdata.1 p hpD).1
  have hrp : 0 < r p := lt_of_le_of_ne hr0 (fun he => hlt.ne ((hdata.1 p hpD).2.mp he.symm))
  have hRG : 0 < radius p := (garfExact_radius_sign (hD0 hpD)).2.1.mpr hlt
  have hRU : r p ≤ |p.1| := by rw [abs_of_neg hpD.2.1]; linarith only [hg.2.2.2.2.2.1,hv,hpD.2.1]
  have hb := c2phiMain_coefficientBounds hrp hRG hg.2.2.2.2.2.2.1 hU.le hX hC0
    (hp p hpD) (hq p hpD) (hrr p hpD)
  have hPv := c2phiMain_coefficientDerivatives hs.2.1 hs.2.2.2.1 hpD hRG.ne' (hcl p hpD)
  let H := (partialV D r p-1/2)/(2*radius p)-(r p-radius p)/(4*(radius p)^2)
  have hH : |H| ≤ 2*C*r p*X := hb.2.2
  have hruv : |partialU D (partialV D r) p| ≤ (|Λ|/2)*C*r p*X := by
    have he : partialU D (partialV D r) p = (Λ/2)*Ω p*r p := by
      linear_combination (hs.2.2.2.2.2.2 p hpD).2.1/2
    rw [he,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (hs.2.2.2.2.2.1 p hpD),abs_of_nonneg hr0]
    have hh := mul_le_mul_of_nonneg_left (hΩ p hpD) (show 0 ≤ (|Λ|/2)*r p by positivity)
    nlinarith only [hh]
  have hdP : |partialV D (scalarP D r) p| ≤ CP*r p*X := by
    rw [hPv.1]
    have hh := (abs_add_le H (partialU D (partialV D r) p)).trans (add_le_add hH hruv)
    change |H+partialU D (partialV D r) p| ≤ _ at hh
    dsimp only [H,CP] at hh ⊢
    nlinarith only [hh]
  have hdQ : |partialV D (scalarQ D r) p| ≤ CQ*r p*X*|p.1|/|p.2| := by
    rw [hPv.2]
    have hrvv := (R p hpD).2
    change |partialV D (partialV D r) p| ≤ 4*J*r p*X1 at hrvv
    have hh := (abs_sub H (partialV D (partialV D r) p)).trans (add_le_add hH hrvv)
    have hm := mul_le_mul_of_nonneg_left hX1 (show 0 ≤ 2*C*r p by positivity)
    have hfin : |H-partialV D (partialV D r) p| ≤ CQ*r p*X1 := by dsimp only [CQ]; nlinarith only [hh,hm]
    dsimp only [H] at hfin
    rw [heX] at hfin
    convert hfin using 1; ring
  have bg := GarfEight.garfEight_sourceBounds c (show |c| ≤ 1 from abs_le.mpr
    ⟨by nlinarith only [hc1,sq_nonneg c],by nlinarith only [hc1,sq_nonneg c]⟩) (hD0 hpD)
  have hg2 : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hGD := (garfExact_solution c 2 le_rfl).2.1
  have eU := Model2.partialV_subset hD0 hs.2.1 hpD
    ((contDiffOn_partialU (n := 1) hg2 hGD).differentiableOn (by norm_num) p (hD0 hpD))
  have eV := Model2.partialV_subset hD0 hs.2.1 hpD
    ((contDiffOn_partialV (n := 1) hg2 hGD).differentiableOn (by norm_num) p (hD0 hpD))
  have hclG : p ∈ closure (interior D0) := (closure_mono (interior_mono hD0)) (hcl p hpD)
  have hbg := c2phiMain_backgroundWeights (d := c^2) hV hVU (by linarith only [hc])
  have hgu : |partialU D0 (phi c) p| ≤ 1/|p.1| := by simpa only [Real.rpow_neg_one,one_div] using bg.1
  have hgv : |partialV D0 (phi c) p| ≤ G := by simpa only [abs_mul] using bg.2.1
  have hguv : |partialV D (partialU D0 (phi c)) p| ≤ G/|p.1| := by
    rw [eU,← partialU_partialV_comm hg2 hGD (hD0 hpD) hclG,← hbg.2.2.1]
    exact bg.2.2.1
  have hgvv : |partialV D (partialV D0 (phi c)) p| ≤ G/|p.2| := by
    rw [eV,← hbg.2.2.2]
    exact bg.2.2.2.1
  have hh := c2phiMain_forcing_algebra hU hV hr0 hRU hX hG hC0 hCP hCQ hbg.1 hbg.2.1
    hb.1 hb.2.1 hdP hdQ hgu hgv hguv hgvv (c2phiMain_forcingDerivative hs hD0 hpD hRG.ne')
  have he : X/|p.2| = |p.1|^(c^2)*|p.2|^(-c^2-1) := by
    dsimp only [X]
    rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv (|p.1|^(c^2)) (|p.2|^(c^2)),
      ← Real.rpow_neg hV.le,div_eq_mul_inv _ |p.2|,← Real.rpow_neg_one |p.2|,mul_assoc,← Real.rpow_add hV]
    congr 1
  calc
    _ ≤ (CP+CQ+4*C)*r p*X/|p.2| := hh
    _ = _ := by rw [show (CP+CQ+4*C)*r p*X/|p.2| = (CP+CQ+4*C)*r p*(X/|p.2|) by ring,he]; ring

end CriticalCollapse.Ria279
