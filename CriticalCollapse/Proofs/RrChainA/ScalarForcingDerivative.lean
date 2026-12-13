module

public import CriticalCollapse.Proofs.Ria279.C2ForcingV
public import CriticalCollapse.Proofs.Ria279.C2TransportSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact Ri211 Riabc272 Ria279 Rij276

/-- The off-centre K5a differentiated forcing bound for a clipped solution.
The coefficient calculation is local and uses the landed C2PHI-MAIN algebra. -/
theorem r63b4_scalarForcingV_offCentre {D : Set (ℝ × ℝ)} {Λ c C J : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hc : 3/4 ≤ c^2) (hc1 : c^2 ≤ 1)
    (hC0 : 0 ≤ C) (hJ : 0 ≤ J) {p : ℝ × ℝ} (hpD : p ∈ D)
    (hcl : p ∈ closure (interior D)) (hlt : p.1 < p.2)
    (hrp : 0 < r p) (hRU : r p ≤ |p.1|) (hRGlo : 2*r p/3 ≤ radius p)
    (hp : |partialV D r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : |partialU D r p+1/2| ≤ C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : |r p-radius p| ≤ C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hΩ : Ω p ≤ C*(|p.1|/|p.2|)^(c^2))
    (hRv : |partialV D (partialV D r) p| ≤ J*r p*(|p.1|/|p.2|)^(c^2+1)) :
    |partialV D (scalarForcing D r c) p| ≤
      (8*C+(|Λ|/2)*C+J)*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) := by
  let CP := 2*C+(|Λ|/2)*C
  let CQ := 2*C+J
  have hCP : 0 ≤ CP := by dsimp [CP]; positivity
  have hCQ : 0 ≤ CQ := by dsimp [CQ]; positivity
  have hv := (hD0 hpD).2
  have hU : 0 < |p.1| := abs_pos.mpr ((hD0 hpD).1.trans_lt hv).ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg ((hD0 hpD).1.trans_lt hv),abs_of_neg hv]; linarith only [hlt]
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
  have hr0 := hrp.le
  have hRG : 0 < radius p := (garfExact_radius_sign (hD0 hpD)).2.1.mpr hlt
  have hb := c2phiMain_coefficientBounds hrp hRG hRGlo hU.le hX hC0
    hp hq hrr
  have hPv := c2phiMain_coefficientDerivatives hs.2.1 hs.2.2.2.1 hpD hRG.ne' hcl
  let H := (partialV D r p-1/2)/(2*radius p)-(r p-radius p)/(4*(radius p)^2)
  have hH : |H| ≤ 2*C*r p*X := hb.2.2
  have hruv : |partialU D (partialV D r) p| ≤ (|Λ|/2)*C*r p*X := by
    have he : partialU D (partialV D r) p = (Λ/2)*Ω p*r p := by
      linear_combination (hs.2.2.2.2.2.2 p hpD).2.1/2
    rw [he,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (hs.2.2.2.2.2.1 p hpD),abs_of_nonneg hr0]
    have hh := mul_le_mul_of_nonneg_left hΩ (show 0 ≤ (|Λ|/2)*r p by positivity)
    nlinarith only [hh]
  have hdP : |partialV D (scalarP D r) p| ≤ CP*r p*X := by
    rw [hPv.1]
    have hh := (abs_add_le H (partialU D (partialV D r) p)).trans (add_le_add hH hruv)
    change |H+partialU D (partialV D r) p| ≤ _ at hh
    dsimp only [H,CP] at hh ⊢
    nlinarith only [hh]
  have hdQ : |partialV D (scalarQ D r) p| ≤ CQ*r p*X*|p.1|/|p.2| := by
    rw [hPv.2]
    have hrvv : |partialV D (partialV D r) p| ≤ J*r p*X1 := hRv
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
  have hclG : p ∈ closure (interior D0) := (closure_mono (interior_mono hD0)) hcl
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
    _ = _ := by
      rw [show (CP+CQ+4*C)*r p*X/|p.2| = (CP+CQ+4*C)*r p*(X/|p.2|) by ring,he]
      dsimp [CP,CQ]
      ring

end CriticalCollapse.RrChainA
