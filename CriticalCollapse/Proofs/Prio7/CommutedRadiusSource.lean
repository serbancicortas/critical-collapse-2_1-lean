module

public import CriticalCollapse.Proofs.Prio7.GammaOnlyCommutation

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull RiEps

/-- Graph nodes RR-63-DB, second D2r, and RR-63-DC2, D3r
(RR-63D-64C1 section 1.5). In the actual gamma-form commutation the
unknown second radius difference cancels against its integrating-factor
coefficient. The remaining seven terms are controlled by only first
difference jets and the background second radius jet. -/
theorem rr63Db_actualCommutedSourceBound {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {L s theta E B CS : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (he : IsDoubleNullSolution 3 L D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hv : p.2 ≠ 0) (hX : 1 ≤ |p.1/p.2|) (hsa : 0 ≤ s+theta)
    (hR : 0 ≤ r p) (hrU : r p ≤ |p.1|)
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hCS : 0 ≤ CS)
    (hsmall : |p.1|^2*|p.1/p.2|^s ≤ CS)
    (hP : ∀ q ∈ D, partialV D r q ≠ 0)
    (hPE : ∀ q ∈ D, partialV D rE q ≠ 0)
    (hre : |rE p| ≤ 3*r p)
    (hrv : |partialV D r p| ≤ 1) (hrvE : |partialV D rE p| ≤ 1) :
    let g := fun q => O q/partialV D r q
    let ge := fun q => OE q/partialV D rE q
    let dr := radiusDifference r rE
    |g p| ≤ B*|p.1/p.2|^s →
    |ge p| ≤ B*|p.1/p.2|^s →
    |partialV D g p| ≤ B*|p.1/p.2|^s/|p.2| →
    |ge p-g p| ≤ B*E*|p.1/p.2|^(s+theta) →
    |partialV D ge p-partialV D g p| ≤ B*E*|p.1/p.2|^(s+theta)/|p.2| →
    |dr p| ≤ B*E*(r p)^2*|p.1| →
    |partialV D dr p| ≤ B*E*(r p)^2*|p.1/p.2|^(s+theta) →
    |partialV D (partialV D r) p| ≤ B*r p*|p.1/p.2| *|p.1/p.2|^s →
    |partialU D (partialV D (partialV D dr)) p -
       (L/2)*ge p*rE p*partialV D (partialV D dr) p| ≤
      (|L|/2)*(4*B+12*B^2*CS+B^3*CS^2)*E*|p.1/p.2|^(s+1+theta) := by
  intro g ge dr hg hge hgv hdg hdgv hdr hdrv hrvv
  have hD := hs.2.1
  have hdv : EqOn (partialV D dr) (fun q => partialV D rE q-partialV D r q) D := by
    intro q hq
    exact partialV_sub (hD q hq)
      (he.2.2.2.1.differentiableOn (by norm_num) q hq)
      (hs.2.2.2.1.differentiableOn (by norm_num) q hq)
  have hdvv : partialV D (partialV D dr) p =
      partialV D (partialV D rE) p-partialV D (partialV D r) p := by
    rw [partialV_congr hdv hp,partialV_sub (hD p hp)
      (differentiableWithinAt_partialV (he.2.2.2.1.of_le (by norm_num)) hD hp)
      (differentiableWithinAt_partialV (hs.2.2.2.1.of_le (by norm_num)) hD hp)]
  have hU : 0 < |p.1| := by
    apply abs_pos.mpr
    intro hz
    simp only [hz,zero_div,abs_zero] at hX
    linarith only [hX]
  have hUX : |p.1| = |p.2| * |p.1/p.2| := by rw [abs_div]; field_simp
  have hm := rr63Dc2_radiusThirdSourceMajorant (drvv := 0)
    hU (abs_pos.mpr hv) hUX hX hR hrU (Real.rpow_nonneg (abs_nonneg _) s)
    (Real.one_le_rpow hX hsa) hE hB hCS hsmall hre hrv hrvE hg hge hgv hdg hdgv
    hdr hdrv (by rw [abs_zero]; positivity) hrvv
  have hc := rrF1D_commutedRadiusGammaOnly hs he hP hPE hp hpi
  change partialU D (partialV D (partialV D dr)) p = _ at hc
  rw [hc]
  have hEq :
      (L/2)*((partialV D ge p*rE p*partialV D rE p+
        ge p*(partialV D rE p)^2+
        ge p*rE p*partialV D (partialV D rE) p)-
        (partialV D g p*r p*partialV D r p+
        g p*(partialV D r p)^2+
        g p*r p*partialV D (partialV D r) p)) -
        (L/2)*ge p*rE p*partialV D (partialV D dr) p =
      (L/2)*((partialV D ge p-partialV D g p)*partialV D rE p*rE p+
        partialV D g p*partialV D dr p*rE p+
        partialV D g p*partialV D r p*dr p+
        (ge p-g p)*rE p*partialV D (partialV D r) p+
        g p*dr p*partialV D (partialV D r) p+
        (ge p-g p)*(partialV D rE p)^2+
        g p*partialV D dr p*(partialV D rE p+partialV D r p)) := by
    rw [hdv hp,hdvv]
    change _ = (L/2)*(_+_+_+_+_+_+_)
    dsimp only [dr,radiusDifference]
    ring
  rw [hEq,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ |L|/2 by positivity)
  simp only [mul_zero,add_zero] at hm'
  refine hm'.trans_eq ?_
  rw [show s+1+theta = 1+(s+theta) by ring,
    Real.rpow_add (zero_lt_one.trans_le hX) (1 : ℝ) (s+theta),Real.rpow_one]
  ring

end CriticalCollapse.Prio7
