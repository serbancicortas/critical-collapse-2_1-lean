module

public import CriticalCollapse.Proofs.Ria279.F2BackgroundFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Rij276

/-- Graph node RIB-C3LAPSE, background factors in B24
(RI-GAPS-B L330–346): the incoming and mixed background derivatives
are restricted to the source domain in manuscript order. -/
theorem ribC3lapse_backgroundJets {D : Set (ℝ × ℝ)} {c : ℝ}
    (hD : UniqueDiffOn ℝ D) (hD0 : D ⊆ D0)
    (_hcl : ∀ q ∈ D, q ∈ closure (interior D)) (hcabs : |c| ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let U := |p.1|
    let V := |p.2|
    let G := (U*V)^(-(1:ℝ)/2)
    |partialU D (phi c) p| ≤ 1/U ∧
    |partialU D (partialV D (phi c)) p| ≤ G/U ∧
    |partialU D (partialV D (partialV D (phi c))) p| ≤ G/(U*V) ∧
    |partialV D (partialV D (partialV D (phi c))) p| ≤ G/V^2 := by
  intro U V G
  have hg3 : ContDiffOn ℝ 3 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hg2 : ContDiffOn ℝ 2 (phi c) D0 := hg3.of_le (by norm_num)
  have hGD := (garfExact_solution c 2 le_rfl).2.1
  have hgv2 := contDiffOn_partialV (n := 2) hg3 hGD
  have hgvv1 := contDiffOn_partialV (n := 1) hgv2 hGD
  have eV : EqOn (partialV D (phi c)) (partialV D0 (phi c)) D := fun q hq =>
    Model2.partialV_subset hD0 hD hq (hg3.differentiableOn (by norm_num) q (hD0 hq))
  have eVV : EqOn (partialV D (partialV D (phi c))) (partialV D0 (partialV D0 (phi c))) D :=
    fun q hq => ribLapse2_second_restrict hD0 hD hGD hg2 hq
  have eU := Model2.partialU_subset hD0 hD hp (hg3.differentiableOn (by norm_num) p (hD0 hp))
  have eUV : partialU D (partialV D (phi c)) p = partialU D0 (partialV D0 (phi c)) p := by
    rw [partialU_congr eV hp]
    exact Model2.partialU_subset hD0 hD hp (hgv2.differentiableOn (by norm_num) p (hD0 hp))
  have eUVV : partialU D (partialV D (partialV D (phi c))) p = partialU D0 (partialV D0 (partialV D0 (phi c))) p := by
    rw [partialU_congr eVV hp]
    exact Model2.partialU_subset hD0 hD hp (hgvv1.differentiableOn (by norm_num) p (hD0 hp))
  have eVVV : partialV D (partialV D (partialV D (phi c))) p = partialV D0 (partialV D0 (partialV D0 (phi c))) p := by
    rw [partialV_congr eVV hp]
    exact Model2.partialV_subset hD0 hD hp (hgvv1.differentiableOn (by norm_num) p (hD0 hp))
  have bg := GarfEight.garfEight_sourceBounds c hcabs (hD0 hp)
  have hU : 0 < U := abs_pos.mpr ((hD0 hp).1.trans_lt (hD0 hp).2).ne
  have hV : 0 < V := abs_pos.mpr (hD0 hp).2.ne
  have hVU : V ≤ U := by dsimp only [U,V]; rw [abs_of_neg ((hD0 hp).1.trans_lt (hD0 hp).2),abs_of_neg (hD0 hp).2]; linarith only [(hD0 hp).1]
  have bw := c2phiMain_backgroundWeights (d := 1) hV hVU (by norm_num)
  have bw2 := ribF2_backgroundWeights hU hV
  refine ⟨?_,?_,?_,?_⟩
  · rw [eU]
    simpa only [Real.rpow_neg_one,one_div] using bg.1
  · rw [eUV,← bw.2.2.1]
    exact bg.2.2.1
  · rw [eUVV,← bw2.1]
    have hh := bg.2.2.2.2.1
    rw [abs_mul,Real.mul_rpow (abs_nonneg p.1) (abs_nonneg p.2)] at hh
    exact hh
  · rw [eVVV,← bw2.2]
    exact bg.2.2.2.2.2.1

end CriticalCollapse.Ria279
