module

public import CriticalCollapse.Proofs.Riabc272.Comparisons

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Ri211 Riabc272 GarfExact

/-- Graph node RR-63A-C1, standing geometry (RR-63A-CLOSE L190–195):
the general-K Region I carrier is contained in the source Garfinkle domain. -/
theorem regionK_subset_D0 {d K uIn : ℝ} (hK : 0 < K) : regionK d K uIn ⊆ D0 := by
  intro p hp
  exact ⟨hp.2.2.1,hp.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩

/-- Graph node RR-63A-C1, standing facts R1,R4 (RR-63A-CLOSE
L190–195): all radius, lapse and smallness bounds used in the weighted
chain follow from the landed RIA-BC conclusions and source threshold.
The lapse comparison is rounded upwards to the absolute constant three. -/
theorem rr63aC1_source_geometry {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    ∀ p ∈ regionK (c^2) K uIn,
      0 ≤ r p ∧ r p ≤ |p.1| ∧ |p.1| ≤ 1 ∧
      |partialU (regionK (c^2) K uIn) r p| ≤ 3/4 ∧
      |partialV (regionK (c^2) K uIn) r p| ≤ 3/4 ∧
      Ω p ≤ 3*(|p.1|/|p.2|)^(c^2) ∧
      (r p)^2*(|p.1|/|p.2|)^(c^2) ≤ 1/64 := by
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hrad := riaBc_global_radius_errors hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hcomp := riaBc_global_comparisons hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hcond := riaBc_threshold_conditions hΛ hc hc1 hK (abs_nonneg uIn) hcut
  have hC : 1 ≤ radiusConstant Λ (c^2) := le_max_left _ _
  have he : Real.exp (1/2:ℝ) ≤ 2 := by
    have heq : Real.exp (1/2:ℝ)^2 = Real.exp 1 := by
      rw [pow_two,← Real.exp_add]
      norm_num
    nlinarith only [heq,Real.exp_one_lt_three,Real.exp_pos (1/2:ℝ)]
  have hsmall : radiusConstant Λ (c^2)*epsilonK (c^2) K uIn ≤ 1/64 := by
    simpa only [epsilonK,mul_assoc] using hcond.2.2.2.1
  intro p hp
  obtain ⟨a,b,d,e,f,g,h,i,j⟩ := hrad p hp
  have hr : 0 ≤ r p := (hdata.1 p hp).1
  have hv := (regionK_subset_D0 hK hp).2
  have hrU : r p ≤ |p.1| := by rw [abs_of_neg hp.2.1]; linarith only [g,hv,hp.2.1]
  have hU : |p.1| ≤ |uIn| := by rw [abs_of_neg hp.2.1,abs_of_neg huIn]; linarith only [hp.1]
  have hX : 0 ≤ (|p.1|/|p.2|)^(c^2) := Real.rpow_nonneg (by positivity) _
  have hsmallP := riaEs_region_small (sq_nonneg c) hc1 hK (by linarith : 0 ≤ radiusConstant Λ (c^2))
    huIn hsmall hp
  have hr2 : (r p)^2 ≤ |p.1|^2 := by nlinarith only [hr,hrU,abs_nonneg p.1]
  have hm1 := mul_le_mul_of_nonneg_right hr2 hX
  have hm2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ |p.1|^2*(|p.1|/|p.2|)^(c^2) by positivity)
  have hΩ := (hcomp p hp).2.2.2.2.1
  have hΩ' := mul_le_mul_of_nonneg_right he hX
  exact ⟨hr,hrU,hU.trans (hcond.1.trans (min_le_left _ _)),
    abs_le.mpr ⟨by linarith only [e],by linarith only [d]⟩,
    abs_le.mpr ⟨by linarith only [a],b⟩,
    by nlinarith only [hΩ,hΩ'],by nlinarith only [hm1,hm2,hsmallP]⟩

end CriticalCollapse.Rij276
