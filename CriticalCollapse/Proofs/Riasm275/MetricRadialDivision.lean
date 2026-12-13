module

public import CriticalCollapse.Proofs.Riasm275.MetricRadialQuadratic

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Asymptotics

/-- Paper L751: removal of a first radial zero, with zero value on
the axis. This is the divided remainder in the expansion of r/rho. -/
noncomputable def radialQuotient (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if radialCoordinate q = 0 then 0 else f q / radialCoordinate q

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the zero-axis
divided remainder agrees with ordinary real division at every point. -/
theorem radialQuotient_eq (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    radialQuotient f q = f q / radialCoordinate q := by
  by_cases h : radialCoordinate q = 0 <;> simp [radialQuotient,h]

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
division by rho preserves a zero first derivative when a source function
vanishes on the axis and has zero first and second jets at the base point.
The proof uses mean values entirely inside the convex source domain. -/
theorem radialQuotient_hasFDeriv_zero {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hhalf : ∀ q ∈ D, q.1 ≤ q.2)
    (hproj : ∀ q ∈ D, centreProjection q ∈ D)
    (hzero : ∀ q ∈ D, f (centreProjection q) = 0)
    (hp : (t,t) ∈ D) (hfirst : fderivWithin ℝ f D (t,t) = 0)
    (hsecond : fderivWithin ℝ (fderivWithin ℝ f D) D (t,t) = 0) :
    HasFDerivWithinAt (𝕜 := ℝ) (radialQuotient f) 0 D (t,t) := by
  have hd : HasFDerivWithinAt (𝕜 := ℝ) (fderivWithin ℝ f D) 0 D (t,t) := by
    have H := ((hf.fderivWithin hD (m := 1) (by norm_num)).differentiableOn one_ne_zero)
      (t,t) hp
    simpa only [hsecond] using H.hasFDerivWithinAt
  rw [hasFDerivWithinAt_iff_isLittleO,isLittleO_iff] at hd ⊢
  simp only [zero_apply,sub_zero,hfirst] at hd
  simp only [radialQuotient,radialCoordinate,sub_self,zero_div,↓reduceIte,zero_apply,sub_zero]
  intro ε hε
  obtain ⟨δ,hδ,Hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hd hε)
  apply Metric.mem_nhdsWithin_iff.mpr
  refine ⟨δ,hδ,?_⟩
  intro q hq
  change ‖radialQuotient f q‖ ≤ ε*‖q-(t,t)‖
  by_cases h0 : radialCoordinate q = 0
  · simpa [radialQuotient,h0] using mul_nonneg hε.le (norm_nonneg (q-(t,t)))
  have hoff : q.1 < q.2 := by
    have H := hhalf q hq.2
    by_contra Hn
    have he : q.1 = q.2 := le_antisymm H (not_lt.mp Hn)
    simp [radialCoordinate,he] at h0
  let S := D ∩ Metric.closedBall (t,t) (dist q (t,t))
  have hqS : q ∈ S := ⟨hq.2,by change dist q (t,t) ≤ dist q (t,t); exact le_rfl⟩
  have hprojS : centreProjection q ∈ S := ⟨hproj q hq.2,centreProjection_dist_le q t⟩
  have hbound : ∀ z ∈ S, ‖fderivWithin ℝ f D z‖ ≤ ε*‖q-(t,t)‖ := by
    intro z hz
    have hqδ : dist q (t,t) < δ := hq.1
    have hzδ : dist z (t,t) < δ := lt_of_le_of_lt hz.2 hqδ
    have H := Hδ ⟨hzδ,hz.1⟩
    exact H.trans (mul_le_mul_of_nonneg_left
      (show ‖z-(t,t)‖ ≤ ‖q-(t,t)‖ from hz.2) hε.le)
  have H := (hconv.inter (convex_closedBall _ _)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hf.differentiableOn (by norm_num) z hz.1).hasFDerivWithinAt.mono
      (show S ⊆ D from fun _ h => h.1)) hbound hprojS hqS
  rw [hzero q hq.2,sub_zero,dist_centreProjection hoff.le,Real.norm_eq_abs] at H
  rw [radialQuotient_eq]
  simp only [norm_div,Real.norm_eq_abs]
  rw [abs_of_pos (show 0 < radialCoordinate q by unfold radialCoordinate; linarith)]
  exact (div_le_iff₀ (show 0 < radialCoordinate q by unfold radialCoordinate; linarith)).mpr H

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
removing two radial zeros leaves a zero first derivative if the full
third source jet vanishes at the base point. This supplies the divided
cubic remainder needed by the spatial metric, using within-domain jets. -/
theorem radialSquareQuotient_hasFDeriv_zero {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D) (hf : ContDiffOn ℝ 3 f D)
    (hhalf : ∀ q ∈ D, q.1 ≤ q.2)
    (hproj : ∀ q ∈ D, centreProjection q ∈ D)
    (hzero : ∀ q ∈ D, f (centreProjection q) = 0)
    (hfirst : ∀ q ∈ D, fderivWithin ℝ f D (centreProjection q) = 0)
    (hp : (t,t) ∈ D)
    (hsecond : fderivWithin ℝ (fderivWithin ℝ f D) D (t,t) = 0)
    (hthird : fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ f D) D) D (t,t) = 0) :
    HasFDerivWithinAt (𝕜 := ℝ) (fun q => f q / radialCoordinate q^2) 0 D (t,t) := by
  have hd : HasFDerivWithinAt (𝕜 := ℝ)
      (fderivWithin ℝ (fderivWithin ℝ f D) D) 0 D (t,t) := by
    have H := (((hf.fderivWithin hD (m := 2) (by norm_num)).fderivWithin hD
      (m := 1) (by norm_num)).differentiableOn one_ne_zero) (t,t) hp
    simpa only [hthird] using H.hasFDerivWithinAt
  have hsmall := (hasFDerivWithinAt_iff_isLittleO (𝕜 := ℝ)
    (f := fderivWithin ℝ (fderivWithin ℝ f D) D) (f' := 0) (s := D) (x := (t,t))).mp
      (by convert hd using 1)
  rw [isLittleO_iff] at hsmall
  rw [hasFDerivWithinAt_iff_isLittleO,isLittleO_iff]
  simp only [zero_apply,hsecond] at hsmall
  simp only [radialCoordinate,sub_self,zero_div,zero_pow (by norm_num : 2 ≠ 0),div_zero,
    zero_apply,sub_zero]
  intro ε hε
  obtain ⟨δ,hδ,Hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hsmall hε)
  apply Metric.mem_nhdsWithin_iff.mpr
  refine ⟨δ,hδ,?_⟩
  intro q hq
  change ‖f q / radialCoordinate q^2‖ ≤ ε*‖q-(t,t)‖
  by_cases h0 : radialCoordinate q = 0
  · simpa [h0] using mul_nonneg hε.le (norm_nonneg (q-(t,t)))
  have hoff : q.1 < q.2 := by
    have H := hhalf q hq.2
    by_contra Hn
    have he : q.1 = q.2 := le_antisymm H (not_lt.mp Hn)
    simp [radialCoordinate,he] at h0
  have hsegD := hconv.segment_subset (hproj q hq.2) hq.2
  have hsegB : segment ℝ (centreProjection q) q ⊆
      Metric.closedBall (t,t) (dist q (t,t)) :=
    (convex_closedBall _ _).segment_subset (centreProjection_dist_le q t)
      (by change dist q (t,t) ≤ dist q (t,t); exact le_rfl)
  have hb : ∀ z ∈ segment ℝ (centreProjection q) q,
      ‖fderivWithin ℝ (fderivWithin ℝ f D) D z‖ ≤ ε*‖q-(t,t)‖ := by
    intro z hz
    have hqδ : dist q (t,t) < δ := hq.1
    have hzδ : dist z (t,t) < δ := lt_of_le_of_lt (hsegB hz) hqδ
    have H := Hδ ⟨hzδ,hsegD hz⟩
    change ‖fderivWithin ℝ (fderivWithin ℝ f D) D z - 0 - 0‖ ≤ ε*‖z-(t,t)‖ at H
    have HH : ‖fderivWithin ℝ (fderivWithin ℝ f D) D z‖ ≤ ε*‖z-(t,t)‖ := by
      have he : fderivWithin ℝ (fderivWithin ℝ f D) D z - 0 - 0 =
          fderivWithin ℝ (fderivWithin ℝ f D) D z := by
        apply ContinuousLinearMap.ext
        intro x
        apply ContinuousLinearMap.ext
        intro y
        simp
      rw [he] at H
      exact H
    exact HH.trans (mul_le_mul_of_nonneg_left
      (show ‖z-(t,t)‖ ≤ ‖q-(t,t)‖ from hsegB hz) hε.le)
  have H := radial_quadratic_bound hD hconv (hf.of_le (by norm_num)) hq.2
    (hproj q hq.2) hoff (hzero q hq.2) (hfirst q hq.2) hb
  simpa only [Real.norm_eq_abs] using H

end CriticalCollapse.Riasm275.MetricBridge
