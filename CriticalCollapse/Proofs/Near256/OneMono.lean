module

public import CriticalCollapse.Proofs.CextO2.Monotonicity

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 ZClass DoubleNull

/-- Graph node CTX-NEAR: the global level-one
persistence cap restricts to the near triangle, with within-domain jets. -/
theorem topOne_mono {Q E : Set (ℝ × ℝ)} {ω r φ : ℝ × ℝ → ℝ} {α : ℝ}
    (hQE : Q ⊆ E) (hQ : UniqueDiffOn ℝ Q) (hE : UniqueDiffOn ℝ E)
    (hω : ContDiffOn ℝ 1 ω E) (hr : ContDiffOn ℝ 2 r E) (hφ : ContDiffOn ℝ 1 φ E) :
    topOne α Q ω r φ ≤ topOne α E ω r φ := by
  have eφU : EqOn (partialU Q φ) (partialU E φ) Q :=
    fun p hp => Model2.partialU_subset hQE hQ hp (hφ.differentiableOn (by norm_num) p (hQE hp))
  have eφV : EqOn (partialV Q φ) (partialV E φ) Q :=
    fun p hp => Model2.partialV_subset hQE hQ hp (hφ.differentiableOn (by norm_num) p (hQE hp))
  have eωU : EqOn (partialU Q ω) (partialU E ω) Q :=
    fun p hp => Model2.partialU_subset hQE hQ hp (hω.differentiableOn (by norm_num) p (hQE hp))
  have eωV : EqOn (partialV Q ω) (partialV E ω) Q :=
    fun p hp => Model2.partialV_subset hQE hQ hp (hω.differentiableOn (by norm_num) p (hQE hp))
  have er := secondPartials_subset hQE hQ hE hr
  exact add_le_add (add_le_add
    (max_le_max (zSemi_mono_congr hQE eφU α) (zSemi_mono_congr hQE eφV α))
    (max_le_max (holderSemi_mono_congr hQE eωU (α-1/2)) (holderSemi_mono_congr hQE eωV (α-1/2))))
    (max_le_max (max_le_max (holderSemi_mono_congr hQE (er 0) (α-1/2))
      (holderSemi_mono_congr hQE (er 1) (α-1/2))) (holderSemi_mono_congr hQE (er 2) (α-1/2)))

end CriticalCollapse.Near256
