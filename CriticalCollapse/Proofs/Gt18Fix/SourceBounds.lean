module

public import CriticalCollapse.Proofs.Gt18Fix.EnergyTools
public import CriticalCollapse.Proofs.Gt18Fix.RadiusTime

@[expose] public section

namespace CriticalCollapse.Gt18Fix.Analysis

open Set MeasureTheory DoubleNull Gt18p

/-- Graph node GT-18p#source-L2-gronwall-closure: the time derivative of the radius difference vanishes on the centre. -/
lemma radiusTime_zero {Λ d : ℝ} {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) {t : ℝ} (ht : t ∈ Icc 0 d) :
    partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂) (t, t) = 0 := by
  let D := CentreExt.centreTriangle 0 d
  have hp : (t, t) ∈ D := ⟨ht.1, le_rfl, ht.2⟩
  have h1 := (BPIds2.gt04_centre_firstOrder H.regular_left hp).1
  have h2 := (BPIds2.gt04_centre_firstOrder H.regular_right hp).1
  have hu := partialU_sub (H.left.2.1 (t, t) hp)
    (H.regular_left.radiusRegular.differentiableOn (by norm_num) (t, t) hp)
    (H.regular_right.radiusRegular.differentiableOn (by norm_num) (t, t) hp)
  have hv := partialV_sub (H.left.2.1 (t, t) hp)
    (H.regular_left.radiusRegular.differentiableOn (by norm_num) (t, t) hp)
    (H.regular_right.radiusRegular.differentiableOn (by norm_num) (t, t) hp)
  change partialU D (fun p => r₁ p - r₂ p) (t, t) + partialV D (fun p => r₁ p - r₂ p) (t, t) = 0
  rw [hu, hv]
  linarith

/-- Graph node GT-18p#source-L2-gronwall-closure:
the time derivative has classical C¹ regularity on the closed triangle. -/
lemma radiusTime_contDiff {Λ d : ℝ} {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ContDiffOn ℝ 1 (partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂))
      (CentreExt.centreTriangle 0 d) := by
  have hr : ContDiffOn ℝ 2 (delta r₁ r₂) (CentreExt.centreTriangle 0 d) :=
    (H.left.2.2.2.1.of_le (by norm_num)).sub (H.right.2.2.2.1.of_le (by norm_num))
  exact (contDiffOn_partialU (n := 1) hr H.left.2.1).add
    (contDiffOn_partialV (n := 1) hr H.left.2.1)

/-- Graph node GT-18p#source-L2-gronwall-closure:
the exact scalar source is continuous and vanishes at least linearly at the centre. -/
theorem gt18p_source_regular {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ContinuousOn (scalarSource (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂)
      (CentreExt.centreTriangle 0 d) ∧
    ∃ K ≥ 0, ∀ p ∈ CentreExt.centreTriangle 0 d,
      |scalarSource (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ p| ≤ K * (p.2 - p.1) := by
  let D := CentreExt.centreTriangle 0 d
  have hr : ContDiffOn ℝ 2 (delta r₁ r₂) D :=
    (H.left.2.2.2.1.of_le (by norm_num)).sub (H.right.2.2.2.1.of_le (by norm_num))
  have hru := (contDiffOn_partialU (n := 1) hr H.left.2.1).continuousOn
  have hrv := (contDiffOn_partialV (n := 1) hr H.left.2.1).continuousOn
  have hφu := (contDiffOn_partialU (n := 1) H.right.2.2.2.2.1 H.left.2.1).continuousOn
  have hφv := contDiffOn_partialV (n := 1) H.right.2.2.2.2.1 H.left.2.1
  have hφuv := (contDiffOn_partialU (n := 0) hφv H.left.2.1).continuousOn
  have hSc : ContinuousOn (scalarSource D r₁ r₂ φ₂) D := by
    exact ((((continuousOn_const.mul hr.continuousOn).mul hφuv).add
      (hru.mul hφv.continuousOn)).add (hrv.mul hφu)).neg
  refine ⟨hSc, ?_⟩
  obtain ⟨C, hC, hS⟩ := gt18p_source_structure hd H.left H.right H.regular_left
    H.regular_right H.radius_left_positive
  obtain ⟨A, hA, hAb⟩ := exists_gap_bound_of_diagonal_zero (hr.of_le (by norm_num)) (by
    intro t ht
    simp [delta, H.regular_left.radiusZero t ⟨ht.1, le_rfl, ht.2⟩,
      H.regular_right.radiusZero t ⟨ht.1, le_rfl, ht.2⟩])
  obtain ⟨B, hB, hBb⟩ := exists_gap_bound_of_diagonal_zero (radiusTime_contDiff H)
    (fun _ ht => radiusTime_zero H ht)
  obtain ⟨R, hR, hRb⟩ := exists_gap_bound_of_diagonal_zero
    (H.left.2.2.2.1.of_le (by norm_num)) (by
      intro t ht
      exact H.regular_left.radiusZero t ⟨ht.1, le_rfl, ht.2⟩)
  obtain ⟨M, hM, hMb⟩ := continuousOn_triangle_abs_bound hrv
  refine ⟨C * (A + B + R * M), by positivity, ?_⟩
  intro p hp
  have hr0 := H.regular_left.radiusNonneg p hp
  have hrb : r₁ p ≤ R * (p.2 - p.1) := (le_abs_self _).trans (hRb p hp)
  have hb := (hS p hp).1
  calc
    _ ≤ C * (A * (p.2 - p.1) + B * (p.2 - p.1) + R * (p.2 - p.1) * M) := by
      apply hb.trans
      apply mul_le_mul_of_nonneg_left _ hC
      apply add_le_add (add_le_add (hAb p hp) (hBb p hp))
      exact mul_le_mul hrb (hMb p hp) (abs_nonneg _) (mul_nonneg hR (sub_nonneg.mpr hp.2.1))
    _ = _ := by ring

/-- Graph node GT-18p#source-L2-gronwall-closure:
the exact source belongs to L²(1/r) on every closed past triangle; its squared
weighted density is continuous, including Γ. -/
theorem gt18p_source_density_continuous {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ContinuousOn (fun p => scalarSource (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ p ^ 2 / r₁ p)
      (CentreExt.centreTriangle 0 d) := by
  obtain ⟨hS, K, -, hKb⟩ := gt18p_source_regular hd H
  obtain ⟨c, hc, hcb⟩ := gt18p_radius_lower hd H.left H.regular_left H.radius_left_positive
  exact continuousOn_sq_div_radius hc hS H.left.2.2.2.1.continuousOn hcb
    (fun t ht => H.regular_left.radiusZero t ⟨ht.1, le_rfl, ht.2⟩) hKb

/-- Graph node GT-18p#source-L2-gronwall-closure:
the actual radius time difference satisfies the weighted outgoing L² estimate. -/
theorem gt18p_radiusTime_L2 {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ c > 0, ∀ s ∈ Icc 0 d,
      (∫ u in 0..s, ∫ v in u..d,
        partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂) (u, v) ^ 2 / r₁ (u, v)) ≤
      d / c * ∫ u in 0..s, ∫ v in u..d,
        partialV (CentreExt.centreTriangle 0 d)
          (partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂)) (u, v) ^ 2 := by
  obtain ⟨c, hc, hcb⟩ := gt18p_radius_lower hd H.left H.regular_left H.radius_left_positive
  have ht := radiusTime_contDiff H
  have hfc := (contDiffOn_partialV (n := 0) ht H.left.2.1).continuousOn
  obtain ⟨K, -, hKb⟩ := exists_gap_bound_of_diagonal_zero ht (fun _ ht => radiusTime_zero H ht)
  refine ⟨c, hc, fun s hs => outgoing_primitive_L2 hs hc hfc ht.continuousOn
    H.left.2.2.2.1.continuousOn hcb
      (fun t ht => H.regular_left.radiusZero t ⟨ht.1, le_rfl, ht.2⟩) ⟨K, hKb⟩ ?_⟩
  intro p hp
  have hm : MapsTo (fun y => (p.1, y)) (Icc p.1 p.2) (CentreExt.centreTriangle 0 d) :=
    fun y hy => ⟨hp.1, hy.1, hy.2.trans hp.2.2⟩
  have hi := integral_partialV hp.2.1 H.left.2.1 ht hm
  rw [radiusTime_zero H ⟨hp.1, hp.2.1.trans hp.2.2⟩, sub_zero] at hi
  exact hi.symm

end CriticalCollapse.Gt18Fix.Analysis
