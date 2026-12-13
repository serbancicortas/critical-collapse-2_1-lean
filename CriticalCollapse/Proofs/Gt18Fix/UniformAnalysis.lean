module

public import CriticalCollapse.Proofs.Gt18Fix.ComponentBounds

@[expose] public section

namespace CriticalCollapse.Gt18Fix.Analysis

open Set MeasureTheory DoubleNull Gt18p

/-- Graph node GT-18p#source-L2-gronwall-closure:
the outgoing weighted radius-time estimate with one radius comparison constant
chosen before every smaller endpoint. -/
theorem gt18p_radiusTime_L2_uniform {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ c > 0, ∀ a ∈ Icc 0 d, ∀ s ∈ Icc 0 a,
      (∫ u in 0..s, ∫ v in u..a,
        partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂) (u, v) ^ 2 / r₁ (u, v)) ≤
      a / c * ∫ u in 0..s, ∫ v in u..a,
        partialV (CentreExt.centreTriangle 0 d)
          (partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂)) (u, v) ^ 2 := by
  let D := CentreExt.centreTriangle 0 d
  obtain ⟨c, hc, hcb⟩ := gt18p_radius_lower hd H.left H.regular_left H.radius_left_positive
  have ht := radiusTime_contDiff H
  have hfc := (contDiffOn_partialV (n := 0) ht H.left.2.1).continuousOn
  obtain ⟨K, -, hKb⟩ := exists_gap_bound_of_diagonal_zero ht (fun _ ht => radiusTime_zero H ht)
  refine ⟨c, hc, ?_⟩
  intro a ha s hs
  have hsub : CentreExt.centreTriangle 0 a ⊆ D := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans ha.2⟩
  apply outgoing_primitive_L2 hs hc (hfc.mono hsub) (ht.continuousOn.mono hsub)
    (H.left.2.2.2.1.continuousOn.mono hsub) (fun p hp => hcb p (hsub hp))
    (fun t ht => H.regular_left.radiusZero t ⟨ht.1, le_rfl, ht.2.trans ha.2⟩)
    ⟨K, fun p hp => hKb p (hsub hp)⟩
  intro p hp
  have hm : MapsTo (fun y => (p.1, y)) (Icc p.1 p.2) D :=
    fun y hy => ⟨hp.1, hy.1, hy.2.trans (hp.2.2.trans ha.2)⟩
  have hi := integral_partialV hp.2.1 H.left.2.1 ht hm
  rw [radiusTime_zero H ⟨hp.1, hp.2.1.trans (hp.2.2.trans ha.2)⟩, sub_zero] at hi
  exact hi.symm

/-- Graph node GT-18p#source-L2-gronwall-closure: the landed outgoing lapse estimate in ambient derivative conventions. -/
theorem gt18p_lapse_L2_ambient {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ K ≥ 0, ∀ a, 0 < a → a ≤ d → a ≤ 1 → ∀ s ∈ Icc 0 a,
      (∫ u in 0..s, ∫ v in u..a,
        partialV (CentreExt.centreTriangle 0 d)
          (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) ^ 2) ≤
      K * a * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a +
        K * a ^ 2 * logLapseMax Ω₁ Ω₂ s a ^ 2 := by
  obtain ⟨K, hK, hKb⟩ := gt18p_lapse_L2_uniform hd H
  refine ⟨K, hK, ?_⟩
  intro a ha had ha1 s hs
  let D := CentreExt.centreTriangle 0 d
  let Q := CentreExt.centreTriangle 0 a
  let ω := delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))
  have hω : ContDiffOn ℝ 2 ω D :=
    (H.left.2.2.1.log (fun p hp => (H.left.2.2.2.2.2.1 p hp).ne')).sub
      (H.right.2.2.1.log (fun p hp => (H.right.2.2.2.2.2.1 p hp).ne'))
  have hsub : Q ⊆ D := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have he : (∫ u in 0..s, ∫ v in u..a, partialV D ω (u, v) ^ 2) =
      ∫ u in 0..s, ∫ v in u..a, partialV Q ω (u, v) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (hu.2.trans hs.2)] at hv
    change partialV D ω (u, v) ^ 2 = partialV Q ω (u, v) ^ 2
    have hp : (u, v) ∈ Q := ⟨hu.1, hv.1, hv.2⟩
    rw [Model2.partialV_subset hsub (CentreExt.uniqueDiffOn_centreTriangle ha) hp
      (hω.differentiableOn (by norm_num) (u, v) (hsub hp))]
  rw [he]
  simpa only [scalarBulk_restrict ha had hs H] using hKb a ha had ha1 s hs

/-- Graph node GT-18p#source-L2-gronwall-closure:
squaring the source structure estimate preserves the radius weight. -/
lemma source_sq_div {C r a t v S : ℝ} (_hC : 0 ≤ C) (hr : 0 ≤ r)
    (hS : |S| ≤ C * (|a| + |t| + r * |v|)) :
    S ^ 2 / r ≤ 3 * C ^ 2 * (a ^ 2 / r + t ^ 2 / r + r * v ^ 2) := by
  rcases hr.eq_or_lt with he | hr
  · rw [← he]; simp
  have hsq := mul_self_le_mul_self (abs_nonneg S) hS
  have htri : (|a| + |t| + r * |v|) ^ 2 ≤ 3 * (|a| ^ 2 + |t| ^ 2 + (r * |v|) ^ 2) := by
    nlinarith only [sq_nonneg (|a| - |t|), sq_nonneg (|a| - r * |v|), sq_nonneg (|t| - r * |v|)]
  have hh : S ^ 2 ≤ 3 * C ^ 2 * (a ^ 2 + t ^ 2 + r ^ 2 * v ^ 2) := by
    calc
      _ = |S| ^ 2 := (sq_abs S).symm
      _ ≤ (C * (|a| + |t| + r * |v|)) ^ 2 := by simpa only [pow_two] using hsq
      _ = C ^ 2 * (|a| + |t| + r * |v|) ^ 2 := mul_pow _ _ _
      _ ≤ C ^ 2 * (3 * (|a| ^ 2 + |t| ^ 2 + (r * |v|) ^ 2)) :=
        mul_le_mul_of_nonneg_left htri (sq_nonneg _)
      _ = _ := by simp only [mul_pow, sq_abs]; ring
  calc
    _ ≤ (3 * C ^ 2 * (a ^ 2 + t ^ 2 + r ^ 2 * v ^ 2)) / r := div_le_div_of_nonneg_right hh hr.le
    _ = _ := by field_simp

/-- Graph node GT-18p#source-L2-gronwall-closure:
the purely algebraic source majorant in terms of the radius derivative supremum
and the radius-time weighted density. -/
lemma source_point_majorant {C N R M r a t v S : ℝ}
    (hC : 0 ≤ C) (_hN : 0 ≤ N) (hR : 0 ≤ R) (_hM : 0 ≤ M)
    (hr : 0 ≤ r) (hrR : r ≤ R)
    (ha : |a| / r ≤ N * M) (hv : |v| ≤ M)
    (hS : |S| ≤ C * (|a| + |t| + r * |v|)) :
    S ^ 2 / r ≤ 3 * C ^ 2 * ((N ^ 2 + 1) * R * M ^ 2 + t ^ 2 / r) := by
  rcases hr.eq_or_lt with he | hr
  · rw [← he]; simp; positivity
  have ha1 := (div_le_iff₀ hr).1 ha
  have ha2 := mul_self_le_mul_self (abs_nonneg a) ha1
  have haa : a ^ 2 / r ≤ (N * M) ^ 2 * r := by
    apply (div_le_iff₀ hr).2
    nlinarith only [ha2, sq_abs a]
  have har := mul_le_mul_of_nonneg_left hrR (sq_nonneg (N * M))
  have hv2 : v ^ 2 ≤ M ^ 2 := by
    have hi := mul_self_le_mul_self (abs_nonneg v) hv
    nlinarith only [hi, sq_abs v]
  have hvr : r * v ^ 2 ≤ R * M ^ 2 := mul_le_mul hrR hv2 (sq_nonneg v) hR
  have hs := source_sq_div hC hr.le hS
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [haa, har, hvr]

end CriticalCollapse.Gt18Fix.Analysis
