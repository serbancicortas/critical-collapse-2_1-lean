module

public import CriticalCollapse.Proofs.Gt18Fix.ComponentBounds

@[expose] public section

namespace CriticalCollapse.Gt18Fix.Analysis

open Set MeasureTheory DoubleNull Gt18p

/-- Graph node GT-18p#source-L2-gronwall-closure:
on a common positive local width, zero scalar bulk energy gives zero radius
and log-lapse differences everywhere, including Γ. -/
theorem gt18p_geometry_zero_of_bulk_zero {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ δ₁ > 0, δ₁ ≤ d ∧ δ₁ ≤ 1 ∧ ∀ a, 0 < a → a ≤ δ₁ →
      scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) a a = 0 →
      EqOn (delta r₁ r₂) (fun _ => 0) (CentreExt.centreTriangle 0 a) ∧
      EqOn (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q)))
        (fun _ => 0) (CentreExt.centreTriangle 0 a) := by
  obtain ⟨δ₁, hδ, K, hK, hδd, hδ1, hgeom⟩ := gt18p_geometry_uniform hd H
  obtain ⟨N, hN, hNb⟩ := gt18p_normalized_radius_ambient hd H
  let D := CentreExt.centreTriangle 0 d
  have hr : ContDiffOn ℝ 2 (delta r₁ r₂) D :=
    (H.left.2.2.2.1.of_le (by norm_num)).sub (H.right.2.2.2.1.of_le (by norm_num))
  have hrdc := (contDiffOn_partialV (n := 1) hr H.left.2.1).continuousOn
  have hωc := (H.left.2.2.1.log (fun p hp => (H.left.2.2.2.2.2.1 p hp).ne')).continuousOn.sub
    (H.right.2.2.1.log (fun p hp => (H.right.2.2.2.2.2.1 p hp).ne')).continuousOn
  refine ⟨δ₁, hδ, hδd, hδ1, ?_⟩
  intro a ha haδ hB
  have had := haδ.trans hδd
  have haD : a ∈ Icc 0 d := ⟨ha.le, had⟩
  have hs : a ∈ Icc 0 a := ⟨ha.le, le_rfl⟩
  let M := radiusDerivativeMax D r₁ r₂ a a
  let W := logLapseMax Ω₁ Ω₂ a a
  let Y := geometryMax D Ω₁ Ω₂ r₁ r₂ a a
  have hM : 0 ≤ M := (componentMax_bounds haD hs hrdc).1
  have hW : 0 ≤ W := (componentMax_bounds haD hs hωc).1
  have hg := hgeom a ha haδ a hs
  rw [geometryMax_restrict ha had H, scalarBulk_restrict ha had hs H, hB, Real.sqrt_zero, mul_zero] at hg
  have hcomp := (gt18p_components_le_geometry hd H haD hs).2
  have hM0 : M = 0 := by change M + W ≤ 2 * Y at hcomp; change Y ≤ 0 at hg; linarith only [hM, hW, hcomp, hg]
  have hW0 : W = 0 := by
    have hh := (gt18p_components_le_geometry hd H haD hs).2
    change M + W ≤ 2 * Y at hh
    change Y ≤ 0 at hg
    linarith only [hM, hW, hh, hg]
  constructor
  · intro p hp
    have hpP : p ∈ pastTriangle a a := ⟨hp.1, hp.2.1.trans hp.2.2, hp.2.1, hp.2.2⟩
    by_cases he : p.1 = p.2
    · have ep : p = (p.1, p.1) := by ext <;> simp [he]
      rw [ep]
      simp [delta, H.regular_left.radiusZero p.1 ⟨hp.1, le_rfl, (hp.2.1.trans hp.2.2).trans had⟩,
        H.regular_right.radiusZero p.1 ⟨hp.1, le_rfl, (hp.2.1.trans hp.2.2).trans had⟩]
    · have hpD : p ∈ D := ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
      have hrp := H.radius_left_positive p hpD (lt_of_le_of_ne hp.2.1 he)
      have hh := (div_le_iff₀ hrp).1 (hNb a haD a hs p hpP)
      change |delta r₁ r₂ p| ≤ N * M * r₁ p at hh
      rw [hM0, mul_zero, zero_mul] at hh
      exact abs_eq_zero.1 (hh.antisymm (abs_nonneg _))
  · intro p hp
    have hpP : p ∈ pastTriangle a a := ⟨hp.1, hp.2.1.trans hp.2.2, hp.2.1, hp.2.2⟩
    have hh := (componentMax_bounds haD hs hωc).2 p hpP
    change |delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q)) p| ≤ W at hh
    rw [hW0] at hh
    exact abs_eq_zero.1 (hh.antisymm (abs_nonneg _))

end CriticalCollapse.Gt18Fix.Analysis
