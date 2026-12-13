module

public import CriticalCollapse.Proofs.Gt18p.DifferenceEquations

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set MeasureTheory DoubleNull

/-- Graph node GT-18p#flux-identity-and-source:
regular-centre radius is uniformly comparable from below to the null coordinate gap.
Strict positivity off the centre is exactly the source's RC condition (L.74). -/
theorem gt18p_radius_lower {Λ d : ℝ} (hd : 0 < d) {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hRC : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hrpos : ∀ p ∈ CentreExt.centreTriangle 0 d, p.1 < p.2 → 0 < r p) :
    ∃ c > 0, ∀ p ∈ CentreExt.centreTriangle 0 d, c * (p.2 - p.1) ≤ r p := by
  let D := CentreExt.centreTriangle 0 d
  have hDc := isCompact_centreTriangle d
  have hDz : IsClosed D := hDc.isClosed
  have hr : ContDiffOn ℝ 2 r D := h.2.2.2.1.of_le (by norm_num)
  have hrv := (contDiffOn_partialV (n := 1) hr h.2.1).continuousOn
  let rv : C(D, ℝ) := ⟨fun p => partialV D r p, hrv.domRestrict⟩
  obtain ⟨G, hG⟩ := rv.exists_restrict_eq hDz
  have hGe : ∀ p ∈ D, G p = partialV D r p := by
    intro p hp
    exact congrArg (fun F : C(D, ℝ) => F ⟨p, hp⟩) hG
  let R : ℝ × ℝ → ℝ := fun p => ∫ t in 0..1, G (p.1, p.1 + (p.2 - p.1) * t)
  have hRc : Continuous R := by
    have hc : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        G (q.1.1, q.1.1 + (q.1.2 - q.1.1) * q.2)) := by fun_prop
    have hi := continuous_parametric_integral_of_continuous
      (μ := volume) (f := fun p : ℝ × ℝ => fun t : ℝ => G (p.1, p.1 + (p.2 - p.1) * t))
      (s := Icc (0 : ℝ) 1) hc isCompact_Icc
    change Continuous (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, G (p.1, p.1 + (p.2 - p.1) * t))
    simpa only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
      integral_Icc_eq_integral_Ioc] using hi
  have hRr : ∀ p ∈ D, (p.2 - p.1) * R p = r p := by
    intro p hp
    have hchange := intervalIntegral.smul_integral_comp_add_mul
      (f := fun y => G (p.1, y)) (a := (0 : ℝ)) (b := (1 : ℝ)) (p.2 - p.1) p.1
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at hchange
    change (p.2 - p.1) * R p = (∫ y in p.1..p.2, G (p.1, y)) at hchange
    rw [hchange]
    have hm : MapsTo (fun y => (p.1, y)) (Icc p.1 p.2) D := by
      intro y hy
      exact ⟨hp.1, hy.1, hy.2.trans hp.2.2⟩
    have he : (∫ y in p.1..p.2, G (p.1, y)) =
        ∫ y in p.1..p.2, partialV D r (p.1, y) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hp.2.1] at hy
      exact hGe _ (hm hy)
    rw [he, integral_partialV hp.2.1 h.2.1 (hr.of_le (by norm_num)) hm,
      hRC.radiusZero p.1 ⟨hp.1, le_rfl, hp.2.1.trans hp.2.2⟩, sub_zero]
  have hRpos : ∀ p ∈ D, 0 < R p := by
    intro p hp
    by_cases he : p.1 = p.2
    · have hdiag : R p = partialV D r (p.1, p.1) := by
        simp [R, ← he, hGe (p.1, p.1) ⟨hp.1, le_rfl, hp.2.1.trans hp.2.2⟩]
      rw [hdiag]
      exact (BPIds2.gt04_centre_firstOrder hRC ⟨hp.1, le_rfl, hp.2.1.trans hp.2.2⟩).2.1
    · have hgap : 0 < p.2 - p.1 := sub_pos.mpr (lt_of_le_of_ne hp.2.1 he)
      have hp' := hrpos p hp (lt_of_le_of_ne hp.2.1 he)
      rw [← hRr p hp] at hp'
      exact (mul_pos_iff.mp hp').resolve_right (by intro hh; linarith [hh.1]) |>.2
  have hne : D.Nonempty := ⟨(0, 0), le_rfl, le_rfl, hd.le⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hDc.exists_isMinOn hne hRc.continuousOn
  refine ⟨R p₀, hRpos p₀ hp₀, ?_⟩
  intro p hp
  have hi := mul_le_mul_of_nonneg_right (hmin hp) (sub_nonneg.mpr hp.2.1)
  rw [mul_comm (R p) _, hRr p hp] at hi
  exact hi

/-- Graph node GT-18p#flux-identity-and-source:
the full source structure estimate on the entire closed centre triangle, together with
`|∂t r₁| ≤ C r₁` and `|∂u φ₂ - ∂v φ₂| ≤ C r₁`. Strict radius positivity off the
centre is the source RC condition, not an additional proof-step premise. -/
theorem gt18p_source_structure {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂)
    (hRC₁ : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁)
    (hRC₂ : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂)
    (hrpos : ∀ p ∈ CentreExt.centreTriangle 0 d, p.1 < p.2 → 0 < r₁ p) :
    ∃ C ≥ 0, ∀ p ∈ CentreExt.centreTriangle 0 d,
      |scalarSource (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ p| ≤
        C * (|delta r₁ r₂ p| + |partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂) p| +
          r₁ p * |partialV (CentreExt.centreTriangle 0 d) (delta r₁ r₂) p|) ∧
      |partialT (CentreExt.centreTriangle 0 d) r₁ p| ≤ C * r₁ p ∧
      |partialU (CentreExt.centreTriangle 0 d) φ₂ p -
        partialV (CentreExt.centreTriangle 0 d) φ₂ p| ≤ C * r₁ p := by
  let D := CentreExt.centreTriangle 0 d
  obtain ⟨c, hc, hlower⟩ := gt18p_radius_lower hd h₁ hRC₁ hrpos
  obtain ⟨Kφ, hKφ, hφ⟩ := gt18p_scalar_gap_bound h₂ hRC₂
  obtain ⟨Kt, hKt, ht⟩ := gt18p_radius_time_gap_bound h₁ hRC₁
  have hφv := contDiffOn_partialV (n := 1) h₂.2.2.2.2.1 h₂.2.1
  have hφuv := contDiffOn_partialU (n := 0) hφv h₂.2.1
  obtain ⟨Muv, hMuv⟩ := (isCompact_centreTriangle d).bddAbove_image hφuv.continuousOn.abs
  obtain ⟨Mv, hMv⟩ := (isCompact_centreTriangle d).bddAbove_image hφv.continuousOn.abs
  have hφc := div_nonneg hKφ hc.le
  have htc := div_nonneg hKt hc.le
  let C := 2 * |Muv| + |Mv| + Kφ / c + Kt / c + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCuv : 2 * |Muv| ≤ C := by dsimp [C]; linarith [abs_nonneg Mv]
  have hCv : |Mv| ≤ C := by dsimp [C]; linarith [abs_nonneg Muv]
  have hCφ : Kφ / c ≤ C := by dsimp [C]; linarith [abs_nonneg Muv, abs_nonneg Mv]
  have hCt : Kt / c ≤ C := by dsimp [C]; linarith [abs_nonneg Muv, abs_nonneg Mv]
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hpD : p ∈ D := hp
  have hr : 0 ≤ r₁ p := (mul_nonneg hc.le (sub_nonneg.mpr hp.2.1)).trans (hlower p hp)
  have hpar : |partialU D φ₂ p - partialV D φ₂ p| ≤ (Kφ / c) * r₁ p := by
    have hi := mul_le_mul_of_nonneg_left (hlower p hp) hφc
    have he : (Kφ / c) * (c * (p.2 - p.1)) = Kφ * (p.2 - p.1) := by field_simp
    rw [he] at hi
    exact (hφ p hpD).trans hi
  have htime : |partialT D r₁ p| ≤ (Kt / c) * r₁ p := by
    have hi := mul_le_mul_of_nonneg_left (hlower p hp) htc
    have he : (Kt / c) * (c * (p.2 - p.1)) = Kt * (p.2 - p.1) := by field_simp
    rw [he] at hi
    exact (ht p hpD).trans hi
  have hparC : |partialU D φ₂ p - partialV D φ₂ p| ≤ C * r₁ p :=
    hpar.trans (mul_le_mul_of_nonneg_right hCφ hr)
  have htimeC : |partialT D r₁ p| ≤ C * r₁ p :=
    htime.trans (mul_le_mul_of_nonneg_right hCt hr)
  refine ⟨?_, htimeC, hparC⟩
  have huv : |partialU D (partialV D φ₂) p| ≤ |Muv| :=
    (hMuv ⟨p, hpD, rfl⟩).trans (le_abs_self Muv)
  have hv : |partialV D φ₂ p| ≤ |Mv| :=
    (hMv ⟨p, hpD, rfl⟩).trans (le_abs_self Mv)
  calc
    |scalarSource D r₁ r₂ φ₂ p| ≤
        2 * |delta r₁ r₂ p| * |partialU D (partialV D φ₂) p| +
        |partialT D (delta r₁ r₂) p| * |partialV D φ₂ p| +
        |partialV D (delta r₁ r₂) p| * |partialU D φ₂ p - partialV D φ₂ p| :=
      gt18p_source_abs D r₁ r₂ φ₂ p
    _ ≤ 2 * |delta r₁ r₂ p| * |Muv| +
        |partialT D (delta r₁ r₂) p| * |Mv| +
        |partialV D (delta r₁ r₂) p| * (C * r₁ p) := by gcongr
    _ ≤ C * |delta r₁ r₂ p| + C * |partialT D (delta r₁ r₂) p| +
        C * (r₁ p * |partialV D (delta r₁ r₂) p|) := by
      have h₁' := mul_le_mul_of_nonneg_right hCuv (abs_nonneg (delta r₁ r₂ p))
      have h₂' := mul_le_mul_of_nonneg_right hCv (abs_nonneg (partialT D (delta r₁ r₂) p))
      nlinarith
    _ = _ := by ring


end Gt18p
end CriticalCollapse
