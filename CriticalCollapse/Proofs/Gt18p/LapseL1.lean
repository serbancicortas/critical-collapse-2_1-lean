module

public import CriticalCollapse.Proofs.Gt18p.LapseL2
public import CriticalCollapse.Proofs.Gt18p.IncomingL1

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set DoubleNull

/-- Graph node GT-18p#delta-geometry-log-estimates:
the scalar bulk energy is nonnegative on every truncated triangle. -/
theorem scalarBulk_nonneg {Λ d s : ℝ} {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) (hs : s ∈ Icc 0 d) :
    0 ≤ scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d := by
  apply intervalIntegral.integral_nonneg hs.1
  intro u hu
  apply intervalIntegral.integral_nonneg (hu.2.trans hs.2)
  intro v hv
  exact mul_nonneg (h.regular_left.radiusNonneg (u, v) ⟨hu.1, hv.1, hv.2⟩)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Graph node GT-18p#delta-geometry-log-estimates:
the log-lapse supremum is finite and nonnegative on every nonempty truncated triangle. -/
theorem logLapseMax_nonneg {Λ d s : ℝ} {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) (hs : s ∈ Icc 0 d) :
    0 ≤ logLapseMax Ω₁ Ω₂ s d := by
  have hc := (h.left.2.2.1.log (fun p hp => (h.left.2.2.2.2.2.1 p hp).ne')).continuousOn.sub
    (h.right.2.2.1.log (fun p hp => (h.right.2.2.2.2.2.1 p hp).ne')).continuousOn
  have hb : BddAbove ((fun p => |Real.log (Ω₁ p) - Real.log (Ω₂ p)|) '' pastTriangle s d) :=
    (isCompact_pastTriangle s d).bddAbove_image (hc.abs.mono (pastTriangle_subset s d))
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ pastTriangle s d := ⟨le_rfl, hs.1, le_rfl, hs.1.trans hs.2⟩
  exact (abs_nonneg _).trans (le_csSup hb ⟨(0, 0), h0, rfl⟩)

/-- Graph node GT-18p#delta-geometry-log-estimates:
the actual log-lapse incoming `L¹` norm is bounded in square by scalar bulk energy
and the log-lapse supremum; the estimate holds at every point of `Δ_s`. -/
theorem gt18p_lapse_L1_sq {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ K ≥ 0, ∀ s ∈ Icc 0 d, ∀ p ∈ pastTriangle s d,
      (∫ v in p.1..p.2, |partialV (CentreExt.centreTriangle 0 d)
        (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (p.1, v)|) ^ 2 ≤
      K * d * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d +
        K * d ^ 4 * logLapseMax Ω₁ Ω₂ s d ^ 2 := by
  let D := CentreExt.centreTriangle 0 d
  let F := lapseSource D Λ Ω₁ Ω₂ φ₁ φ₂
  obtain ⟨K, hK, hforce⟩ := gt18p_lapse_forcing_energy hd h
  have hFc : ContinuousOn F D := continuousOn_lapseSource h.left h.right
  refine ⟨K, hK, ?_⟩
  intro s hs p hp
  rcases p with ⟨u, v⟩
  have hvol := volterra_gap_L1_triangle_sq hs.1 hs.2 hp hFc
  have hactual : (∫ y in u..v, |partialV D
      (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, y)|) =
      ∫ y in u..v, |∫ x in 0..u, F (x, y)| := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hp.2.2.1] at hy
    exact congrArg abs (gt18p_lapse_volterra hd h (show (u, y) ∈ D from
      ⟨hp.1, hy.1, hy.2.trans hp.2.2.2⟩))
  rw [hactual]
  have hm := mul_le_mul_of_nonneg_left (hforce s hs) hd.le
  nlinarith [hvol]

/-- Graph node GT-18p#delta-geometry-log-estimates:
on local triangles of width at most one, the actual lapse `L²` bound has exactly
the source's `d B(s) + d² sup|δω|²` powers. -/
theorem gt18p_lapse_L2_small {Λ d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ K ≥ 0, ∀ s ∈ Icc 0 d,
      (∫ u in 0..s, ∫ v in u..d, partialV (CentreExt.centreTriangle 0 d)
        (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) ^ 2) ≤
      K * d * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d +
        K * d ^ 2 * logLapseMax Ω₁ Ω₂ s d ^ 2 := by
  obtain ⟨K, hK, hbound⟩ := gt18p_lapse_L2 hd h
  have hd2 : d ^ 2 ≤ 1 := by nlinarith [mul_self_le_mul_self hd.le hd1]
  have hd4 : d ^ 4 ≤ d ^ 2 := by nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hd2)]
  refine ⟨K, hK, ?_⟩
  intro s hs
  exact (hbound s hs).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd4 hK) (sq_nonneg _)))

/-- Graph node GT-18p#delta-geometry-log-estimates:
on local triangles of width at most one, the actual lapse incoming `L¹` bound has
the source's form `C sqrt(B(s)) + C d sup|δω|`. -/
theorem gt18p_lapse_L1_small {Λ d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ C ≥ 0, ∀ s ∈ Icc 0 d, ∀ p ∈ pastTriangle s d,
      (∫ v in p.1..p.2, |partialV (CentreExt.centreTriangle 0 d)
        (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (p.1, v)|) ≤
      C * Real.sqrt (scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d) +
        C * d * logLapseMax Ω₁ Ω₂ s d := by
  obtain ⟨K, hK, hbound⟩ := gt18p_lapse_L1_sq hd h
  let C := K + 1
  have hC : 0 ≤ C := by dsimp [C]; linarith
  have hC2 : K ≤ C ^ 2 := by dsimp [C]; nlinarith [sq_nonneg K]
  have hd2 : d ^ 2 ≤ 1 := by nlinarith [mul_self_le_mul_self hd.le hd1]
  have hd4 : d ^ 4 ≤ d ^ 2 := by nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hd2)]
  refine ⟨C, hC, ?_⟩
  intro s hs p hp
  let B := scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d
  let M := logLapseMax Ω₁ Ω₂ s d
  have hB : 0 ≤ B := scalarBulk_nonneg h hs
  have hM : 0 ≤ M := logLapseMax_nonneg h hs
  have h₁ := mul_le_mul_of_nonneg_right hd1 (mul_nonneg hK hB)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd4 hK) (sq_nonneg M)
  have h₃ := mul_le_mul_of_nonneg_right hC2 hB
  have h₄ := mul_le_mul_of_nonneg_right hC2 (mul_nonneg (sq_nonneg d) (sq_nonneg M))
  have hroot := Real.sq_sqrt hB
  have hright : 0 ≤ C * Real.sqrt B + C * d * M := by positivity
  have hcross : 0 ≤ (C * Real.sqrt B) * (C * d * M) := by positivity
  have hi := hbound s hs p hp
  have hn : 0 ≤ ∫ v in p.1..p.2, |partialV (CentreExt.centreTriangle 0 d)
      (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (p.1, v)| :=
    intervalIntegral.integral_nonneg_of_forall hp.2.2.1 (fun _ => abs_nonneg _)
  nlinarith

end Gt18p
end CriticalCollapse
