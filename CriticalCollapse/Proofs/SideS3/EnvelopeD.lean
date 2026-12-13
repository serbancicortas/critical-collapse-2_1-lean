module

public import CriticalCollapse.Proofs.SideS2.C1
public import CriticalCollapse.Proofs.D1K0.FirstOrder

/-! # Slice maxima and the D part of C3X-WL
Source: L.212–231. Coordinates are `(ρ,t)`.
The closed triangle `sideTriangle (t-ρ) (2*ρ)` is precisely Π(ρ,t).
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK
  CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.D1K0

/-- The slice maximum `h_x(σ) u ∈ [-1,1]`.
For `0 ≤ σ ≤ ρ` this is `max {|H(σ,τ)| : |τ-t| ≤ ρ-σ}`. -/
noncomputable def sliceMax (H : ℝ × ℝ → ℝ) (ρ t σ : ℝ) : ℝ :=
  sSup ((fun u : ℝ => |H (σ, t + (ρ - σ) * u)|) '' Icc (-1) 1)

/-- Graph node C3X-WL (L.212): every normalised slice point lies in Π(x). -/
lemma slice_mem {ρ t σ u : ℝ} (hσ : σ ∈ Icc 0 ρ) (hu : u ∈ Icc (-1) 1) :
    (σ, t + (ρ - σ) * u) ∈ sideTriangle (t - ρ) (2 * ρ) := by
  have hm := mul_le_mul_of_nonneg_left hu.1 (sub_nonneg.mpr hσ.2)
  have hp := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hσ.2)
  exact ⟨hσ.1, by linarith [hσ.2], by linarith, by linarith⟩

/-- Graph node C3X-WL (L.212): the maximum bounds each slice value. -/
lemma le_sliceMax {H : ℝ × ℝ → ℝ} {ρ t σ u : ℝ}
    (hH : ContinuousOn H (sideTriangle (t - ρ) (2 * ρ)))
    (hσ : σ ∈ Icc 0 ρ) (hu : u ∈ Icc (-1) 1) :
    |H (σ, t + (ρ - σ) * u)| ≤ sliceMax H ρ t σ := by
  exact le_csSup (isCompact_Icc.bddAbove_image
    ((hH.comp (by fun_prop) (fun v hv => slice_mem hσ hv)).abs))
    (mem_image_of_mem _ hu)

/-- Graph node C3X-WL (L.212): slice maxima are nonnegative. -/
lemma sliceMax_nonneg {H : ℝ × ℝ → ℝ} {ρ t σ : ℝ}
    (hH : ContinuousOn H (sideTriangle (t - ρ) (2 * ρ)))
    (hσ : σ ∈ Icc 0 ρ) : 0 ≤ sliceMax H ρ t σ :=
  (abs_nonneg _).trans (le_sliceMax hH hσ (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num))

/-- Graph node C3X-WL (L.212): the slice maximum is continuous on `[0,ρ]`. -/
lemma continuousOn_sliceMax {H : ℝ × ℝ → ℝ} {ρ t : ℝ} (hρ : 0 ≤ ρ)
    (hH : ContinuousOn H (sideTriangle (t - ρ) (2 * ρ))) :
    ContinuousOn (sliceMax H ρ t) (Icc 0 ρ) := by
  let K : ℝ × ℝ → ℝ := fun q => H (sideProject (t - ρ) (2 * ρ) q)
  have hK : Continuous K := hH.comp_continuous (continuous_sideProject _ _)
    (fun q => sideProject_mem (by linarith) q)
  have hc : Continuous (sliceMax K ρ t) :=
    isCompact_Icc.continuous_sSup (by
      change Continuous (fun q : ℝ × ℝ => |K (q.1, t + (ρ - q.1) * q.2)|)
      fun_prop)
  apply hc.continuousOn.congr
  intro σ hσ
  unfold sliceMax
  congr 1
  apply image_congr
  intro u hu
  simp only [K, sideProject_eq_self (slice_mem hσ hu)]

/-- Graph node C3X-WL (L.212): the maximum controls the two endpoints of a slice. -/
lemma endpoints_le_sliceMax {H : ℝ × ℝ → ℝ} {ρ t σ : ℝ}
    (hH : ContinuousOn H (sideTriangle (t - ρ) (2 * ρ))) (hσ : σ ∈ Icc 0 ρ) :
    |H (σ, t + ρ - σ)| ≤ sliceMax H ρ t σ ∧
    |H (σ, t - ρ + σ)| ≤ sliceMax H ρ t σ := by
  constructor
  · have he : t+(ρ-σ)*1 = t+ρ-σ := by ring
    simpa only [he] using le_sliceMax hH hσ (show (1:ℝ) ∈ Icc (-1) 1 by norm_num)
  · have he : t+(ρ-σ)*(-1) = t-ρ+σ := by ring
    simpa only [he] using le_sliceMax hH hσ (show (-1:ℝ) ∈ Icc (-1) 1 by norm_num)

/-- Graph node C3X-WL (L.215, L.231): the two within-domain derivatives of D
are bounded by the integral of the slice maximum, using only continuity on Π(x). -/
theorem c3xWL_d {H : ℝ × ℝ → ℝ} {ρ t : ℝ} (hρ : 0 < ρ)
    (hH : ContinuousOn H (sideTriangle (t - ρ) (2 * ρ))) :
    |partialU (sideTriangle (t - ρ) (2 * ρ)) (sideD H) (ρ,t)| ≤
        ∫ σ in (0 : ℝ)..ρ, sliceMax H ρ t σ ∧
    |partialV (sideTriangle (t - ρ) (2 * ρ)) (sideD H) (ρ,t)| ≤
        ∫ σ in (0 : ℝ)..ρ, sliceMax H ρ t σ := by
  have hx : (ρ,t) ∈ sideTriangle (t - ρ) (2 * ρ) :=
    ⟨hρ.le, by linarith, by linarith, by linarith⟩
  have hm := (continuousOn_sliceMax hρ.le hH).intervalIntegrable_of_Icc (μ := volume) hρ.le
  have hP : ContinuousOn (fun σ => H (σ, t + ρ - σ)) (Icc 0 ρ) :=
    hH.comp (by fun_prop) (fun σ hσ => (lines_mem hx (by rwa [uIcc_of_le hρ.le])).1)
  have hM : ContinuousOn (fun σ => H (σ, t - ρ + σ)) (Icc 0 ρ) :=
    hH.comp (by fun_prop) (fun σ hσ => (lines_mem hx (by rwa [uIcc_of_le hρ.le])).2)
  have key : ∀ s : ℝ, |s| ≤ 1 →
      |(1 / 2) * ∫ σ in (0 : ℝ)..ρ, (H (σ, t + ρ - σ) + s * H (σ, t - ρ + σ))| ≤
        ∫ σ in (0 : ℝ)..ρ, sliceMax H ρ t σ := by
    intro s hs
    have hi : IntervalIntegrable (fun σ => H (σ, t + ρ - σ) + s * H (σ, t - ρ + σ)) volume 0 ρ :=
      (hP.add (continuousOn_const.mul hM)).intervalIntegrable_of_Icc (μ := volume) hρ.le
    have hb : (∫ σ in (0 : ℝ)..ρ, |H (σ, t + ρ - σ) + s * H (σ, t - ρ + σ)|) ≤
        ∫ σ in (0 : ℝ)..ρ, 2 * sliceMax H ρ t σ := by
      apply intervalIntegral.integral_mono_on hρ.le hi.abs (hm.const_mul 2)
      intro σ hσ
      have he := endpoints_le_sliceMax hH hσ
      calc
        _ ≤ |H (σ, t + ρ - σ)| + |s| * |H (σ, t - ρ + σ)| := by
          rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ sliceMax H ρ t σ + 1 * sliceMax H ρ t σ := by
          gcongr
          exact he.1
          exact he.2
        _ = _ := by ring
    rw [intervalIntegral.integral_const_mul] at hb
    have ha := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun σ =>
      H (σ, t + ρ - σ) + s * H (σ, t - ρ + σ)) hρ.le
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith
  rw [gtCtD1_k0_partialU (t - ρ) (by linarith) hH hx,
    gtCtD1_k0_partialV (t - ρ) (by linarith) hH hx]
  exact ⟨by simpa using key 1 (by norm_num), by simpa [sub_eq_add_neg] using key (-1) (by norm_num)⟩

end CriticalCollapse.SideS3
