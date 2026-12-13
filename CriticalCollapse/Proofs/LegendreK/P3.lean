module

public import CriticalCollapse.Proofs.Legendre.ODE

/-!
# GT-CT-P3: monotonicity and derivative bound for `P_(-1/2)`

Source: §2.1, GT-CT-P3, L.181–189.
`P = legendreP` (GT-CT-P1, `Proofs/Abel/Legendre.lean`); `P′` is the derivative within
`[1, ∞)` (one-sided at `z = 1`), as in GT-CT-P2 (`gtCtP2_legendreODE`).
Proof (L.186–187): integrate `((z²−1)P′)′ = −¼P` from `1`, where `(z²−1)P′` vanishes.
-/

@[expose] public section

namespace CriticalCollapse.LegendreK

open Real Set MeasureTheory intervalIntegral Filter Topology CriticalCollapse.Abel
  CriticalCollapse.Legendre

/-- `P` is continuous on `[1, ∞)`. -/
lemma continuousOn_legendreP : ContinuousOn legendreP (Ici 1) :=
  gtCtP2_legendreODE.1.continuousOn

/-- `P′(1) = −1/8` (the ODE at `z = 1 P(1) = 1`). -/
lemma derivWithin_legendreP_one : derivWithin legendreP (Ici 1) 1 = -(1 / 8) := by
  have h := (gtCtP2_legendreODE.2 1 le_rfl).1
  rw [legendreP_one] at h
  linarith

/-- L.186: `(z² − 1)P′(z) = −¼∫₁^z P` for `z ≥ 1`. -/
lemma legendreP_integrated {z : ℝ} (hz : 1 ≤ z) :
    (z ^ 2 - 1) * derivWithin legendreP (Ici 1) z = -(1 / 4) * ∫ y in (1 : ℝ)..z, legendreP y := by
  set G : ℝ → ℝ := fun y => (y ^ 2 - 1) * derivWithin legendreP (Ici 1) y with hG
  have hD : ∀ y ∈ Ici (1 : ℝ), HasDerivWithinAt G (-(1 / 4) * legendreP y) (Ici 1) y :=
    fun y hy => (gtCtP2_legendreODE.2 y hy).2
  have hGc : ContinuousOn G (Icc 1 z) := fun y hy =>
    (hD y hy.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hint : IntervalIntegrable (fun y => -(1 / 4) * legendreP y) volume 1 z :=
    ((continuousOn_legendreP.mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc hz).const_mul _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hz hGc
    (fun y hy => (hD y (le_of_lt hy.1)).mono fun t ht => le_of_lt (lt_trans hy.1 ht)) hint
  have hG1 : G 1 = 0 := by simp [hG]
  rw [intervalIntegral.integral_const_mul, hG1, sub_zero] at hFTC
  exact hFTC.symm

/-- `P′ ≤ 0` on `[1, ∞)` (L.186). -/
lemma derivWithin_legendreP_nonpos {z : ℝ} (hz : 1 ≤ z) : derivWithin legendreP (Ici 1) z ≤ 0 := by
  rcases hz.lt_or_eq with hz | rfl
  · have h := legendreP_integrated hz.le
    have hI : 0 ≤ ∫ y in (1 : ℝ)..z, legendreP y :=
      intervalIntegral.integral_nonneg hz.le fun y hy => (legendreP_pos hy.1).le
    have hq : 0 < z ^ 2 - 1 := by nlinarith
    by_contra hc
    push Not at hc
    have : 0 < (z ^ 2 - 1) * derivWithin legendreP (Ici 1) z := mul_pos hq hc
    linarith
  · rw [derivWithin_legendreP_one]; norm_num

/-- `P` is antitone on `[1, ∞)`. -/
lemma antitoneOn_legendreP : AntitoneOn legendreP (Ici 1) := by
  have hC2 := gtCtP2_legendreODE.1
  have hdiff : DifferentiableOn ℝ legendreP (Ici 1) :=
    hC2.differentiableOn (by norm_num)
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1) continuousOn_legendreP ?_ ?_
  · rw [interior_Ici]
    exact fun y hy => (hdiff y (le_of_lt hy)).differentiableAt (Ici_mem_nhds hy)
      |>.differentiableWithinAt
  · rw [interior_Ici]
    intro y hy
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hy)]
    exact derivWithin_legendreP_nonpos (le_of_lt hy)

/-- `P ≤ 1` on `[1, ∞)` (L.186). -/
lemma legendreP_le_one {z : ℝ} (hz : 1 ≤ z) : legendreP z ≤ 1 := by
  have := antitoneOn_legendreP (mem_Ici.2 le_rfl) hz hz
  rwa [legendreP_one] at this

/-- `|P′(z)| ≤ 1/(4(z+1))` on `[1, ∞)` (L.187). -/
lemma abs_derivWithin_legendreP_le {z : ℝ} (hz : 1 ≤ z) :
    |derivWithin legendreP (Ici 1) z| ≤ 1 / (4 * (z + 1)) := by
  rcases hz.lt_or_eq with hz | rfl
  · have h := legendreP_integrated hz.le
    have hI0 : 0 ≤ ∫ y in (1 : ℝ)..z, legendreP y :=
      intervalIntegral.integral_nonneg hz.le fun y hy => (legendreP_pos hy.1).le
    have hI1 : ∫ y in (1 : ℝ)..z, legendreP y ≤ z - 1 := by
      have := intervalIntegral.integral_mono_on hz.le
        ((continuousOn_legendreP.mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc hz.le)
        (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
        (fun y hy => legendreP_le_one hy.1)
      simpa using this
    have hq : 0 < z ^ 2 - 1 := by nlinarith
    have hd := derivWithin_legendreP_nonpos hz.le
    rw [abs_of_nonpos hd]
    have hz1 : 0 < z + 1 := by linarith
    rw [le_div_iff₀ (by positivity)]
    have hzz : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
    -- `-(P′) (z²−1) = ¼∫P ≤ ¼(z−1)`
    have key : -derivWithin legendreP (Ici 1) z * ((z - 1) * (z + 1)) ≤ (1 / 4) * (z - 1) := by
      rw [← hzz]; nlinarith
    have hz0 : 0 < z - 1 := by linarith
    nlinarith
  · rw [derivWithin_legendreP_one]; norm_num

/-- Graph node GT-CT-P3: for every `z ≥ 1`,
`P′(z) ≤ 0`, `0 < P(z) ≤ 1` and `|P′(z)| ≤ 1/(4(z+1)) ≤ 1/8`, where `P = P_(−1/2)` (Laplace form,
`legendreP`) and `P′` is its derivative within `[1, ∞)` (one-sided at `z = 1`). -/
theorem gtCtP3_legendreBounds :
    ∀ z : ℝ, 1 ≤ z →
      derivWithin legendreP (Ici 1) z ≤ 0 ∧ 0 < legendreP z ∧ legendreP z ≤ 1 ∧
        |derivWithin legendreP (Ici 1) z| ≤ 1 / (4 * (z + 1)) ∧
        1 / (4 * (z + 1)) ≤ 1 / 8 := by
  intro z hz
  refine ⟨derivWithin_legendreP_nonpos hz, legendreP_pos hz, legendreP_le_one hz,
    abs_derivWithin_legendreP_le hz, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

end CriticalCollapse.LegendreK
