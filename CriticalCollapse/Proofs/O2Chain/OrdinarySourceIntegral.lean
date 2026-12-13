module

public import CriticalCollapse.Proofs.O2Chain.QuotientKernel
public import CriticalCollapse.Proofs.O2Chain.QuotientMoments

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J1): the matching-endpoint
part of the ordinary source retains a strict V margin for all n>=4. -/
theorem o2D2_ordinarySourceMargin {N q η : ℝ} (hN : 4 ≤ N)
    (hq : (7 / 8 : ℝ) ≤ q) (hη1 : η ≤ 1 / 16) :
    1 ≤ 4 * N - 2 + (2 * N / (q + 2)) * ((-5 / 2 - η) + 1) := by
  have hp : 0 < q + 2 := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hNη := mul_le_mul_of_nonneg_left hη1 hN0
  have hqN : (23 / 8 : ℝ) * (4 * N - 3) ≤ (q + 2) * (4 * N - 3) := by
    gcongr <;> linarith
  have hh : 2 * N * (3 / 2 + η) / (q + 2) ≤ 4 * N - 3 :=
    (div_le_iff₀ hp).mpr (by nlinarith only [hNη, hqN, hN])
  have heq : (2 * N / (q + 2)) * ((-5 / 2 - η) + 1) =
      -(2 * N * (3 / 2 + η) / (q + 2)) := by ring
  rw [heq]
  linarith

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J1 and J3 first part):
split the damped s^(-3-eta) source into its two global power moments.
No V loss is placed on this borderline source. -/
theorem o2D2_ordinarySourceProduct {x s y q N η : ℝ}
    (hx : 0 < x) (hs : 0 < s) (hy : 0 < y) :
    let X := x ^ (q + 2)
    let T := s ^ (q + 2)
    let Y := y ^ (2 * N - 1)
    (Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2) * s ^ (-3 - η) ≤
      2 * x ^ (-(2 * q + 9 / 2)) *
        (s ^ (2 * q + 3 / 2 - η) + y ^ (4 * N - 2) * s ^ (-5 / 2 - η)) := by
  intro X T Y
  have hX : 0 < X := Real.rpow_pos_of_pos hx _
  have hY : 0 < Y := Real.rpow_pos_of_pos hy _
  have hroot : Real.sqrt (s / x) = s ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hs.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
  have hsEq : s ^ (1 / 2 : ℝ) * s ^ (-3 - η) = s ^ (-5 / 2 - η) := by
    rw [← Real.rpow_add hs]
    congr 1
    ring
  have hnum : (Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2) * s ^ (-3 - η) =
      (x ^ (-(1 / 2 : ℝ)) / (X + Y) ^ 2) * (T + Y) ^ 2 * s ^ (-5 / 2 - η) := by
    rw [hroot]
    calc
      _ = (x ^ (-(1 / 2 : ℝ)) / (X + Y) ^ 2) * (T + Y) ^ 2 *
          (s ^ (1 / 2 : ℝ) * s ^ (-3 - η)) := by field_simp
      _ = _ := by rw [hsEq]
  have hxEq : x ^ (-(1 / 2 : ℝ)) / X ^ 2 = x ^ (-(2 * q + 9 / 2)) := by
    dsimp [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
    congr 1
    ring
  have hsEq2 : T ^ 2 * s ^ (-5 / 2 - η) = s ^ (2 * q + 3 / 2 - η) := by
    dsimp [T]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    congr 1
    ring
  have hyEq : Y ^ 2 = y ^ (4 * N - 2) := by
    dsimp [Y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    congr 1
    ring
  rw [hnum]
  calc
    _ ≤ (x ^ (-(1 / 2 : ℝ)) / X ^ 2) * (2 * T ^ 2 + 2 * Y ^ 2) * s ^ (-5 / 2 - η) := by
      gcongr
      · linarith
      · exact o2D2_kernelSquare T Y
    _ = 2 * (x ^ (-(1 / 2 : ℝ)) / X ^ 2) *
        (T ^ 2 * s ^ (-5 / 2 - η) + Y ^ 2 * s ^ (-5 / 2 - η)) := by ring
    _ = _ := by rw [hxEq, hsEq2, hyEq]

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J1 and J3 first part):
the full ordinary source integrates to C B (|u|^(-2-eta)+|V||u|^(-9)).
The refined s loss is integrated internally; no final integral bound or
extra |V| loss is assumed. C precedes endpoints, amplitude and source. -/
theorem o2D2_ordinarySourceIntegral (N q η K : ℝ)
    (hN : 4 ≤ N) (hq : (7 / 8 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1 / 16) (hK : 0 < K) :
    ∃ C > 0, ∀ a x y B : ℝ, 0 < a → a ≤ x → x ≤ 1 → 0 < y → y ≤ 1 →
      K * y ^ (2 * N / (q + 2)) ≤ a → 0 ≤ B →
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc a x) →
      (∀ s ∈ Icc a x,
        let X := x ^ (q + 2)
        let T := s ^ (q + 2)
        let Y := y ^ (2 * N - 1)
        |f s| ≤ B * (Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2) * s ^ (-3 - η)) →
      (∫ s in a..x, |f s|) ≤ C * B * (x ^ (-2 - η) + y * x ^ (-(9 : ℝ))) := by
  let p := 2 * q + 3 / 2 - η
  let A := -(2 * q + 9 / 2)
  have hp : -1 < p := by dsimp [p]; linarith
  have hp0 : 0 < p + 1 := by linarith
  let P := 1 / (p + 1)
  have hP : 0 < P := by dsimp [P]; positivity
  obtain ⟨C, hC, hcost⟩ := o2D2_lowerMomentCost A (4 * N - 2) (-5 / 2 - η)
    (2 * N / (q + 2)) K (by linarith) (by dsimp [A]; linarith)
      (o2D2_ordinarySourceMargin hN hq hη1) hK
  refine ⟨2 * (P + C), by positivity, ?_⟩
  intro a x y B ha hax hx1 hy hy1 hmatch hB f hf hbound
  have hx : 0 < x := ha.trans_le hax
  have hcont (t : ℝ) : ContinuousOn (fun s : ℝ => s ^ t) (Icc a x) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (ha.trans_le hs.1).ne')
  have hint (t : ℝ) := (hcont t).intervalIntegrable_of_Icc (μ := volume) hax
  have hpoint (s : ℝ) (hs : s ∈ Icc a x) :
      |f s| ≤ (2 * B) * x ^ A * (s ^ p + y ^ (4 * N - 2) * s ^ (-5 / 2 - η)) := by
    have hh := mul_le_mul_of_nonneg_left
      (o2D2_ordinarySourceProduct (q := q) (N := N) (η := η) hx (ha.trans_le hs.1) hy) hB
    exact (hbound s hs).trans (by convert hh using 1 <;> (try dsimp only [A, p]) <;> ring)
  have hi := ((hint p).add ((hint (-5 / 2 - η)).const_mul (y ^ (4 * N - 2)))).const_mul ((2 * B) * x ^ A)
  have hupper : (∫ s in a..x, |f s|) ≤ (2 * B) *
      (x ^ A * (∫ s in a..x, s ^ p) +
        x ^ A * y ^ (4 * N - 2) * (∫ s in a..x, s ^ (-5 / 2 - η))) := by
    calc
      _ ≤ ∫ s in a..x, (2 * B) * x ^ A * (s ^ p + y ^ (4 * N - 2) * s ^ (-5 / 2 - η)) :=
        intervalIntegral.integral_mono_on hax (hf.abs.intervalIntegrable_of_Icc hax) hi hpoint
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hint p) ((hint _).const_mul _), intervalIntegral.integral_const_mul]
        ring
  have hfirst : x ^ A * (∫ s in a..x, s ^ p) ≤ P * x ^ (-2 - η) := by
    calc
      _ ≤ x ^ A * (x ^ (p + 1) / (p + 1)) := by gcongr; exact o2D2_positiveMoment ha hp
      _ = P * x ^ (-2 - η) := by
        have he : -2 - η = A + (p + 1) := by dsimp [A, p]; ring
        rw [he, Real.rpow_add hx A (p + 1)]
        dsimp [P]
        ring
  have hsum := add_le_add hfirst (hcost a x y ha hax hx1 hy hy1 hmatch)
  calc
    _ ≤ (2 * B) * (P * x ^ (-2 - η) + C * y * x ^ (-(9 : ℝ))) :=
      hupper.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ ≤ (2 * B) * ((P + C) * (x ^ (-2 - η) + y * x ^ (-(9 : ℝ)))) := by
      gcongr
      nlinarith [mul_nonneg hP.le (show 0 ≤ y * x ^ (-(9 : ℝ)) by positivity),
        mul_nonneg hC.le (show 0 ≤ x ^ (-2 - η) by positivity)]
    _ = _ := by ring

end CriticalCollapse.O2Chain
