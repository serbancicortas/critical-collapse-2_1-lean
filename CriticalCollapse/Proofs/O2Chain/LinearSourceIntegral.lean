module

public import CriticalCollapse.Proofs.O2Chain.CubicSourceIntegral

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J2): the lower-endpoint
moment retains a full V power, including both refined losses. -/
theorem o2D2_linearSourceMargin {N q η : ℝ} (hN : 4 ≤ N)
    (hq : (7 / 8 : ℝ) ≤ q) (hη1 : η ≤ 1 / 16) :
    1 ≤ 3 * N - 2 - η + (2 * N / (q + 2)) * ((-2 - η) + 1) := by
  have hp : 0 < q + 2 := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hNη := mul_le_mul_of_nonneg_left hη1 hN0
  have hqN : (23 / 8 : ℝ) * (3 * N - 3 - η) ≤
      (q + 2) * (3 * N - 3 - η) := by gcongr <;> linarith
  have hh : 2 * N * (1 + η) / (q + 2) ≤ 3 * N - 3 - η :=
    (div_le_iff₀ hp).mpr (by nlinarith only [hNη, hqN, hN, hη1])
  have heq : (2 * N / (q + 2)) * ((-2 - η) + 1) =
      -(2 * N * (1 + η) / (q + 2)) := by ring
  rw [heq]
  linarith

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J2): cancel the full
linear minimum against the kernel, retaining both refined losses. -/
theorem o2D2_linearSourceProduct {x s y q N η : ℝ}
    (hx : 0 < x) (hs : 0 < s) (hs1 : s ≤ 1)
    (hy : 0 < y) (hy1 : y ≤ 1) (hη : 0 ≤ η) :
    let X := x ^ (q + 2)
    let T := s ^ (q + 2)
    let Y := y ^ (2 * N - 1)
    (Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2) *
      s ^ (-(5 / 2 : ℝ)) * y ^ (-N) * min 1 (Y / T) *
      (s ^ (-η) + y ^ (-η)) ≤
      4 * x ^ (-(2 * q + 9 / 2)) *
        (y ^ (N - 1 - η) * s ^ (q - η) +
          y ^ (3 * N - 2 - η) * s ^ (-2 - η)) := by
  intro X T Y
  have hX : 0 < X := Real.rpow_pos_of_pos hx _
  have hT : 0 < T := Real.rpow_pos_of_pos hs _
  have hY : 0 < Y := Real.rpow_pos_of_pos hy _
  have hsPow : 1 ≤ s ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1 (by linarith)
  have hyPow : 1 ≤ y ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hy1 (by linarith)
  have hlos : s ^ (-η) + y ^ (-η) ≤ 2 * s ^ (-η) * y ^ (-η) := by
    nlinarith [mul_le_mul_of_nonneg_left hsPow (Real.rpow_nonneg hy.le (-η)),
      mul_le_mul_of_nonneg_right hyPow (Real.rpow_nonneg hs.le (-η))]
  have hroot : Real.sqrt (s / x) = s ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hs.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
  have hsEq : s ^ (1 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ)) = s ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  have hnum : (Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2) *
      s ^ (-(5 / 2 : ℝ)) * y ^ (-N) * min 1 (Y / T) =
      (x ^ (-(1 / 2 : ℝ)) / (X + Y) ^ 2 * y ^ (-N) * s ^ (-(2 : ℝ))) *
        ((T + Y) ^ 2 * min 1 (Y / T)) := by
    rw [hroot]
    calc
      _ = (x ^ (-(1 / 2 : ℝ)) / (X + Y) ^ 2 * y ^ (-N) *
          (s ^ (1 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ)))) *
            ((T + Y) ^ 2 * min 1 (Y / T)) := by field_simp
      _ = _ := by rw [hsEq]
  have hsimple :
      (x ^ (-(1 / 2 : ℝ)) / (X + Y) ^ 2 * y ^ (-N) * s ^ (-(2 : ℝ))) *
        ((T + Y) ^ 2 * min 1 (Y / T)) ≤
      (x ^ (-(1 / 2 : ℝ)) / X ^ 2 * y ^ (-N) * s ^ (-(2 : ℝ))) *
        (2 * (T * Y + Y ^ 2)) := by
    apply mul_le_mul
    · gcongr; linarith
    · exact o2D2_kernelLinearMin hT hY.le
    · positivity
    · positivity
  have hxEq : x ^ (-(1 / 2 : ℝ)) / X ^ 2 = x ^ (-(2 * q + 9 / 2)) := by
    dsimp [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
    congr 1; ring
  have hyEq : Y * y ^ (-N) * y ^ (-η) = y ^ (N - 1 - η) := by
    dsimp [Y]
    rw [← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; ring
  have hyEq2 : Y ^ 2 * y ^ (-N) * y ^ (-η) = y ^ (3 * N - 2 - η) := by
    dsimp [Y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, ← Real.rpow_add hy,
      ← Real.rpow_add hy]; congr 1; ring
  have hsEq2 : T * s ^ (-(2 : ℝ)) * s ^ (-η) = s ^ (q - η) := by
    dsimp [T]
    rw [← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring
  have hsEq3 : s ^ (-(2 : ℝ)) * s ^ (-η) = s ^ (-2 - η) := by
    rw [← Real.rpow_add hs]; congr 1
  rw [hnum]
  calc
    _ ≤ ((x ^ (-(1 / 2 : ℝ)) / X ^ 2 * y ^ (-N) * s ^ (-(2 : ℝ))) *
        (2 * (T * Y + Y ^ 2))) * (2 * s ^ (-η) * y ^ (-η)) :=
      mul_le_mul hsimple hlos (by positivity) (by positivity)
    _ = 4 * (x ^ (-(1 / 2 : ℝ)) / X ^ 2) *
        ((Y * y ^ (-N) * y ^ (-η)) * (T * s ^ (-(2 : ℝ)) * s ^ (-η)) +
          (Y ^ 2 * y ^ (-N) * y ^ (-η)) * (s ^ (-(2 : ℝ)) * s ^ (-η))) := by ring
    _ = _ := by rw [hxEq, hyEq, hyEq2, hsEq2, hsEq3]

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J2): integrate the entire
linear-minimum source to C B |V| |u|^(-9). C is fixed before the matching
endpoint, both coordinates, amplitude and source. -/
theorem o2D2_linearSourceIntegral (N q η K : ℝ)
    (hN : 4 ≤ N) (hq : (7 / 8 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1 / 16) (hK : 0 < K) :
    ∃ C > 0, ∀ a x y B : ℝ, 0 < a → a ≤ x → x ≤ 1 → 0 < y → y ≤ 1 →
      K * y ^ (2 * N / (q + 2)) ≤ a → 0 ≤ B →
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc a x) →
      (∀ s ∈ Icc a x,
        let X := x ^ (q + 2)
        let T := s ^ (q + 2)
        let Y := y ^ (2 * N - 1)
        |f s| ≤ B * ((Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2) *
          s ^ (-(5 / 2 : ℝ)) * y ^ (-N) * min 1 (Y / T) *
          (s ^ (-η) + y ^ (-η)))) →
      (∫ s in a..x, |f s|) ≤ C * B * y * x ^ (-(9 : ℝ)) := by
  let A := -(2 * q + 9 / 2)
  obtain ⟨C1, hC1, hcost1⟩ := o2D2_upperMomentCost A (N - 1 - η) (q - η)
    (by linarith) (by dsimp [A]; linarith) (by linarith)
  obtain ⟨C2, hC2, hcost2⟩ := o2D2_lowerMomentCost A (3 * N - 2 - η)
    (-2 - η) (2 * N / (q + 2)) K (by linarith) (by dsimp [A]; linarith)
      (o2D2_linearSourceMargin hN hq hη1) hK
  refine ⟨4 * (C1 + C2), by positivity, ?_⟩
  intro a x y B ha hax hx1 hy hy1 hmatch hB f hf hbound
  have hx : 0 < x := ha.trans_le hax
  have hcont (t : ℝ) : ContinuousOn (fun s : ℝ => s ^ t) (Icc a x) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (ha.trans_le hs.1).ne')
  have hint (t : ℝ) := (hcont t).intervalIntegrable_of_Icc (μ := volume) hax
  have hpoint (s : ℝ) (hs : s ∈ Icc a x) :
      |f s| ≤ (4 * B) * x ^ A *
        (y ^ (N - 1 - η) * s ^ (q - η) + y ^ (3 * N - 2 - η) * s ^ (-2 - η)) := by
    have hh := mul_le_mul_of_nonneg_left
      (o2D2_linearSourceProduct (q := q) (N := N) hx (ha.trans_le hs.1)
        (hs.2.trans hx1) hy hy1 hη) hB
    exact (hbound s hs).trans (by convert hh using 1 <;> ring)
  have hi := (((hint (q - η)).const_mul (y ^ (N - 1 - η))).add
    ((hint (-2 - η)).const_mul (y ^ (3 * N - 2 - η)))).const_mul ((4 * B) * x ^ A)
  calc
    _ ≤ ∫ s in a..x, (4 * B) * x ^ A *
        (y ^ (N - 1 - η) * s ^ (q - η) + y ^ (3 * N - 2 - η) * s ^ (-2 - η)) :=
      intervalIntegral.integral_mono_on hax (hf.abs.intervalIntegrable_of_Icc hax) hi hpoint
    _ = (4 * B) * (x ^ A * y ^ (N - 1 - η) * (∫ s in a..x, s ^ (q - η)) +
        x ^ A * y ^ (3 * N - 2 - η) * (∫ s in a..x, s ^ (-2 - η))) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hint _).const_mul _) ((hint _).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    _ ≤ (4 * B) * (C1 * y * x ^ (-(9 : ℝ)) + C2 * y * x ^ (-(9 : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add (hcost1 a x y ha hax hx1 hy hy1)
        (hcost2 a x y ha hax hx1 hy hy1 hmatch)) (by positivity)
    _ = _ := by ring

end CriticalCollapse.O2Chain
