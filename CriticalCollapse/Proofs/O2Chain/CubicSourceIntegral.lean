module

public import CriticalCollapse.Proofs.O2Chain.QuotientKernel
public import CriticalCollapse.Proofs.O2Chain.QuotientMoments

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, margins for omega):
the cubic source's negative moment leaves a full V power uniformly in n.
The loss is numerical source data, fixed before either endpoint. -/
theorem o2D2_cubicSourceMargin {N q η : ℝ} (hN : 4 ≤ N)
    (hq : (7 / 8 : ℝ) ≤ q) (hη1 : η ≤ 1 / 16) :
    1 ≤ N - 2 - η + (2 * N / (q + 2)) * ((-1 - η) + 1) := by
  have hp : 0 < q + 2 := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hNη := mul_le_mul_of_nonneg_left hη1 hN0
  have hqN : (23 / 8 : ℝ) * (N - 3 - η) ≤ (q + 2) * (N - 3 - η) := by
    gcongr <;> linarith
  have hh : 2 * N * η / (q + 2) ≤ N - 3 - η :=
    (div_le_iff₀ hp).mpr (by nlinarith only [hNη, hqN, hN, hη1])
  have heq : (2 * N / (q + 2)) * ((-1 - η) + 1) = -(2 * N * η / (q + 2)) := by ring
  rw [heq]
  linarith

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J3): the complete
cubic-minimum kernel product has a single global negative-moment bound.
Both omega losses are retained. This is the nontrivial |v|^(-3/2) part;
the s^(-3) part is kept separate so that it carries only its s loss. -/
theorem o2D2_cubicSourceProduct {x s y q N η : ℝ}
    (hx : 0 < x) (hs : 0 < s) (hs1 : s ≤ 1)
    (hy : 0 < y) (hy1 : y ≤ 1) (hη : 0 ≤ η) :
    let X := x ^ (q + 2)
    let T := s ^ (q + 2)
    let Y := y ^ (2 * N - 1)
    (Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2) *
      (T / (T + Y)) * s ^ (-(3 / 2 : ℝ)) * y ^ (-3 * N) *
      (min 1 (Y / T)) ^ 3 * (s ^ (-η) + y ^ (-η)) ≤
      4 * x ^ (-(2 * q + 9 / 2)) * y ^ (N - 2 - η) * s ^ (-1 - η) := by
  intro X T Y
  have hX : 0 < X := Real.rpow_pos_of_pos hx _
  have hT : 0 < T := Real.rpow_pos_of_pos hs _
  have hY : 0 < Y := Real.rpow_pos_of_pos hy _
  have hTY : 0 < T + Y := by positivity
  have hXY : 0 < X + Y := by positivity
  have hsPow : 1 ≤ s ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1 (by linarith)
  have hyPow : 1 ≤ y ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hy1 (by linarith)
  have hlos : s ^ (-η) + y ^ (-η) ≤ 2 * s ^ (-η) * y ^ (-η) := by
    nlinarith [mul_le_mul_of_nonneg_left hsPow (Real.rpow_nonneg hy.le (-η)),
      mul_le_mul_of_nonneg_right hyPow (Real.rpow_nonneg hs.le (-η))]
  have hroot : Real.sqrt (s / x) = s ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hs.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
  have hsEq : s ^ (1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)) = s⁻¹ := by
    rw [← Real.rpow_add hs]
    norm_num [Real.rpow_neg_one]
  have hnum : (Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2) *
      (T / (T + Y)) * s ^ (-(3 / 2 : ℝ)) * y ^ (-3 * N) *
      (min 1 (Y / T)) ^ 3 =
      (x ^ (-(1 / 2 : ℝ)) / (X + Y) ^ 2 * y ^ (-3 * N) * s⁻¹) *
        ((T + Y) * T * (min 1 (Y / T)) ^ 3) := by
    rw [hroot]
    calc
      _ = (x ^ (-(1 / 2 : ℝ)) / (X + Y) ^ 2 * y ^ (-3 * N) *
          (s ^ (1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)))) *
            ((T + Y) * T * (min 1 (Y / T)) ^ 3) := by field_simp
      _ = _ := by rw [hsEq]
  have hden : X ^ 2 ≤ (X + Y) ^ 2 := by gcongr; linarith
  have hsimple : (x ^ (-(1 / 2 : ℝ)) / (X + Y) ^ 2 * y ^ (-3 * N) * s⁻¹) *
        ((T + Y) * T * (min 1 (Y / T)) ^ 3) ≤
      (x ^ (-(1 / 2 : ℝ)) / X ^ 2 * y ^ (-3 * N) * s⁻¹) * (2 * Y ^ 2) := by
    apply mul_le_mul
    · gcongr
    · exact o2D2_kernelCubicMin hT hY.le
    · positivity
    · positivity
  have hxEq : x ^ (-(1 / 2 : ℝ)) / X ^ 2 = x ^ (-(2 * q + 9 / 2)) := by
    dsimp [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
    congr 1
    ring
  have hyEq : Y ^ 2 * y ^ (-3 * N) * y ^ (-η) = y ^ (N - 2 - η) := by
    dsimp [Y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, ← Real.rpow_add hy, ← Real.rpow_add hy]
    congr 1
    ring
  have hsEq2 : s⁻¹ * s ^ (-η) = s ^ (-1 - η) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs]
    congr 1
  rw [hnum]
  calc
    _ ≤ ((x ^ (-(1 / 2 : ℝ)) / X ^ 2 * y ^ (-3 * N) * s⁻¹) * (2 * Y ^ 2)) *
        (2 * s ^ (-η) * y ^ (-η)) := by
      exact mul_le_mul hsimple hlos (by positivity) (by positivity)
    _ = 4 * (x ^ (-(1 / 2 : ℝ)) / X ^ 2) * (Y ^ 2 * y ^ (-3 * N) * y ^ (-η)) *
        (s⁻¹ * s ^ (-η)) := by ring
    _ = _ := by rw [hxEq, hyEq, hsEq2]

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J3 second part):
integrate the entire cubic quotient-source envelope, including both omega
losses, to C B |V| |u|^(-9). The lower endpoint has exactly the matching
power, and C is chosen before all endpoints, amplitudes and source functions.
No integrated source estimate is an input. -/
theorem o2D2_cubicSourceIntegral (N q η K : ℝ)
    (hN : 4 ≤ N) (hq : (7 / 8 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hK : 0 < K) :
    ∃ C > 0, ∀ a x y B : ℝ, 0 < a → a ≤ x → x ≤ 1 → 0 < y → y ≤ 1 →
      K * y ^ (2 * N / (q + 2)) ≤ a → 0 ≤ B →
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc a x) →
      (∀ s ∈ Icc a x,
        let X := x ^ (q + 2)
        let T := s ^ (q + 2)
        let Y := y ^ (2 * N - 1)
        |f s| ≤ B * ((Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2) *
          (T / (T + Y)) * s ^ (-(3 / 2 : ℝ)) * y ^ (-3 * N) *
          (min 1 (Y / T)) ^ 3 * (s ^ (-η) + y ^ (-η)))) →
      (∫ s in a..x, |f s|) ≤ C * B * y * x ^ (-(9 : ℝ)) := by
  obtain ⟨C, hC, hcost⟩ := o2D2_lowerMomentCost (-(2 * q + 9 / 2)) (N - 2 - η)
    (-1 - η) (2 * N / (q + 2)) K (by linarith) (by linarith)
      (o2D2_cubicSourceMargin hN hq hη1) hK
  refine ⟨4 * C, by positivity, ?_⟩
  intro a x y B ha hax hx1 hy hy1 hmatch hB f hf hbound
  have hx : 0 < x := ha.trans_le hax
  have hc : ContinuousOn (fun s : ℝ => s ^ (-1 - η)) (Icc a x) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (ha.trans_le hs.1).ne')
  have hi := (hc.const_mul (B * (4 * x ^ (-(2 * q + 9 / 2)) * y ^ (N - 2 - η)))).intervalIntegrable_of_Icc (μ := volume) hax
  have hpoint (s : ℝ) (hs : s ∈ Icc a x) :
      |f s| ≤ B * (4 * x ^ (-(2 * q + 9 / 2)) * y ^ (N - 2 - η)) * s ^ (-1 - η) := by
    have hh := mul_le_mul_of_nonneg_left
      (o2D2_cubicSourceProduct (N := N) (q := q) hx (ha.trans_le hs.1)
        (hs.2.trans hx1) hy hy1 hη.le) hB
    exact (hbound s hs).trans (by convert hh using 1 <;> ring)
  calc
    _ ≤ ∫ s in a..x, B * (4 * x ^ (-(2 * q + 9 / 2)) * y ^ (N - 2 - η)) * s ^ (-1 - η) :=
      intervalIntegral.integral_mono_on hax (hf.abs.intervalIntegrable_of_Icc hax) hi hpoint
    _ = (4 * B) * (x ^ (-(2 * q + 9 / 2)) * y ^ (N - 2 - η) *
        (∫ s in a..x, s ^ (-1 - η))) := by rw [intervalIntegral.integral_const_mul]; ring
    _ ≤ (4 * B) * (C * y * x ^ (-(9 : ℝ))) :=
      mul_le_mul_of_nonneg_left (hcost a x y ha hax hx1 hy hy1 hmatch) (by positivity)
    _ = _ := by ring

end CriticalCollapse.O2Chain
