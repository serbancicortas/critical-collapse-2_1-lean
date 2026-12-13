module

public import CriticalCollapse.Proofs.P52gData2.EdgeBounds

@[expose] public section

namespace CriticalCollapse.P52gData

open Set

/-- Graph node P52G-DATAR (P52-GAPS L.157): the maximum argument for the
linear radius system, with the coefficient errors absorbed on an edge of
length at most one. All derivatives are taken within that edge. -/
theorem datar_system_bound {q p a b : ℝ → ℝ} {T A B : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsmall : A + B ≤ 1 / 2)
    (hq : DifferentiableOn ℝ q (Icc 0 T))
    (hp : DifferentiableOn ℝ p (Icc 0 T))
    (hqd : ∀ x ∈ Icc 0 T, derivWithin q (Icc 0 T) x = p x)
    (hpd : ∀ x ∈ Icc 0 T, derivWithin p (Icc 0 T) x = a x * p x - b x * q x)
    (ha : ∀ x ∈ Icc 0 T, |a x| ≤ A)
    (hb : ∀ x ∈ Icc 0 T, |b x| ≤ B) :
    ∀ x ∈ Icc 0 T,
      |p x| ≤ 2 * (|p 0| + B * |q 0|) ∧
      |q x - q 0| ≤ (2 * (|p 0| + B * |q 0|)) * x ∧
      |p x - p 0| ≤
        (A * (2 * (|p 0| + B * |q 0|)) +
          B * (|q 0| + 2 * (|p 0| + B * |q 0|))) * x := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ hp.continuousOn.abs
  let P := |p z|
  have hP : 0 ≤ P := abs_nonneg _
  have hpb : ∀ x ∈ Icc 0 T, |p x| ≤ P := fun x hx => hmax hx
  have hqinc : ∀ x ∈ Icc 0 T, |q x - q 0| ≤ P * x := by
    intro x hx
    have hh := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_derivWithin_le hq
      (fun y hy => by rw [hqd y hy, Real.norm_eq_abs]; exact hpb y hy)
      h0 hx
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] using hh
  have hqb : ∀ x ∈ Icc 0 T, |q x| ≤ |q 0| + P := by
    intro x hx
    have hh := abs_sub_abs_le_abs_sub (q x) (q 0)
    have hi := hqinc x hx
    have hx1 := hx.2.trans hT1
    nlinarith [mul_le_mul_of_nonneg_left hx1 hP]
  have hpdb : ∀ x ∈ Icc 0 T,
      |derivWithin p (Icc 0 T) x| ≤ A * P + B * (|q 0| + P) := by
    intro x hx
    rw [hpd x hx]
    calc
      |a x * p x - b x * q x| ≤ |a x * p x| + |b x * q x| := abs_sub _ _
      _ = |a x| * |p x| + |b x| * |q x| := by rw [abs_mul, abs_mul]
      _ ≤ A * P + B * (|q 0| + P) := add_le_add
        (mul_le_mul (ha x hx) (hpb x hx) (abs_nonneg _) hA)
        (mul_le_mul (hb x hx) (hqb x hx) (abs_nonneg _) hB)
  have hpinc : ∀ x ∈ Icc 0 T,
      |p x - p 0| ≤ (A * P + B * (|q 0| + P)) * x := by
    intro x hx
    have hh := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_derivWithin_le hp
      (fun y hy => by rw [Real.norm_eq_abs]; exact hpdb y hy)
      h0 hx
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] using hh
  have hPbound : P ≤ 2 * (|p 0| + B * |q 0|) := by
    have hi := hpinc z hz
    have hz1 := hz.2.trans hT1
    have hpos : 0 ≤ A * P + B * (|q 0| + P) := by positivity
    have htriangle := abs_sub_abs_le_abs_sub (p z) (p 0)
    have hs := mul_le_mul_of_nonneg_right hsmall hP
    dsimp [P] at *
    nlinarith [mul_le_mul_of_nonneg_left hz1 hpos]
  intro x hx
  refine ⟨(hpb x hx).trans hPbound,
    (hqinc x hx).trans (mul_le_mul_of_nonneg_right hPbound hx.1), ?_⟩
  apply (hpinc x hx).trans
  apply mul_le_mul_of_nonneg_right _ hx.1
  exact add_le_add (mul_le_mul_of_nonneg_left hPbound hA)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hPbound) hB)

/-- Graph node P52G-DATAR (P52-GAPS L.157): after absorption, the radius
system with coefficients of sizes `L t` and `L² t²` has its expected weighted
bound and its first derivative increment gains a second factor of `t`. -/
theorem datar_scaled_system_bound {q p a b : ℝ → ℝ} {T ε t L K : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hε : 0 ≤ ε) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hsmall : (L + L ^ 2) * t ≤ 1 / 2)
    (hq : DifferentiableOn ℝ q (Icc 0 T))
    (hp : DifferentiableOn ℝ p (Icc 0 T))
    (hqd : ∀ x ∈ Icc 0 T, derivWithin q (Icc 0 T) x = p x)
    (hpd : ∀ x ∈ Icc 0 T, derivWithin p (Icc 0 T) x = a x * p x - b x * q x)
    (ha : ∀ x ∈ Icc 0 T, |a x| ≤ L * t)
    (hb : ∀ x ∈ Icc 0 T, |b x| ≤ L ^ 2 * t ^ 2)
    (hq0 : |q 0| ≤ ε) (hp0 : |p 0| ≤ K * ε * t) :
    ∀ x ∈ Icc 0 T,
      |p x| ≤ (2 * (K + L ^ 2)) * ε * t ∧
      |q x - q 0| ≤ (2 * (K + L ^ 2)) * ε * t * x ∧
      |p x - p 0| ≤
        (L * (2 * (K + L ^ 2)) + L ^ 2 * (1 + 2 * (K + L ^ 2))) *
          ε * t ^ 2 * x := by
  let D := 2 * (K + L ^ 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have htt : t ^ 2 ≤ t := by nlinarith
  have hs : L * t + L ^ 2 * t ^ 2 ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_left htt (sq_nonneg L)
    nlinarith
  have hbase := datar_system_bound hT hT1 (mul_nonneg hL ht)
    (mul_nonneg (sq_nonneg L) (sq_nonneg t)) hs hq hp hqd hpd ha hb
  have hinit : 2 * (|p 0| + L ^ 2 * t ^ 2 * |q 0|) ≤ D * ε * t := by
    have hq' := mul_le_mul_of_nonneg_left hq0
      (mul_nonneg (sq_nonneg L) (sq_nonneg t))
    have ht' := mul_le_mul_of_nonneg_left htt (mul_nonneg (sq_nonneg L) hε)
    dsimp [D]
    nlinarith
  intro x hx
  obtain ⟨hpb, hqi, hpi⟩ := hbase x hx
  have hpb' := hpb.trans hinit
  have hqi' := hqi.trans (mul_le_mul_of_nonneg_right hinit hx.1)
  refine ⟨hpb', hqi', hpi.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ hx.1
  have htD := mul_le_mul_of_nonneg_left ht1 (mul_nonneg hD hε)
  have hr : |q 0| + 2 * (|p 0| + L ^ 2 * t ^ 2 * |q 0|) ≤ (1 + D) * ε := by
    nlinarith
  have ha' := mul_le_mul_of_nonneg_left hinit (mul_nonneg hL ht)
  have hb' := mul_le_mul_of_nonneg_left hr
    (mul_nonneg (sq_nonneg L) (sq_nonneg t))
  change _ ≤ (L * D + L ^ 2 * (1 + D)) * ε * t ^ 2
  nlinarith

end CriticalCollapse.P52gData
