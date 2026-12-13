module

public import CriticalCollapse.Proofs.ExtOwnerB.EnergyIntegrals

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA4, square-sum step (P51-P52-IMPROVE
section 4.1): the complete finite commutator source is bounded in the
weighted square integral, retaining every lower-order term. -/
theorem rectangle_source_square_sum {a b V B : ℝ} {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (X F : ℝ × ℝ → ℝ) (f g : ι → ℝ × ℝ → ℝ)
    (A D : ι → ℝ) (hab : a ≤ b) (hV : 0 ≤ V)
    (hX : ContinuousOn X (Icc a b ×ˢ Icc 0 V))
    (hF : ContinuousOn F (Icc a b ×ˢ Icc 0 V))
    (hf : ∀ j ∈ s, ContinuousOn (f j) (Icc a b ×ˢ Icc 0 V))
    (hg : ∀ j ∈ s, ContinuousOn (g j) (Icc a b ×ˢ Icc 0 V))
    (heq : ∀ p ∈ Icc a b ×ˢ Icc 0 V, X p = F p-∑ j ∈ s, c j*(f j p+g j p))
    (hFbound : (∫ u in a..b, ∫ v in 0..V, |u| *(F (u,v))^2) ≤ B)
    (hfbound : ∀ j ∈ s, (∫ u in a..b, ∫ v in 0..V, |u| *(f j (u,v))^2) ≤ A j)
    (hgbound : ∀ j ∈ s, (∫ u in a..b, ∫ v in 0..V, |u| *(g j (u,v))^2) ≤ D j) :
    (∫ u in a..b, ∫ v in 0..V, |u| *(X (u,v))^2) ≤
      2*B+4*(s.card:ℝ)*(∑ j ∈ s, (c j)^2*(A j+D j)) := by
  let R := Icc a b ×ˢ Icc 0 V
  let W := fun p : ℝ × ℝ => |p.1| *(F p)^2
  let Z := fun j (p : ℝ × ℝ) => (c j)^2*(|p.1| *(f j p)^2+|p.1| *(g j p)^2)
  have hW : ContinuousOn W R := continuous_fst.abs.continuousOn.mul (hF.pow 2)
  have hZ : ∀ j ∈ s, ContinuousOn (Z j) R := fun j hj => continuousOn_const.mul
    ((continuous_fst.abs.continuousOn.mul ((hf j hj).pow 2)).add
      (continuous_fst.abs.continuousOn.mul ((hg j hj).pow 2)))
  have hsum : ContinuousOn (fun p => ∑ j ∈ s, Z j p) R := continuousOn_finsetSum _ hZ
  have hp : ∀ p ∈ R, |p.1| *(X p)^2 ≤ 2*W p+4*(s.card:ℝ)*(∑ j ∈ s, Z j p) := by
    intro p hp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun j => c j*(f j p+g j p))
    simp only [one_mul,one_pow,Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hs : (∑ j ∈ s, (c j*(f j p+g j p))^2) ≤ ∑ j ∈ s, 2*(c j)^2*((f j p)^2+(g j p)^2) := by
      apply Finset.sum_le_sum
      intro j _
      have hh := sq_nonneg (f j p-g j p)
      nlinarith [mul_nonneg (sq_nonneg (c j)) hh]
    have hsq : (X p)^2 ≤ 2*(F p)^2+4*(s.card:ℝ)*(∑ j ∈ s, (c j)^2*((f j p)^2+(g j p)^2)) := by
      rw [heq p hp]
      have hh := sq_nonneg (F p+(∑ j ∈ s, c j*(f j p+g j p)))
      have hc := mul_le_mul_of_nonneg_left hs (show 0 ≤ (s.card:ℝ) by positivity)
      have hsum2 : (∑ j ∈ s, 2*(c j)^2*((f j p)^2+(g j p)^2)) =
          2*(∑ j ∈ s, (c j)^2*((f j p)^2+(g j p)^2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hsum2] at hc
      nlinarith
    have hh := mul_le_mul_of_nonneg_left hsq (abs_nonneg p.1)
    apply hh.trans_eq
    dsimp only [W,Z]
    rw [mul_add,Finset.mul_sum]
    congr 1
    · ring
    · rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
  have hh := rectangle_integral_mono hab hV
    (continuous_fst.abs.continuousOn.mul (hX.pow 2))
    ((continuousOn_const.mul hW).add (continuousOn_const.mul hsum)) hp
  change (∫ u in a..b, ∫ v in 0..V, |u| *(X (u,v))^2) ≤
    ∫ u in a..b, ∫ v in 0..V, 2*W (u,v)+4*(s.card:ℝ)*(∑ j ∈ s, Z j (u,v)) at hh
  have hadd := rectangle_integral_add (f := fun p => 2*W p)
    (g := fun p => 4*(s.card:ℝ)*(∑ j ∈ s, Z j p)) hab hV (continuousOn_const.mul hW) (continuousOn_const.mul hsum)
  rw [hadd] at hh
  conv at hh =>
    rhs
    simp only [intervalIntegral.integral_const_mul]
  rw [rectangle_integral_sum s Z hab hV hZ] at hh
  have hsb : (∑ j ∈ s, (∫ u in a..b, ∫ v in 0..V, Z j (u,v))) ≤ ∑ j ∈ s, (c j)^2*(A j+D j) := by
    apply Finset.sum_le_sum
    intro j hj
    dsimp only [Z]
    rw [rectangle_integral_const_mul ((c j)^2) (fun p => |p.1| *(f j p)^2+|p.1| *(g j p)^2),
      rectangle_integral_add (f := fun p => |p.1| *(f j p)^2)
        (g := fun p => |p.1| *(g j p)^2) hab hV (continuous_fst.abs.continuousOn.mul ((hf j hj).pow 2))
        (continuous_fst.abs.continuousOn.mul ((hg j hj).pow 2))]
    exact mul_le_mul_of_nonneg_left (add_le_add (hfbound j hj) (hgbound j hj)) (sq_nonneg _)
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hFbound (by norm_num))
    (mul_le_mul_of_nonneg_left hsb (by positivity)))

end CriticalCollapse.ExtOwnerB
