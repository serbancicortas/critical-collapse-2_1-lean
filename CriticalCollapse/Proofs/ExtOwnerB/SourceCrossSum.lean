module

public import CriticalCollapse.Proofs.ExtOwnerB.EnergyIntegrals

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA3, finite source-sum step
(P51-P52-IMPROVE section 4.2): integrate the complete commutator source
against the incoming derivative. Every summand is retained, with a
nonnegative coefficient and the source's incoming weight. -/
theorem rectangle_source_cross_sum {a b V A B C : ℝ} {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (X F U : ℝ × ℝ → ℝ) (H : ι → ℝ × ℝ → ℝ)
    (hab : a ≤ b) (hV : 0 ≤ V) (hA : 0 ≤ A)
    (hc : ∀ j ∈ s, 0 ≤ c j) (hcsum : (∑ j ∈ s, c j) ≤ C)
    (hX : ContinuousOn X (Icc a b ×ˢ Icc 0 V))
    (hF : ContinuousOn F (Icc a b ×ˢ Icc 0 V))
    (hU : ContinuousOn U (Icc a b ×ˢ Icc 0 V))
    (hH : ∀ j ∈ s, ContinuousOn (H j) (Icc a b ×ˢ Icc 0 V))
    (heq : ∀ p ∈ Icc a b ×ˢ Icc 0 V, X p = F p-∑ j ∈ s, c j*H j p)
    (hFbound : (∫ u in a..b, ∫ v in 0..V, |u| *|F (u,v)*U (u,v)|) ≤ B)
    (hHbound : ∀ j ∈ s,
      (∫ u in a..b, ∫ v in 0..V, |u| *|H j (u,v)*U (u,v)|) ≤ A) :
    (∫ u in a..b, ∫ v in 0..V, |u| *|X (u,v)*U (u,v)|) ≤ B+C*A := by
  let R := Icc a b ×ˢ Icc 0 V
  let W := fun p : ℝ × ℝ => |p.1| *|F p*U p|
  let Z := fun j (p : ℝ × ℝ) => |p.1| *|H j p*U p|
  have hW : ContinuousOn W R := continuous_fst.abs.continuousOn.mul (hF.mul hU).abs
  have hZ : ∀ j ∈ s, ContinuousOn (Z j) R := fun j hj =>
    continuous_fst.abs.continuousOn.mul ((hH j hj).mul hU).abs
  have hsum : ContinuousOn (fun p => ∑ j ∈ s, c j*Z j p) R :=
    continuousOn_finsetSum _ (fun j hj => continuousOn_const.mul (hZ j hj))
  have hpoint : ∀ p ∈ R, |p.1| *|X p*U p| ≤ W p+∑ j ∈ s, c j*Z j p := by
    intro p hp
    have hid : X p*U p = F p*U p-∑ j ∈ s, c j*(H j p*U p) := by
      rw [heq p hp,sub_mul,Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hs : |∑ j ∈ s, c j*(H j p*U p)| ≤ ∑ j ∈ s, c j*|H j p*U p| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (hc j hj)]
    have hh := mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (le_refl |F p*U p|) hs)) (abs_nonneg p.1)
    rw [hid]
    apply hh.trans_eq
    dsimp only [W,Z]
    rw [mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hh := rectangle_integral_mono hab hV
    (continuous_fst.abs.continuousOn.mul (hX.mul hU).abs) (hW.add hsum) hpoint
  change (∫ u in a..b, ∫ v in 0..V, |u| *|X (u,v)*U (u,v)|) ≤
    ∫ u in a..b, ∫ v in 0..V, W (u,v)+(∑ j ∈ s, c j*Z j (u,v)) at hh
  rw [rectangle_integral_add (f := W) (g := fun p => ∑ j ∈ s, c j*Z j p) hab hV hW hsum,
    rectangle_integral_sum s (fun j p => c j*Z j p) hab hV
      (fun j hj => continuousOn_const.mul (hZ j hj))] at hh
  conv at hh =>
    rhs
    simp only [intervalIntegral.integral_const_mul]
  apply hh.trans
  have hs : (∑ j ∈ s, c j*(∫ u in a..b, ∫ v in 0..V, Z j (u,v))) ≤ C*A := by
    calc
      _ ≤ ∑ j ∈ s, c j*A :=
        Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hHbound j hj) (hc j hj))
      _ = (∑ j ∈ s, c j)*A := by rw [Finset.sum_mul]
      _ ≤ C*A := mul_le_mul_of_nonneg_right hcsum hA
  exact add_le_add hFbound hs

end CriticalCollapse.ExtOwnerB
