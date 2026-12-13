module

public import CriticalCollapse.Proofs.RiiOwnerB.RegionExtension
public import CriticalCollapse.Proofs.RiiOwnerB.LapseTransport

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-u
(arXiv v1 L.1762–1766): the lapse wave integrand has a uniform bound after
multiplication by |u|. This is the positive weight required for joint extension. -/
theorem lapse_mixed_weight_bound {X Λ O pu pv C A S : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) (hA : 0 ≤ A)
    (hO : |O| ≤ C) (hpu : |pu| ≤ A * X ^ (-1 : ℝ)) (hpv : |pv| ≤ S) :
    |X * ((Λ / 2) * O - pu * pv)| ≤ |Λ| / 2 * C + A * S := by
  have hXO : |X * O| ≤ C := by
    rw [abs_mul, abs_of_pos hX]
    exact (mul_le_mul hX1 hO (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul _)
  have hXpu : |X * pu| ≤ A := by
    rw [abs_mul, abs_of_pos hX]
    have H := mul_le_mul_of_nonneg_left hpu hX.le
    simpa only [Real.rpow_neg_one, mul_left_comm X A, mul_inv_cancel₀ hX.ne', mul_one] using H
  calc
    _ = |(Λ / 2) * (X * O) - (X * pu) * pv| := by congr 1; ring
    _ ≤ |(Λ / 2) * (X * O)| + |(X * pu) * pv| := abs_sub _ _
    _ = |Λ| / 2 * |X * O| + |X * pu| * |pv| := by
      rw [abs_mul, abs_div, abs_mul]
      norm_num
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hXO (by positivity))
      (mul_le_mul hXpu hpv (abs_nonneg _) hA)

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-u
(arXiv v1 L.1762–1766): pointwise C0 and scalar bounds construct one joint
continuous extension of the actual incoming logarithmic lapse derivative.
The source wave equation is used with within-domain mixed commutation. -/
theorem lapseU_continuous_extension {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn C A S : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1 : ℝ) 0) (hC : 0 ≤ C) (hA : 0 ≤ A) (hS : 0 ≤ S)
    {O R Φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (regionIIV n c Λ uIn) O R Φ)
    (hO : ∀ p ∈ regionIIV n c Λ uIn, |O p| ≤ C)
    (hpu : ∀ p ∈ regionIIV n c Λ uIn,
      |partialU (regionIIV n c Λ uIn) Φ p| ≤ A * |p.1| ^ (-1 : ℝ))
    (hpv : ∀ p ∈ regionIIV n c Λ uIn, |partialV (regionIIV n c Λ uIn) Φ p| ≤ S) :
    ∃ L₀ : ℝ × ℝ → ℝ,
      ContinuousOn L₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn L₀ (partialU (regionIIV n c Λ uIn) (fun p => Real.log (O p)))
        (regionIIV n c Λ uIn) := by
  let P := regionIIV n c Λ uIn
  let F : ℝ × ℝ → ℝ := fun p => Real.log (O p)
  have hF : ContDiffOn ℝ 2 F P := hsol.2.2.1.log
    (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hLu : ContDiffOn ℝ 1 (partialU P F) P := contDiffOn_partialU hF hsol.2.1
  apply regionII_extension_of_weighted_derivative hn hc hΛ hLu
    (W := fun u => |u|) continuous_abs.continuousOn
    (fun u hu => abs_pos.mpr hu.2.ne)
    (L := |Λ| / 2 * C + A * S) (by positivity)
  intro p hp
  have hg := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
  have hX : 0 < |p.1| := abs_pos.mpr hg.2.1.ne
  have hX1 : |p.1| ≤ 1 := by rw [abs_of_neg hg.2.1]; linarith [huIn.1, hg.1]
  rw [← partialU_partialV_comm hF hsol.2.1 hp ((regionIIV_calculus hn hc hΛ).2 hp)]
  have he : partialU P (partialV P F) p =
      (Λ / 2) * O p - partialU P Φ p * partialV P Φ p := by
    have hw := (hsol.2.2.2.2.2.2 p hp).2.2.1
    dsimp only [F]
    linarith only [hw]
  rw [he]
  exact lapse_mixed_weight_bound hX hX1 hA (hO p hp) (hpu p hp) (hpv p hp)

end CriticalCollapse.RiiOwnerB
