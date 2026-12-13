module

public import CriticalCollapse.Proofs.Rii283.BulkEnergy
public import CriticalCollapse.Proofs.Rii283.BulkPowers
public import CriticalCollapse.Proofs.Rii283.BulkWeighted

@[expose] public section

namespace CriticalCollapse.Rii283.Bulk

open Set MeasureTheory

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
the approximate incoming derivative paired with the outgoing error energy,
retaining exactly the source exponent (delta_1+2-alpha)/2. -/
lemma incoming_approx_outgoing_error {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K δ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    {eV : ℝ × ℝ → ℝ} (heV : ContinuousOn eV (regionIIRect n c Λ uIn u V))
    (hA1 : (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, |t|⁻¹ * eV (t, W) ^ 2) ≤ |u| ^ δ) :
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, |t| ^ (-(1 : ℝ)) * |eV (t, W)|) ≤
      ((1 + K / (2 - alphaC c)) / 2) * |u| ^ ((δ + 2 - alphaC c) / 2) := by
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  have hneg := hgeom.2.2.1
  let g : ℝ × ℝ → ℝ := fun q => |q.1| ^ (-(1 : ℝ))
  have hg : ContinuousOn g (regionIIRect n c Λ uIn u V) := power_fst_continuous hneg _
  have hG : (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, |t| ^ (-(-1 : ℝ)) * g (t, W) ^ 2) ≤
      (K / (2 - alphaC c)) * |u| ^ (2 - alphaC c) := by
    convert model_incoming_square hn hc hΛ hp hnd hK hVC using 1
    apply intervalIntegral.integral_congr
    intro t ht
    apply intervalIntegral.integral_congr
    intro W hW
    have ht0 := abs_pos.mpr (hneg (t, W) (hgeom.2.2.2.2 t ht W hW)).ne
    dsimp [g]
    rw [← Real.rpow_mul_natCast (abs_nonneg t), ← Real.rpow_add ht0]
    norm_num
  have H := weighted_product_le hn hc hΛ hp hnd heV hg
    (A := 1) (a := δ) (d := -1) (by simpa only [Real.rpow_neg_one, one_mul] using hA1) hG
  have hEq (q : ℝ × ℝ) : |eV q * g q| =
      |q.1| ^ (-(1 : ℝ)) * |eV q| := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg q.1) _)]
    exact mul_comm _ _
  simpa only [hEq, show δ + (2 - alphaC c) = δ + 2 - alphaC c by ring] using H

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
the product of the two error derivatives uses A1 and A2 and gives precisely
the fourth power in the manuscript. -/
lemma error_product {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K δ₁ δ₂ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    {eU eV : ℝ × ℝ → ℝ}
    (heU : ContinuousOn eU (regionIIRect n c Λ uIn u V))
    (heV : ContinuousOn eV (regionIIRect n c Λ uIn u V))
    (hA1 : (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, |t|⁻¹ * eV (t, W) ^ 2) ≤ |u| ^ δ₁)
    (hA2 : ∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
      (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ₂) :
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, |eU (t, W) * eV (t, W)|) ≤
      ((1 + K) / 2) * |u| ^ ((δ₁ + δ₂ + 1 - c ^ 2 + 2 - alphaC c) / 2) := by
  have hE := incoming_bulk_energy_weight_one hn hc hΛ hp hnd hK hVC heU hA2
  have H := weighted_product_le hn hc hΛ hp hnd heV heU
    (A := 1) (a := δ₁) (d := -1) (by simpa only [Real.rpow_neg_one, one_mul] using hA1) (by simpa using hE)
  simpa only [mul_comm, show δ₁ + (δ₂ + 1 - c ^ 2 + 2 - alphaC c) =
      δ₁ + δ₂ + 1 - c ^ 2 + 2 - alphaC c by ring] using H

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
the approximate outgoing derivative paired with A2 gives the source power
1+delta_2/2. -/
lemma outgoing_approx_incoming_error {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K δ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    {eU : ℝ × ℝ → ℝ} (heU : ContinuousOn eU (regionIIRect n c Λ uIn u V))
    (hA2 : ∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
      (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ) :
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V,
        |t| ^ (-(1 / 2 : ℝ)) * |W| ^ ((n : ℝ) - 1) * |eU (t, W)|) ≤
      ((K + K ^ (2 * (n : ℝ) - 1) / ((2 * (n : ℝ) - 1) * alphaC c)) / 2) *
        |u| ^ (1 + δ / 2) := by
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  have hneg := hgeom.2.2.1
  have hnegV (q : ℝ × ℝ) (hq : q ∈ regionIIRect n c Λ uIn u V) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1).2.2.2
  let g : ℝ × ℝ → ℝ := fun q => |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ ((n : ℝ) - 1)
  have hg : ContinuousOn g (regionIIRect n c Λ uIn u V) :=
    (power_fst_continuous hneg _).mul (power_snd_continuous hnegV _)
  have hG : (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, |t| ^ (-c ^ 2) * g (t, W) ^ 2) ≤
      (K ^ (2 * (n : ℝ) - 1) / ((2 * (n : ℝ) - 1) * alphaC c)) * |u| ^ (alphaC c) := by
    convert model_outgoing_square hn hc hΛ hp hnd hK hVC using 1
    apply intervalIntegral.integral_congr
    intro t ht
    apply intervalIntegral.integral_congr
    intro W hW
    have ht0 := abs_pos.mpr (hneg (t, W) (hgeom.2.2.2.2 t ht W hW)).ne
    dsimp [g]
    rw [mul_pow, ← Real.rpow_mul_natCast (abs_nonneg t),
      ← Real.rpow_mul_natCast (abs_nonneg W), ← mul_assoc, ← Real.rpow_add ht0]
    congr 1 <;> congr 1 <;> ring
  have hE := incoming_bulk_energy hn hc hΛ hp hnd hK hVC heU hA2
  have H := weighted_product_le hn hc hΛ hp hnd heU hg (d := c ^ 2) hE hG
  have hEq (q : ℝ × ℝ) : |eU q * g q| =
      |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ ((n : ℝ) - 1) * |eU q| := by
    rw [abs_mul, abs_of_nonneg (by dsimp [g]; positivity : 0 ≤ g q)]
    exact mul_comm _ _
  simpa only [hEq, show (δ + 2 - alphaC c + alphaC c) / 2 = 1 + δ / 2 by ring] using H

end CriticalCollapse.Rii283.Bulk
