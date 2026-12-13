module

public import CriticalCollapse.Proofs.Riia291.EnergyProducts
public import CriticalCollapse.Proofs.Rii283.BulkPowers

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory Rii283 Rii283.Bulk

/-- Graph node P:main-proposition-region-ii#improve-A1-dV-energy
(arXiv v1 L.1691–1695): both geometric bulk terms, with the two exact source
exponents. One positive constant is chosen before the fields and bootstrap
exponents, using only the parameters and the source curve coefficient. -/
theorem improveA1DV_energy_geometric_bulk {n : ℕ} (hn : 4 ≤ n) {c Λ K : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c))) :
    ∃ C > 0, ∀ uIn u V δ₁ δ₂ : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V →
      ∀ eU eV : ℝ × ℝ → ℝ,
      ContinuousOn eU (regionIIRect n c Λ uIn u V) →
      ContinuousOn eV (regionIIRect n c Λ uIn u V) →
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ δ₁ →
      (∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
        (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ₂) →
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 + 1) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 1 + alphaC c) / 2) := by
  let C₁ : ℝ := (1 + K) / 2
  let C₂ : ℝ := (1 + K ^ (4 * (n : ℝ) - 2) * K) / 2
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  intro uIn u V δ₁ δ₂ hp hnd eU eV heU heV hA1 hA2
  have hqlo := (Eiib299.csq_bounds_of_eq hn hc).1
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hrel := (model_exponents hn hc).2.1
  have H₁ := outgoing_monomial_product (a := c ^ 2 + 1) (b := 0)
    hn hc hΛ hp hnd hK hVC heU heV hA1 hA2 (by norm_num) (by nlinarith [sq_nonneg c])
  have he₁ : (δ₁ + (δ₂ + (2 * (c ^ 2 + 1) + 1) + (2 - alphaC c) * (2 * 0) -
      c ^ 2 + 2 - alphaC c)) / 2 = (δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2 := by ring
  rw [he₁] at H₁
  simp only [mul_zero, Real.rpow_zero, mul_one, one_mul] at H₁
  have H₁' : regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 + 1) * |eU q * eV q|) ≤
      C₁ * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) := H₁
  have ha₂ : c ^ 2 ≤ 2 * (-1) + 1 + (2 - alphaC c) * (2 * (2 * (n : ℝ) - 1)) := by
    have hα : c ^ 2 ≤ alphaC c := by unfold alphaC; nlinarith [sq_nonneg (c ^ 2)]
    nlinarith only [hrel, hqlo, hα]
  have H₂ := outgoing_monomial_product (a := -1) (b := 2 * (n : ℝ) - 1)
    hn hc hΛ hp hnd hK hVC heU heV hA1 hA2 (by linarith) ha₂
  have he₂ : (δ₁ + (δ₂ + (2 * (-1) + 1) + (2 - alphaC c) * (2 * (2 * (n : ℝ) - 1)) -
      c ^ 2 + 2 - alphaC c)) / 2 = (δ₁ + δ₂ + c ^ 2 + 1 + alphaC c) / 2 := by
    nlinarith only [hrel]
  rw [he₂, show 2 * (2 * (n : ℝ) - 1) = 4 * (n : ℝ) - 2 by ring] at H₂
  simp only [Real.rpow_neg_one] at H₂
  exact ⟨H₁'.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
    (Real.rpow_nonneg (abs_nonneg u) _)),
    H₂.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
    (Real.rpow_nonneg (abs_nonneg u) _))⟩

/-- Graph node P:main-proposition-region-ii#improve-A2-du-energy
(arXiv v1 L.1729): the outgoing-incoming error product in the second Err term. -/
lemma improveA2Du_energy_second_error_product {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn u V K δ₁ δ₂ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    {eU eV : ℝ × ℝ → ℝ}
    (heU : ContinuousOn eU (regionIIRect n c Λ uIn u V))
    (heV : ContinuousOn eV (regionIIRect n c Λ uIn u V))
    (hA1 : regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ δ₁)
    (hA2 : ∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
      (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ₂) :
    regionIntegral n c Λ u V (fun q => |q.1| ^ (2 * c ^ 2) * |eU q * eV q|) ≤
      ((1 + K) / 2) * |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) := by
  have H := outgoing_monomial_product (a := 2 * c ^ 2) (b := 0)
    hn hc hΛ hp hnd hK hVC heU heV hA1 hA2 (by norm_num) (by nlinarith [sq_nonneg c])
  have he : (δ₁ + (δ₂ + (2 * (2 * c ^ 2) + 1) + (2 - alphaC c) * (2 * 0) -
      c ^ 2 + 2 - alphaC c)) / 2 = (δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2 := by ring
  rw [he] at H
  simpa only [mul_zero, Real.rpow_zero, mul_one, one_mul] using H

end CriticalCollapse.Riia291
