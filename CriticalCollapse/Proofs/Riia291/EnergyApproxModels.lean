module

public import CriticalCollapse.Proofs.Riia291.EnergyModelBounds

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory Rii283 Rii283.Bulk

/-- Graph node P:main-proposition-region-ii#improve-A1-dV-energy
(arXiv v1 L.1706): the approximate outgoing scalar in the second Err term. -/
theorem improveA1DV_energy_second_approx_model {n : ℕ} (hn : 4 ≤ n) {c Λ K : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c))) :
    ∃ C > 0, ∀ uIn u V δ : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V →
      ∀ eV : ℝ × ℝ → ℝ, ContinuousOn eV (regionIIRect n c Λ uIn u V) →
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ δ →
      regionIntegral n c Λ u V (fun q =>
        |q.1| ^ (c ^ 2 - 1 / 2) * |q.2| ^ ((n : ℝ) - 1) * |eV q|) ≤
        C * |u| ^ ((δ + 3 * c ^ 2 + alphaC c + 1) / 2) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo := (Eiib299.csq_bounds_of_eq hn hc).1
  have hα : 0 ≤ alphaC c := by unfold alphaC; positivity
  have hrel := (model_exponents hn hc).2.1
  have he : -1 < 2 * (c ^ 2 - 1 / 2) - (-1) +
      (2 - alphaC c) * (2 * ((n : ℝ) - 1) + 1) := by nlinarith only [hrel, hqlo, hα]
  obtain ⟨C, hC, H⟩ := weighted_model_product_uniform (A := 1)
    (a := c ^ 2 - 1 / 2) (b := (n : ℝ) - 1) (d := -1)
    hn hc hΛ hK (by norm_num) hVC (by linarith) he
  refine ⟨C, hC, ?_⟩
  intro uIn u V δ hp hnd eV heV hA1
  have hF : regionIntegral n c Λ u V (fun q => |q.1| ^ (-1 : ℝ) * eV q ^ 2) ≤ 1 * |u| ^ δ := by
    simpa only [Real.rpow_neg_one, one_mul] using hA1
  have H' := H uIn u V δ hp hnd eV heV hF
  have hexp : (δ + (2 * (c ^ 2 - 1 / 2) - (-1) +
      (2 - alphaC c) * (2 * ((n : ℝ) - 1) + 1) + 1)) / 2 =
      (δ + 3 * c ^ 2 + alphaC c + 1) / 2 := by nlinarith only [hrel]
  rwa [hexp] at H'

/-- Graph node P:main-proposition-region-ii#improve-A2-du-energy
(arXiv v1 L.1728): the approximate outgoing scalar in the second Err term. -/
theorem improveA2Du_energy_second_approx_model {n : ℕ} (hn : 4 ≤ n) {c Λ K : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c))) :
    ∃ C > 0, ∀ uIn u V δ : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V →
      ∀ eU : ℝ × ℝ → ℝ, ContinuousOn eU (regionIIRect n c Λ uIn u V) →
      (∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
        (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ) →
      regionIntegral n c Λ u V (fun q =>
        |q.1| ^ (2 * c ^ 2 - 1 / 2) * |q.2| ^ ((n : ℝ) - 1) * |eU q|) ≤
        C * |u| ^ (δ / 2 + 2 * c ^ 2 + 1) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo := (Eiib299.csq_bounds_of_eq hn hc).1
  have hα : 0 ≤ alphaC c := by unfold alphaC; positivity
  have hrel := (model_exponents hn hc).2.1
  have he : -1 < 2 * (2 * c ^ 2 - 1 / 2) - c ^ 2 +
      (2 - alphaC c) * (2 * ((n : ℝ) - 1) + 1) := by nlinarith only [hrel, hqlo, hα]
  obtain ⟨C, hC, H⟩ := weighted_model_product_uniform (A := K)
    (a := 2 * c ^ 2 - 1 / 2) (b := (n : ℝ) - 1) (d := c ^ 2)
    hn hc hΛ hK hK hVC (by linarith) he
  refine ⟨C, hC, ?_⟩
  intro uIn u V δ hp hnd eU heU hA2
  have hF := incoming_bulk_energy hn hc hΛ hp hnd hK hVC heU hA2
  have H' := H uIn u V (δ + 2 - alphaC c) hp hnd eU heU hF
  have hexp : ((δ + 2 - alphaC c) + (2 * (2 * c ^ 2 - 1 / 2) - c ^ 2 +
      (2 - alphaC c) * (2 * ((n : ℝ) - 1) + 1) + 1)) / 2 =
      δ / 2 + 2 * c ^ 2 + 1 := by nlinarith only [hrel]
  rwa [hexp] at H'

end CriticalCollapse.Riia291
