module

public import CriticalCollapse.Proofs.Riia291.EnergyProducts
public import CriticalCollapse.Proofs.Riia291.EnergyModelExponents

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory Rii283 Rii283.Bulk

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1700–1734): a model product has a positive
coefficient fixed before δ, the rectangle, and the field. -/
theorem weighted_model_product_uniform {n : ℕ} (hn : 4 ≤ n) {c Λ K A a b d : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hK : 0 < K) (hA : 0 < A)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    (hb : -1 < 2 * b) (he : -1 < 2 * a - d + (2 - alphaC c) * (2 * b + 1)) :
    ∃ C > 0, ∀ uIn u V δ : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V →
      ∀ f : ℝ × ℝ → ℝ, ContinuousOn f (regionIIRect n c Λ uIn u V) →
      regionIntegral n c Λ u V (fun q => |q.1| ^ d * f q ^ 2) ≤ A * |u| ^ δ →
      regionIntegral n c Λ u V (fun q => |q.1| ^ a * |q.2| ^ b * |f q|) ≤
        C * |u| ^ ((δ + (2 * a - d + (2 - alphaC c) * (2 * b + 1) + 1)) / 2) := by
  let M := K ^ (2 * b + 1) / ((2 * b + 1) *
    (2 * a - d + (2 - alphaC c) * (2 * b + 1) + 1))
  have hM : 0 < M := div_pos (Real.rpow_pos_of_pos hK _)
    (mul_pos (by linarith) (by linarith))
  refine ⟨(A + M) / 2, by positivity, ?_⟩
  intro uIn u V δ hp hnd f hf hF
  exact weighted_model_product hn hc hΛ hp hnd hK hVC hf hF hb he

/-- Graph node P:main-proposition-region-ii#improve-A1-dV-energy
(arXiv v1 L.1700–1702): both model monomials in the Fa contribution to the
outgoing energy have the exact displayed common power. -/
theorem improveA1DV_energy_fa_models {n : ℕ} (hn : 4 ≤ n) {c Λ K : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c))) :
    ∃ C > 0, ∀ uIn u V δ : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V → |u| ≤ 1 →
      ∀ eV : ℝ × ℝ → ℝ, ContinuousOn eV (regionIIRect n c Λ uIn u V) →
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ δ →
      regionIntegral n c Λ u V (fun q =>
        (|q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (c ^ 2)) * |eV q|) ≤
        C * |u| ^ (δ / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo := (Eiib299.csq_bounds_of_eq hn hc).1
  have hqhi := (Eiib299.csq_bounds_of_eq hn hc).2.1
  have hαhi : alphaC c < 2 := by
    unfold alphaC
    nlinarith [mul_pos (show 0 < 1 - c ^ 2 by linarith) (show 0 < c ^ 2 + 2 by nlinarith [sq_nonneg c])]
  have hids := energy_model_exponents hn hc
  have hbd : 0 < 2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) := by
    have hdiv : 0 < (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) :=
      div_pos (by linarith) (by positivity)
    linarith
  have hb₁ : -1 < 2 * ((n : ℝ) - 1) := by linarith
  have he₁ : -1 < 2 * (1 / 2 - alphaC c) - (-1) +
      (2 - alphaC c) * (2 * ((n : ℝ) - 1) + 1) := by
    nlinarith only [hids.2.2.1, hbd]
  have he₂ : -1 < 2 * (c ^ 2) - (-1) + (2 - alphaC c) * (2 * 0 + 1) := by linarith
  obtain ⟨C₁, hC₁, H₁⟩ := weighted_model_product_uniform (A := 1)
    (a := 1 / 2 - alphaC c) (b := (n : ℝ) - 1) (d := -1)
    hn hc hΛ hK (by norm_num) hVC hb₁ he₁
  obtain ⟨C₂, hC₂, H₂⟩ := weighted_model_product_uniform (A := 1)
    (a := c ^ 2) (b := 0) (d := -1)
    hn hc hΛ hK (by norm_num) hVC (by norm_num) he₂
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro uIn u V δ hp hnd hu1 eV heV hA1
  have hx : 0 < |u| := abs_pos.mpr
    (((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.1).ne
  have hF : regionIntegral n c Λ u V (fun q => |q.1| ^ (-1 : ℝ) * eV q ^ 2) ≤ 1 * |u| ^ δ := by
    simpa only [Real.rpow_neg_one, one_mul] using hA1
  have H1 := H₁ uIn u V δ hp hnd eV heV hF
  have H2 := H₂ uIn u V δ hp hnd eV heV hF
  have hexp₁ : (δ + (2 * (1 / 2 - alphaC c) - (-1) +
      (2 - alphaC c) * (2 * ((n : ℝ) - 1) + 1) + 1)) / 2 =
      δ / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) := by
    have hh := hids.2.2.1
    have hhalf : (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) =
        2 * ((4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) := by ring
    nlinarith only [hh, hhalf]
  rw [hexp₁] at H1
  have hexp₂ : δ / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) ≤
      (δ + (2 * (c ^ 2) - (-1) + (2 - alphaC c) * (2 * 0 + 1) + 1)) / 2 := by
    have hh := hids.2.1
    have hα : alphaC c = c ^ 2 * (c ^ 2 + 1) := rfl
    have hhalf : (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) =
        2 * ((4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) := by ring
    nlinarith only [hh, hα, hhalf, hqlo]
  have H2' := H2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hx hu1 hexp₂) hC₂.le)
  simp only [Real.rpow_zero, mul_one] at H2'
  have hneg := (SmallB151.regionIIRect_geometry hn hc hΛ hp hnd).2.2.1
  have hnegV (q : ℝ × ℝ) (hq : q ∈ regionIIRect n c Λ uIn u V) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1).2.2.2
  have hcont₁ := ((power_fst_continuous hneg (1 / 2 - alphaC c)).mul
    (power_snd_continuous hnegV ((n : ℝ) - 1))).mul heV.abs
  have hcont₂ := (power_fst_continuous hneg (c ^ 2)).mul heV.abs
  have hsplit : regionIntegral n c Λ u V (fun q =>
      (|q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (c ^ 2)) * |eV q|) =
      regionIntegral n c Λ u V (fun q => |q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) * |eV q|) +
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2) * |eV q|) := by
    unfold regionIntegral
    simp only [add_mul]
    exact iterated_add hn hc hΛ hp hnd hcont₁ hcont₂
  rw [hsplit, add_mul]
  exact add_le_add H1 H2'

/-- Graph node P:main-proposition-region-ii#improve-A2-du-energy
(arXiv v1 L.1722–1724): the two Fa model monomials in the incoming energy,
with the exact source power and a coefficient independent of δ₂. -/
theorem improveA2Du_energy_fa_models {n : ℕ} (hn : 4 ≤ n) {c Λ K : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c))) :
    ∃ C > 0, ∀ uIn u V δ : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V → |u| ≤ 1 →
      ∀ eU : ℝ × ℝ → ℝ, ContinuousOn eU (regionIIRect n c Λ uIn u V) →
      (∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
        (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ) →
      regionIntegral n c Λ u V (fun q =>
        (|q.1| ^ (c ^ 2 + 1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) +
          |q.1| ^ (2 * c ^ 2)) * |eU q|) ≤
        C * |u| ^ (δ / 2 + c ^ 2 + 2 - alphaC c) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo := (Eiib299.csq_bounds_of_eq hn hc).1
  have hqhi := (Eiib299.csq_bounds_of_eq hn hc).2.1
  have hαhi : alphaC c < 2 := by
    unfold alphaC
    nlinarith [mul_pos (show 0 < 1 - c ^ 2 by linarith) (show 0 < c ^ 2 + 2 by nlinarith [sq_nonneg c])]
  have hrel := (model_exponents hn hc).2.1
  have he₁ : -1 < 2 * (c ^ 2 + 1 / 2 - alphaC c) - c ^ 2 +
      (2 - alphaC c) * (2 * ((n : ℝ) - 1) + 1) := by
    nlinarith only [hrel, hqlo, hαhi]
  have he₂ : -1 < 2 * (2 * c ^ 2) - c ^ 2 + (2 - alphaC c) * (2 * 0 + 1) := by linarith
  obtain ⟨C₁, hC₁, H₁⟩ := weighted_model_product_uniform (A := K)
    (a := c ^ 2 + 1 / 2 - alphaC c) (b := (n : ℝ) - 1) (d := c ^ 2)
    hn hc hΛ hK hK hVC (by linarith) he₁
  obtain ⟨C₂, hC₂, H₂⟩ := weighted_model_product_uniform (A := K)
    (a := 2 * c ^ 2) (b := 0) (d := c ^ 2)
    hn hc hΛ hK hK hVC (by norm_num) he₂
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro uIn u V δ hp hnd hu1 eU heU hA2
  have hx : 0 < |u| := abs_pos.mpr
    (((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.1).ne
  have hF := incoming_bulk_energy hn hc hΛ hp hnd hK hVC heU hA2
  have H1 := H₁ uIn u V (δ + 2 - alphaC c) hp hnd eU heU hF
  have H2 := H₂ uIn u V (δ + 2 - alphaC c) hp hnd eU heU hF
  have hexp₁ : ((δ + 2 - alphaC c) + (2 * (c ^ 2 + 1 / 2 - alphaC c) - c ^ 2 +
      (2 - alphaC c) * (2 * ((n : ℝ) - 1) + 1) + 1)) / 2 =
      δ / 2 + c ^ 2 + 2 - alphaC c := by nlinarith only [hrel]
  rw [hexp₁] at H1
  have hexp₂ : δ / 2 + c ^ 2 + 2 - alphaC c ≤
      ((δ + 2 - alphaC c) + (2 * (2 * c ^ 2) - c ^ 2 +
        (2 - alphaC c) * (2 * 0 + 1) + 1)) / 2 := by nlinarith only [hqlo]
  have H2' := H2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hx hu1 hexp₂) hC₂.le)
  simp only [Real.rpow_zero, mul_one] at H2'
  have hneg := (SmallB151.regionIIRect_geometry hn hc hΛ hp hnd).2.2.1
  have hnegV (q : ℝ × ℝ) (hq : q ∈ regionIIRect n c Λ uIn u V) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1).2.2.2
  have hcont₁ := ((power_fst_continuous hneg (c ^ 2 + 1 / 2 - alphaC c)).mul
    (power_snd_continuous hnegV ((n : ℝ) - 1))).mul heU.abs
  have hcont₂ := (power_fst_continuous hneg (2 * c ^ 2)).mul heU.abs
  have hsplit : regionIntegral n c Λ u V (fun q =>
      (|q.1| ^ (c ^ 2 + 1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) +
        |q.1| ^ (2 * c ^ 2)) * |eU q|) =
      regionIntegral n c Λ u V (fun q =>
        |q.1| ^ (c ^ 2 + 1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) * |eU q|) +
      regionIntegral n c Λ u V (fun q => |q.1| ^ (2 * c ^ 2) * |eU q|) := by
    unfold regionIntegral
    simp only [add_mul]
    exact iterated_add hn hc hΛ hp hnd hcont₁ hcont₂
  rw [hsplit, add_mul]
  exact add_le_add H1 H2'

end CriticalCollapse.Riia291
