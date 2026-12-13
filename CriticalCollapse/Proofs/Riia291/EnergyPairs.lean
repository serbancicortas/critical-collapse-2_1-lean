module

public import CriticalCollapse.Proofs.Riia291.EnergyModelBounds

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory Rii283 Rii283.Bulk

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1700–1734): two model monomials can share the
smaller power on |u|≤1. All coefficients are chosen before the field and δ. -/
theorem model_pair_bound {n : ℕ} (hn : 4 ≤ n)
    {c Λ K A a₁ b₁ a₂ b₂ d shift T : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hK : 0 < K) (hA : 0 < A)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    (hb₁ : -1 < 2 * b₁) (he₁ : -1 < 2 * a₁ - d + (2 - alphaC c) * (2 * b₁ + 1))
    (hb₂ : -1 < 2 * b₂) (he₂ : -1 < 2 * a₂ - d + (2 - alphaC c) * (2 * b₂ + 1))
    (hT₁ : shift + (2 * a₁ - d + (2 - alphaC c) * (2 * b₁ + 1) + 1) = T)
    (hT₂ : T ≤ shift + (2 * a₂ - d + (2 - alphaC c) * (2 * b₂ + 1) + 1)) :
    ∃ C > 0, ∀ uIn u V δ : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V → |u| ≤ 1 →
      ∀ f : ℝ × ℝ → ℝ, ContinuousOn f (regionIIRect n c Λ uIn u V) →
      regionIntegral n c Λ u V (fun q => |q.1| ^ d * f q ^ 2) ≤ A * |u| ^ (δ + shift) →
      regionIntegral n c Λ u V (fun q =>
        (|q.1| ^ a₁ * |q.2| ^ b₁ + |q.1| ^ a₂ * |q.2| ^ b₂) * |f q|) ≤
        C * |u| ^ ((δ + T) / 2) := by
  obtain ⟨C₁, hC₁, H₁⟩ := weighted_model_product_uniform hn hc hΛ hK hA hVC hb₁ he₁
  obtain ⟨C₂, hC₂, H₂⟩ := weighted_model_product_uniform hn hc hΛ hK hA hVC hb₂ he₂
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro uIn u V δ hp hnd hu1 f hf hF
  have hx : 0 < |u| := abs_pos.mpr
    (((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.1).ne
  have H1 := H₁ uIn u V (δ + shift) hp hnd f hf hF
  have H2 := H₂ uIn u V (δ + shift) hp hnd f hf hF
  have hexp₁ : ((δ + shift) + (2 * a₁ - d + (2 - alphaC c) * (2 * b₁ + 1) + 1)) / 2 =
      (δ + T) / 2 := by linarith only [hT₁]
  have hexp₂ : (δ + T) / 2 ≤
      ((δ + shift) + (2 * a₂ - d + (2 - alphaC c) * (2 * b₂ + 1) + 1)) / 2 := by linarith only [hT₂]
  rw [hexp₁] at H1
  have H2' := H2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hx hu1 hexp₂) hC₂.le)
  have hneg := (SmallB151.regionIIRect_geometry hn hc hΛ hp hnd).2.2.1
  have hnegV (q : ℝ × ℝ) (hq : q ∈ regionIIRect n c Λ uIn u V) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1).2.2.2
  have hcont₁ := ((power_fst_continuous hneg a₁).mul (power_snd_continuous hnegV b₁)).mul hf.abs
  have hcont₂ := ((power_fst_continuous hneg a₂).mul (power_snd_continuous hnegV b₂)).mul hf.abs
  have hsplit : regionIntegral n c Λ u V (fun q =>
      (|q.1| ^ a₁ * |q.2| ^ b₁ + |q.1| ^ a₂ * |q.2| ^ b₂) * |f q|) =
      regionIntegral n c Λ u V (fun q => |q.1| ^ a₁ * |q.2| ^ b₁ * |f q|) +
      regionIntegral n c Λ u V (fun q => |q.1| ^ a₂ * |q.2| ^ b₂ * |f q|) := by
    unfold regionIntegral
    simp only [add_mul]
    exact iterated_add hn hc hΛ hp hnd hcont₁ hcont₂
  rw [hsplit, add_mul]
  exact add_le_add H1 H2'

/-- Graph node P:main-proposition-region-ii#improve-A1-dV-energy
(arXiv v1 L.1711): the model terms multiplying the incoming approximate scalar
in the last Err contribution, with the exact displayed power. -/
theorem improveA1DV_energy_last_approx_models {n : ℕ} (hn : 4 ≤ n) {c Λ K : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c))) :
    ∃ C > 0, ∀ uIn u V δ : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V → |u| ≤ 1 →
      ∀ eV : ℝ × ℝ → ℝ, ContinuousOn eV (regionIIRect n c Λ uIn u V) →
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ δ →
      regionIntegral n c Λ u V (fun q =>
        (|q.1| ^ (-alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) +
          |q.1| ^ (c ^ 2 + 2 - alphaC c)) * |eV q|) ≤
        C * |u| ^ ((δ + 4 + 2 * c ^ 2 - alphaC c) / 2) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo := (Eiib299.csq_bounds_of_eq hn hc).1
  have hαhi := (SmallB151.two_sub_alphaC_mem n hn c hc).1
  have hrel := (model_exponents hn hc).1
  have he₁ : -1 < 2 * (-alphaC c) - (-1) +
      (2 - alphaC c) * (2 * (2 * (n : ℝ) - 1) + 1) := by nlinarith only [hrel, hqlo, hαhi]
  have he₂ : -1 < 2 * (c ^ 2 + 2 - alphaC c) - (-1) +
      (2 - alphaC c) * (2 * 0 + 1) := by linarith
  have ht₁ : (0 : ℝ) + (2 * (-alphaC c) - (-1) +
      (2 - alphaC c) * (2 * (2 * (n : ℝ) - 1) + 1) + 1) =
      4 + 2 * c ^ 2 - alphaC c := by nlinarith only [hrel]
  have ht₂ : 4 + 2 * c ^ 2 - alphaC c ≤ (0 : ℝ) +
      (2 * (c ^ 2 + 2 - alphaC c) - (-1) + (2 - alphaC c) * (2 * 0 + 1) + 1) := by linarith
  obtain ⟨C, hC, H⟩ := model_pair_bound (A := 1) (shift := 0)
    hn hc hΛ hK (by norm_num) hVC (by linarith) he₁ (by norm_num) he₂ ht₁ ht₂
  refine ⟨C, hC, ?_⟩
  intro uIn u V δ hp hnd hu1 eV heV hA1
  have hF : regionIntegral n c Λ u V (fun q => |q.1| ^ (-1 : ℝ) * eV q ^ 2) ≤ 1 * |u| ^ (δ + 0) := by
    simpa only [Real.rpow_neg_one, one_mul, add_zero] using hA1
  have H' := H uIn u V δ hp hnd hu1 eV heV hF
  simpa only [Real.rpow_zero, mul_one, sub_eq_add_neg, add_assoc] using H'

/-- Graph node P:main-proposition-region-ii#improve-A2-du-energy
(arXiv v1 L.1734): the incoming approximate-scalar terms in the last Err contribution. -/
theorem improveA2Du_energy_last_approx_models {n : ℕ} (hn : 4 ≤ n) {c Λ K : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c))) :
    ∃ C > 0, ∀ uIn u V δ : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V → |u| ≤ 1 →
      ∀ eU : ℝ × ℝ → ℝ, ContinuousOn eU (regionIIRect n c Λ uIn u V) →
      (∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
        (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ) →
      regionIntegral n c Λ u V (fun q =>
        (|q.1| ^ (c ^ 2 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) +
          |q.1| ^ (2 * c ^ 2 + 2 - alphaC c)) * |eU q|) ≤
        C * |u| ^ ((δ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo := (Eiib299.csq_bounds_of_eq hn hc).1
  have hαhi := (SmallB151.two_sub_alphaC_mem n hn c hc).1
  have hrel := (model_exponents hn hc).1
  have he₁ : -1 < 2 * (c ^ 2 - alphaC c) - c ^ 2 +
      (2 - alphaC c) * (2 * (2 * (n : ℝ) - 1) + 1) := by nlinarith only [hrel, hqlo, hαhi]
  have he₂ : -1 < 2 * (2 * c ^ 2 + 2 - alphaC c) - c ^ 2 +
      (2 - alphaC c) * (2 * 0 + 1) := by linarith
  have ht₁ : (2 - alphaC c) + (2 * (c ^ 2 - alphaC c) - c ^ 2 +
      (2 - alphaC c) * (2 * (2 * (n : ℝ) - 1) + 1) + 1) =
      3 * c ^ 2 + 5 - 2 * alphaC c := by nlinarith only [hrel]
  have ht₂ : 3 * c ^ 2 + 5 - 2 * alphaC c ≤ (2 - alphaC c) +
      (2 * (2 * c ^ 2 + 2 - alphaC c) - c ^ 2 + (2 - alphaC c) * (2 * 0 + 1) + 1) := by linarith
  obtain ⟨C, hC, H⟩ := model_pair_bound (A := K) (shift := 2 - alphaC c)
    hn hc hΛ hK hK hVC (by linarith) he₁ (by norm_num) he₂ ht₁ ht₂
  refine ⟨C, hC, ?_⟩
  intro uIn u V δ hp hnd hu1 eU heU hA2
  have hF := incoming_bulk_energy hn hc hΛ hp hnd hK hVC heU hA2
  have H' := H uIn u V δ hp hnd hu1 eU heU (by simpa only [regionIntegral, sub_eq_add_neg, add_assoc] using hF)
  simpa only [Real.rpow_zero, mul_one, sub_eq_add_neg, add_assoc] using H'

end CriticalCollapse.Riia291
