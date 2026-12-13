module

public import CriticalCollapse.Proofs.Riia291.EnergyMixed
public import CriticalCollapse.Proofs.Riia291.EnergySquares

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory Rii283 Rii283.Bulk

/-- Graph node P:main-proposition-region-ii#improve-A1-dV-energy
(arXiv v1 L.1710): the two monomials in the last error product, with the source
common power. The second monomial has an extra positive 2−alpha margin. -/
theorem improveA1DV_energy_last_error_product {n : ℕ} (hn : 4 ≤ n) {c Λ K : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c))) :
    ∃ C > 0, ∀ uIn u V δ₁ δ₂ : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V → |u| ≤ 1 →
      ∀ eU eV : ℝ × ℝ → ℝ,
      ContinuousOn eU (regionIIRect n c Λ uIn u V) →
      ContinuousOn eV (regionIIRect n c Λ uIn u V) →
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ δ₁ →
      (∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
        (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ₂) →
      regionIntegral n c Λ u V (fun q =>
        (|q.1| ^ (1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) +
          |q.1| ^ (c ^ 2 + 3 - alphaC c)) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) := by
  let C₁ : ℝ := (1 + K ^ (4 * (n : ℝ) - 2) * K) / 2
  let C₂ : ℝ := (1 + K) / 2
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo := (Eiib299.csq_bounds_of_eq hn hc).1
  have hβ := (SmallB151.two_sub_alphaC_mem n hn c hc).1
  have hrel := (model_exponents hn hc).2.1
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro uIn u V δ₁ δ₂ hp hnd hu1 eU eV heU heV hA1 hA2
  have hx : 0 < |u| := abs_pos.mpr
    (((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.1).ne
  have ha₁ : c ^ 2 ≤ 2 * (1 - alphaC c) + 1 +
      (2 - alphaC c) * (2 * (2 * (n : ℝ) - 1)) := by nlinarith only [hrel, hqlo]
  have ha₂ : c ^ 2 ≤ 2 * (c ^ 2 + 3 - alphaC c) + 1 +
      (2 - alphaC c) * (2 * 0) := by nlinarith only [hβ, hqlo]
  have H1 := outgoing_monomial_product (a := 1 - alphaC c) (b := 2 * (n : ℝ) - 1)
    hn hc hΛ hp hnd hK hVC heU heV hA1 hA2 (by linarith) ha₁
  have H2 := outgoing_monomial_product (a := c ^ 2 + 3 - alphaC c) (b := 0)
    hn hc hΛ hp hnd hK hVC heU heV hA1 hA2 (by norm_num) ha₂
  have he₁ : (δ₁ + (δ₂ + (2 * (1 - alphaC c) + 1) +
      (2 - alphaC c) * (2 * (2 * (n : ℝ) - 1)) - c ^ 2 + 2 - alphaC c)) / 2 =
      (δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2 := by nlinarith only [hrel]
  have he₂ : (δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2 ≤
      (δ₁ + (δ₂ + (2 * (c ^ 2 + 3 - alphaC c) + 1) +
        (2 - alphaC c) * (2 * 0) - c ^ 2 + 2 - alphaC c)) / 2 := by linarith
  rw [he₁, show 2 * (2 * (n : ℝ) - 1) = 4 * (n : ℝ) - 2 by ring] at H1
  have H2' := H2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hx hu1 he₂) (by positivity))
  simp only [mul_zero, Real.rpow_zero, mul_one, one_mul] at H2'
  have hneg := (SmallB151.regionIIRect_geometry hn hc hΛ hp hnd).2.2.1
  have hnegV (q : ℝ × ℝ) (hq : q ∈ regionIIRect n c Λ uIn u V) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1).2.2.2
  have hcont₁ := ((power_fst_continuous hneg (1 - alphaC c)).mul
    (power_snd_continuous hnegV (2 * (n : ℝ) - 1))).mul (heU.mul heV).abs
  have hcont₂ := (power_fst_continuous hneg (c ^ 2 + 3 - alphaC c)).mul (heU.mul heV).abs
  have hsplit : regionIntegral n c Λ u V (fun q =>
      (|q.1| ^ (1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) +
        |q.1| ^ (c ^ 2 + 3 - alphaC c)) * |eU q * eV q|) =
      regionIntegral n c Λ u V (fun q =>
        |q.1| ^ (1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) * |eU q * eV q|) +
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 + 3 - alphaC c) * |eU q * eV q|) := by
    unfold regionIntegral
    simp only [add_mul]
    exact iterated_add hn hc hΛ hp hnd hcont₁ hcont₂
  rw [hsplit, add_mul]
  exact add_le_add H1 H2'

/-- Graph node P:main-proposition-region-ii#improve-A2-du-energy
(arXiv v1 L.1733): the two incoming square weights in the last Err contribution. -/
theorem improveA2Du_energy_last_error_square {n : ℕ} (hn : 4 ≤ n) {c Λ K : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c))) :
    ∃ C > 0, ∀ uIn u V δ : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V → |u| ≤ 1 →
      ∀ eU : ℝ × ℝ → ℝ, ContinuousOn eU (regionIIRect n c Λ uIn u V) →
      (∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
        (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ) →
      regionIntegral n c Λ u V (fun q =>
        (|q.1| ^ (c ^ 2 + 1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) +
          |q.1| ^ (2 * c ^ 2 + 3 - alphaC c)) * eU q ^ 2) ≤
        C * |u| ^ (δ + 3 - alphaC c + c ^ 2) := by
  let C₁ : ℝ := K ^ (2 * (n : ℝ) - 1) * K
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo := (Eiib299.csq_bounds_of_eq hn hc).1
  have hβ := (SmallB151.two_sub_alphaC_mem n hn c hc).1
  have hrel := (model_exponents hn hc).2.1
  refine ⟨C₁ + K, by positivity, ?_⟩
  intro uIn u V δ hp hnd hu1 eU heU hA2
  have hx : 0 < |u| := abs_pos.mpr
    (((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.1).ne
  have ha₁ : c ^ 2 ≤ (c ^ 2 + 1 - alphaC c) +
      (2 - alphaC c) * (2 * (n : ℝ) - 1) := by nlinarith only [hrel, hqlo]
  have H1 := incoming_monomial_square (a := c ^ 2 + 1 - alphaC c) (b := 2 * (n : ℝ) - 1)
    hn hc hΛ hp hnd hK hVC heU hA2 (by linarith) ha₁
  have H2 := incoming_weighted_square (a := 2 * c ^ 2 + 3 - alphaC c)
    hn hc hΛ hp hnd hK hVC heU hA2 (by linarith)
  have he₁ : δ + (c ^ 2 + 1 - alphaC c) +
      (2 - alphaC c) * (2 * (n : ℝ) - 1) - c ^ 2 + 2 - alphaC c =
      δ + 3 - alphaC c + c ^ 2 := by linarith only [hrel]
  have he₂ : δ + 3 - alphaC c + c ^ 2 ≤
      δ + (2 * c ^ 2 + 3 - alphaC c) - c ^ 2 + 2 - alphaC c := by linarith
  rw [he₁] at H1
  have H2' := H2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hx hu1 he₂) hK.le)
  have hneg := (SmallB151.regionIIRect_geometry hn hc hΛ hp hnd).2.2.1
  have hnegV (q : ℝ × ℝ) (hq : q ∈ regionIIRect n c Λ uIn u V) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1).2.2.2
  have hcont₁ := ((power_fst_continuous hneg (c ^ 2 + 1 - alphaC c)).mul
    (power_snd_continuous hnegV (2 * (n : ℝ) - 1))).mul (heU.pow 2)
  have hcont₂ := (power_fst_continuous hneg (2 * c ^ 2 + 3 - alphaC c)).mul (heU.pow 2)
  have hsplit : regionIntegral n c Λ u V (fun q =>
      (|q.1| ^ (c ^ 2 + 1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) +
        |q.1| ^ (2 * c ^ 2 + 3 - alphaC c)) * eU q ^ 2) =
      regionIntegral n c Λ u V (fun q =>
        |q.1| ^ (c ^ 2 + 1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) * eU q ^ 2) +
      regionIntegral n c Λ u V (fun q => |q.1| ^ (2 * c ^ 2 + 3 - alphaC c) * eU q ^ 2) := by
    unfold regionIntegral
    simp only [add_mul]
    exact iterated_add hn hc hΛ hp hnd hcont₁ hcont₂
  rw [hsplit, add_mul]
  exact add_le_add H1 H2'

end CriticalCollapse.Riia291
