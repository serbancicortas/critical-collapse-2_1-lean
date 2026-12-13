module

public import CriticalCollapse.Proofs.Riia291.EnergyErrorDV
public import CriticalCollapse.Proofs.Riia291.EnergyErrorDu

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory Rii283 Rii283.Bulk

/-- Graph node P:main-proposition-region-ii#improve-A1-dV-energy
(arXiv v1 L.1690–1713): the complete source bulk-estimate chain
on the faithful weighted-error chart carrier. Every source power is retained,
all integrations use the frozen region, and the constant precedes the fields,
corner and bootstrap exponents. Physical source-field instantiation is separate. -/
theorem improveA1DV_energy_of_chart_bounds {n : ℕ} (hn : 4 ≤ n) {c Λ K L : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K) (hL : 0 < L)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c))) :
    ∃ C > 0, ∀ uIn u V δ₁ δ₂ : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V → |u| ≤ 1 →
      ∀ F a b theta eta eU eV : ℝ × ℝ → ℝ,
      let D := regionIIRect n c Λ uIn u V
      ContinuousOn F D → ContinuousOn a D → ContinuousOn b D →
      ContinuousOn theta D → ContinuousOn eta D → ContinuousOn eU D → ContinuousOn eV D →
      (∀ q ∈ D,
        |F q| ≤ L * (|q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (c ^ 2)) ∧
        |a q| ≤ L * |q.1| ^ (c ^ 2) ∧
        |b q| ≤ L * |q.1| ^ (1 - alphaC c) * (|q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (c ^ 2 + 2)) ∧
        |theta q| ≤ L * |q.1| ^ (-(1 / 2) : ℝ) * |q.2| ^ ((n : ℝ) - 1) ∧
        |eta q| ≤ L * |q.1| ^ (-1 : ℝ)) →
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ δ₁ →
      (∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
        (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ₂) →
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 + 1) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 1 + alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => |chartError n F a b theta eta eU eV q * eV q|) ≤
        C * (|u| ^ (δ₁ / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) +
          |u| ^ (δ₁ + c ^ 2 + 1) +
          |u| ^ ((δ₁ + 3 * c ^ 2 + alphaC c + 1) / 2) +
          |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) +
          |u| ^ ((δ₁ + 4 + 2 * c ^ 2 - alphaC c) / 2)) := by
  obtain ⟨CG, hCG, HG⟩ := improveA1DV_energy_geometric_bulk hn hc hΛ hK hVC
  obtain ⟨CE, hCE, HE⟩ := improveA1DV_energy_chart_error hn hc hΛ hK hL hVC
  refine ⟨max CG CE, lt_max_of_lt_left hCG, ?_⟩
  intro uIn u V δ₁ δ₂ hp hnd hu1 F a b theta eta eU eV D hF ha hb htheta heta heU heV hdata hA1 hA2
  obtain ⟨HG1, HG2⟩ := HG uIn u V δ₁ δ₂ hp hnd eU eV heU heV hA1 hA2
  have HE' := HE uIn u V δ₁ δ₂ hp hnd hu1 F a b theta eta eU eV hF ha hb htheta heta heU heV hdata hA1 hA2
  refine ⟨HG1.trans (mul_le_mul_of_nonneg_right (le_max_left CG CE) (by positivity)),
    HG2.trans (mul_le_mul_of_nonneg_right (le_max_left CG CE) (by positivity)),
    HE'.trans (mul_le_mul_of_nonneg_right (le_max_right CG CE) (by positivity))⟩

/-- Graph node P:main-proposition-region-ii#improve-A2-du-energy
(arXiv v1 L.1715–1736): the complete source bulk-estimate chain
on the faithful weighted-error chart carrier. Every source power is retained,
all integrations use the frozen region, and the constant precedes the fields,
corner and bootstrap exponents. Physical source-field instantiation is separate. -/
theorem improveA2Du_energy_of_chart_bounds {n : ℕ} (hn : 4 ≤ n) {c Λ K L : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K) (hL : 0 < L)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c))) :
    ∃ C > 0, ∀ uIn u V δ₁ δ₂ : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V → |u| ≤ 1 →
      ∀ F a b theta eta eU eV : ℝ × ℝ → ℝ,
      let D := regionIIRect n c Λ uIn u V
      ContinuousOn F D → ContinuousOn a D → ContinuousOn b D →
      ContinuousOn theta D → ContinuousOn eta D → ContinuousOn eU D → ContinuousOn eV D →
      (∀ q ∈ D,
        |F q| ≤ L * (|q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (c ^ 2)) ∧
        |a q| ≤ L * |q.1| ^ (c ^ 2) ∧
        |b q| ≤ L * |q.1| ^ (1 - alphaC c) * (|q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (c ^ 2 + 2)) ∧
        |theta q| ≤ L * |q.1| ^ (-(1 / 2) : ℝ) * |q.2| ^ ((n : ℝ) - 1) ∧
        |eta q| ≤ L * |q.1| ^ (-1 : ℝ)) →
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ δ₁ →
      (∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
        (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ₂) →
      2 - alphaC c < δ₁ →
      (∀ t ∈ Icc u (uCurve c Λ (-|V| ^ (2 * n))),
        (∫ W in coordV n (vCurve c Λ t)..V, eV (t, W) ^ 2) ≤ |t| ^ δ₁) →
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 1 - alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2) * |chartError n F a b theta eta eU eV q * eU q|) ≤
        C * (|u| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c) +
          |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) +
          |u| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) +
          |u| ^ (δ₂ + 3 - alphaC c + c ^ 2) +
          |u| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2)) := by
  obtain ⟨CE, hCE, HE⟩ := improveA2Du_energy_chart_error hn hc hΛ hK hL hVC
  let CG : ℝ := ((c ^ 2 + 1 - alphaC c)⁻¹ + K) / 2
  let C : ℝ := 1 + |CG| + CE
  have hCE_le : CE ≤ C := by dsimp [C]; linarith [abs_nonneg CG]
  have hCG_le : CG ≤ C := by dsimp [C]; linarith [le_abs_self CG]
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro uIn u V δ₁ δ₂ hp hnd hu1 F a b theta eta eU eV D hF ha hb htheta heta heU heV hdata hA1 hA2 hδ₁ hFlux
  have HG := improveA2Du_energy_first_bulk hn hc hΛ hp hnd hK hVC heU heV hFlux hA2 hδ₁
  have HE' := HE uIn u V δ₁ δ₂ hp hnd hu1 F a b theta eta eU eV hF ha hb htheta heta heU heV hdata hA1 hA2
  exact ⟨HG.trans (mul_le_mul_of_nonneg_right hCG_le (by positivity)),
    HE'.trans (mul_le_mul_of_nonneg_right hCE_le (by positivity))⟩

end CriticalCollapse.Riia291
