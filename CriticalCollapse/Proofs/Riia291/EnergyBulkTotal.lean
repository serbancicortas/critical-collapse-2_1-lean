module

public import CriticalCollapse.Proofs.Riia291.EnergyBulk

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory Rii283 Rii283.Bulk

/-- Graph node P:main-proposition-region-ii#improve-A1-dV-energy
(arXiv v1 L.1690–1713): the complete weighted bulk right-hand
side with all source powers, on the faithful chart carrier. -/
theorem improveA1DV_energy_total_chart_bulk {n : ℕ} (hn : 4 ≤ n) {c Λ K L : ℝ}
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
      regionIntegral n c Λ u V (fun q => kappaLN n c Λ * (|q.1| ^ (c ^ 2 + 1) * |eU q * eV q|) +
          (n : ℝ) * (|q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * |eU q * eV q|) +
          (n : ℝ) * |chartError n F a b theta eta eU eV q * eV q|) ≤
        C * (|u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) +
          |u| ^ ((δ₁ + δ₂ + c ^ 2 + 1 + alphaC c) / 2) +
          |u| ^ (δ₁ / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) +
          |u| ^ (δ₁ + c ^ 2 + 1) +
          |u| ^ ((δ₁ + 3 * c ^ 2 + alphaC c + 1) / 2) +
          |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) +
          |u| ^ ((δ₁ + 4 + 2 * c ^ 2 - alphaC c) / 2)) := by
  obtain ⟨CB, hCB, HB⟩ := improveA1DV_energy_of_chart_bounds hn hc hΛ hK hL hVC
  let κ := kappaLN n c Λ
  have hκ : 0 ≤ κ := by dsimp [κ, kappaLN]; positivity
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  let C : ℝ := CB * (κ + (n : ℝ))
  have hC : 0 < C := mul_pos hCB (by linarith)
  have hkCB : κ * CB ≤ C := by dsimp [C]; nlinarith [mul_nonneg hCB.le (show (0 : ℝ) ≤ n by positivity)]
  have hnCB : (n : ℝ) * CB ≤ C := by dsimp [C]; nlinarith [mul_nonneg hCB.le hκ]
  refine ⟨C, hC, ?_⟩
  intro uIn u V δ₁ δ₂ hp hnd hu1 F a b theta eta eU eV D hF ha hb htheta heta heU heV hdata hA1 hA2
  obtain ⟨H1, H2, H3⟩ := HB uIn u V δ₁ δ₂ hp hnd hu1 F a b theta eta eU eV hF ha hb htheta heta heU heV hdata hA1 hA2
  have hneg := (SmallB151.regionIIRect_geometry hn hc hΛ hp hnd).2.2.1
  have hnegV (q : ℝ × ℝ) (hq : q ∈ D) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1).2.2.2
  have hErr := chartError_continuousOn (n := n) hF ha hb htheta heta heU heV
  let g1 : ℝ × ℝ → ℝ := fun q => |q.1| ^ (c ^ 2 + 1) * |eU q * eV q|
  let g2 : ℝ × ℝ → ℝ := fun q => |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * |eU q * eV q|
  let g3 : ℝ × ℝ → ℝ := fun q => |chartError n F a b theta eta eU eV q * eV q|
  have hg1 : ContinuousOn g1 D := (power_fst_continuous hneg _).mul (heU.mul heV).abs
  have hg2 : ContinuousOn g2 D :=
    (((continuous_abs.comp continuous_fst).continuousOn.inv₀
      (fun q hq => (abs_pos.mpr (hneg q hq).ne).ne')).mul
        (power_snd_continuous hnegV _)).mul (heU.mul heV).abs
  have hg3 : ContinuousOn g3 D := (hErr.mul heV).abs
  have hsplit : regionIntegral n c Λ u V (fun q => κ * g1 q + (n : ℝ) * g2 q + (n : ℝ) * g3 q) =
      κ * regionIntegral n c Λ u V g1 + (n : ℝ) * regionIntegral n c Λ u V g2 +
        (n : ℝ) * regionIntegral n c Λ u V g3 := by
    rw [regionIntegral_add hn hc hΛ hp hnd
      (f := fun q => κ * g1 q + (n : ℝ) * g2 q) (g := fun q => (n : ℝ) * g3 q)
      ((continuousOn_const.mul hg1).add (continuousOn_const.mul hg2)) (continuousOn_const.mul hg3),
      regionIntegral_add hn hc hΛ hp hnd
      (f := fun q => κ * g1 q) (g := fun q => (n : ℝ) * g2 q)
      (continuousOn_const.mul hg1) (continuousOn_const.mul hg2)]
    simp only [regionIntegral_const_mul]
  have HE1 : κ * regionIntegral n c Λ u V g1 ≤ C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) := by
    calc
      _ ≤ κ * (CB * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2)) := mul_le_mul_of_nonneg_left H1 (by positivity)
      _ = (κ * CB) * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hkCB (by positivity)
  have HE2 : (n : ℝ) * regionIntegral n c Λ u V g2 ≤ C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 1 + alphaC c) / 2) := by
    calc
      _ ≤ (n : ℝ) * (CB * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 1 + alphaC c) / 2)) := mul_le_mul_of_nonneg_left H2 (by positivity)
      _ = ((n : ℝ) * CB) * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 1 + alphaC c) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hnCB (by positivity)
  have HE3 : (n : ℝ) * regionIntegral n c Λ u V g3 ≤ C * (|u| ^ (δ₁ / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) + |u| ^ (δ₁ + c ^ 2 + 1) + |u| ^ ((δ₁ + 3 * c ^ 2 + alphaC c + 1) / 2) + |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) + |u| ^ ((δ₁ + 4 + 2 * c ^ 2 - alphaC c) / 2)) := by
    calc
      _ ≤ (n : ℝ) * (CB * (|u| ^ (δ₁ / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) + |u| ^ (δ₁ + c ^ 2 + 1) + |u| ^ ((δ₁ + 3 * c ^ 2 + alphaC c + 1) / 2) + |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) + |u| ^ ((δ₁ + 4 + 2 * c ^ 2 - alphaC c) / 2))) := mul_le_mul_of_nonneg_left H3 (by positivity)
      _ = ((n : ℝ) * CB) * (|u| ^ (δ₁ / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) + |u| ^ (δ₁ + c ^ 2 + 1) + |u| ^ ((δ₁ + 3 * c ^ 2 + alphaC c + 1) / 2) + |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) + |u| ^ ((δ₁ + 4 + 2 * c ^ 2 - alphaC c) / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hnCB (by positivity)
  change regionIntegral n c Λ u V (fun q => κ * g1 q + (n : ℝ) * g2 q + (n : ℝ) * g3 q) ≤ _
  rw [hsplit]
  have H := add_le_add (add_le_add HE1 HE2) HE3
  convert H using 1
  ring

/-- Graph node P:main-proposition-region-ii#improve-A2-du-energy
(arXiv v1 L.1715–1736): the complete weighted bulk right-hand
side with all source powers, on the faithful chart carrier. -/
theorem improveA2Du_energy_total_chart_bulk {n : ℕ} (hn : 4 ≤ n) {c Λ K L : ℝ}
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
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q| +
          |q.1| ^ (c ^ 2) * |chartError n F a b theta eta eU eV q * eU q|) ≤
        C * (|u| ^ ((δ₁ + δ₂ + c ^ 2 + 1 - alphaC c) / 2) +
          |u| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c) +
          |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) +
          |u| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) +
          |u| ^ (δ₂ + 3 - alphaC c + c ^ 2) +
          |u| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2)) := by
  obtain ⟨CB, hCB, HB⟩ := improveA2Du_energy_of_chart_bounds hn hc hΛ hK hL hVC
  refine ⟨CB, hCB, ?_⟩
  intro uIn u V δ₁ δ₂ hp hnd hu1 F a b theta eta eU eV D hF ha hb htheta heta heU heV hdata hA1 hA2 hδ₁ hFlux
  obtain ⟨H1, H2⟩ := HB uIn u V δ₁ δ₂ hp hnd hu1 F a b theta eta eU eV hF ha hb htheta heta heU heV hdata hA1 hA2 hδ₁ hFlux
  have hneg := (SmallB151.regionIIRect_geometry hn hc hΛ hp hnd).2.2.1
  have hnegV (q : ℝ × ℝ) (hq : q ∈ D) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1).2.2.2
  have hErr := chartError_continuousOn (n := n) hF ha hb htheta heta heU heV
  let g1 : ℝ × ℝ → ℝ := fun q => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q|
  let g2 : ℝ × ℝ → ℝ := fun q => |q.1| ^ (c ^ 2) * |chartError n F a b theta eta eU eV q * eU q|
  have hg1 : ContinuousOn g1 D := (power_fst_continuous hneg _).mul (heU.mul heV).abs
  have hg2 : ContinuousOn g2 D := (power_fst_continuous hneg _).mul (hErr.mul heU).abs
  change regionIntegral n c Λ u V (fun q => g1 q + g2 q) ≤ _
  rw [regionIntegral_add hn hc hΛ hp hnd hg1 hg2]
  have H := add_le_add H1 H2
  convert H using 1
  ring

end CriticalCollapse.Riia291
