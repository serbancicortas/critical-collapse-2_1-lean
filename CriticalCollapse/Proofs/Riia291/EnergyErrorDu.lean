module

public import CriticalCollapse.Proofs.Riia291.EnergyCore

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory Rii283 Rii283.Bulk

/-- Graph node P:main-proposition-region-ii#improve-A2-du-energy
(arXiv v1 L.1718–1734): all five pieces of the weighted Err bulk term, assembled
from the actual source monomial estimates. The coefficient is fixed before
the source rectangle, fields, and bootstrap exponents. The pointwise input
clauses are precisely the Fa, radius-difference, and approximate-scalar bounds
used at these source lines, in the (u,V) chart. -/
theorem improveA2Du_energy_chart_error {n : ℕ} (hn : 4 ≤ n) {c Λ K L : ℝ}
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
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2) * |chartError n F a b theta eta eU eV q * eU q|) ≤
        C * (|u| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c) +
          |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) +
          |u| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) +
          |u| ^ (δ₂ + 3 - alphaC c + c ^ 2) +
          |u| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2)) := by
  obtain ⟨CF, hCF, HF⟩ := improveA2Du_energy_fa_models hn hc hΛ hK hVC
  obtain ⟨CS, hCS, HS⟩ := improveA2Du_energy_second_approx_model hn hc hΛ hK hVC
  obtain ⟨CM, hCM, HM⟩ := improveA2Du_energy_last_error_square hn hc hΛ hK hVC
  obtain ⟨CA, hCA, HA⟩ := improveA2Du_energy_last_approx_models hn hc hΛ hK hVC
  let CP : ℝ := (1 + K) / 2
  have hCP : 0 < CP := by dsimp [CP]; positivity
  let B1 : ℝ := L * CF
  have hB1 : 0 < B1 := by dsimp [B1]; positivity
  let B2 : ℝ := L * CP
  have hB2 : 0 < B2 := by dsimp [B2]; positivity
  let B3 : ℝ := L ^ 2 * CS
  have hB3 : 0 < B3 := by dsimp [B3]; positivity
  let B4 : ℝ := L * CM
  have hB4 : 0 < B4 := by dsimp [B4]; positivity
  let B5 : ℝ := L ^ 2 * CA
  have hB5 : 0 < B5 := by dsimp [B5]; positivity
  let C := B1 + B2 + B3 + B4 + B5
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro uIn u V δ₁ δ₂ hp hnd hu1 F a b theta eta eU eV D hF ha hb htheta heta heU heV hdata hA1 hA2
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  have hneg := hgeom.2.2.1
  have hnegV (q : ℝ × ℝ) (hq : q ∈ D) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1).2.2.2
  let f1 : ℝ × ℝ → ℝ := fun q => (|q.1| ^ (c ^ 2 + 1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (2 * c ^ 2)) * |eU q|
  let f2 : ℝ × ℝ → ℝ := fun q => |q.1| ^ (2 * c ^ 2) * |eU q * eV q|
  let f3 : ℝ × ℝ → ℝ := fun q => |q.1| ^ (2 * c ^ 2 - 1 / 2) * |q.2| ^ ((n : ℝ) - 1) * |eU q|
  let f4 : ℝ × ℝ → ℝ := fun q => (|q.1| ^ (c ^ 2 + 1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (2 * c ^ 2 + 3 - alphaC c)) * eU q ^ 2
  let f5 : ℝ × ℝ → ℝ := fun q => (|q.1| ^ (c ^ 2 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (2 * c ^ 2 + 2 - alphaC c)) * |eU q|
  have hf1 : ContinuousOn f1 D :=
    (((power_fst_continuous hneg (c ^ 2 + 1 / 2 - alphaC c)).mul (power_snd_continuous hnegV ((n : ℝ) - 1))).add
      (power_fst_continuous hneg (2 * c ^ 2))).mul heU.abs
  have hf2 : ContinuousOn f2 D := (power_fst_continuous hneg (2 * c ^ 2)).mul (heU.mul heV).abs
  have hf3 : ContinuousOn f3 D := ((power_fst_continuous hneg (2 * c ^ 2 - 1 / 2)).mul
    (power_snd_continuous hnegV ((n : ℝ) - 1))).mul heU.abs
  have hf4 : ContinuousOn f4 D :=
    (((power_fst_continuous hneg (c ^ 2 + 1 - alphaC c)).mul (power_snd_continuous hnegV (2 * (n : ℝ) - 1))).add
      (power_fst_continuous hneg (2 * c ^ 2 + 3 - alphaC c))).mul (heU.pow 2)
  have hf5 : ContinuousOn f5 D :=
    (((power_fst_continuous hneg (c ^ 2 - alphaC c)).mul (power_snd_continuous hnegV (2 * (n : ℝ) - 1))).add
      (power_fst_continuous hneg (2 * c ^ 2 + 2 - alphaC c))).mul heU.abs
  let fs : List (ℝ × ℝ → ℝ) :=
    [fun q => L * f1 q, fun q => L * f2 q, fun q => L ^ 2 * f3 q,
      fun q => L * f4 q, fun q => L ^ 2 * f5 q]
  have hfs : ∀ f ∈ fs, ContinuousOn f D := by
    intro f hf
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact continuousOn_const.mul hf1
    · exact continuousOn_const.mul hf2
    · exact continuousOn_const.mul hf3
    · exact continuousOn_const.mul hf4
    · exact continuousOn_const.mul hf5
  have hpoint (q : ℝ × ℝ) (hq : q ∈ D) :
      |q.1| ^ (c ^ 2) * |chartError n F a b theta eta eU eV q * eU q| ≤
      (fs.map (fun f => f q)).sum := by
    obtain ⟨hFq, haq, hbq, hθq, hηq⟩ := hdata q hq
    have hx : 0 < |q.1| := abs_pos.mpr (hneg q hq).ne
    have hy : 0 < |q.2| := abs_pos.mpr (hnegV q hq).ne
    have H := chartError_pointwise_bound (eU := eU q) (eV := eV q) hn hx hy hL.le hFq haq hbq hθq hηq
    have H' := mul_le_mul_of_nonneg_right H
      (mul_nonneg (Real.rpow_nonneg hx.le (c ^ 2)) (abs_nonneg (eU q)))
    have hp1 : |q.1| ^ (c ^ 2 + 1 / 2 - alphaC c) = |q.1| ^ (c ^ 2) * |q.1| ^ (1 / 2 - alphaC c) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hp2 : |q.1| ^ (2 * c ^ 2) = |q.1| ^ (c ^ 2) * |q.1| ^ (c ^ 2) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hp3 : |q.1| ^ (2 * c ^ 2 - 1 / 2) = |q.1| ^ (c ^ 2) * |q.1| ^ (c ^ 2 - 1 / 2) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hp4 : |q.1| ^ (c ^ 2 + 1 - alphaC c) = |q.1| ^ (c ^ 2) * |q.1| ^ (1 - alphaC c) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hp5 : |q.1| ^ (2 * c ^ 2 + 3 - alphaC c) = |q.1| ^ (c ^ 2) * |q.1| ^ (c ^ 2 + 3 - alphaC c) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hp6 : |q.1| ^ (c ^ 2 - alphaC c) = |q.1| ^ (c ^ 2) * |q.1| ^ (-alphaC c) := by
      rw [← Real.rpow_add hx]
      congr 1
    have hp7 : |q.1| ^ (2 * c ^ 2 + 2 - alphaC c) = |q.1| ^ (c ^ 2) * |q.1| ^ (c ^ 2 + 2 - alphaC c) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hw : |q.1| ^ (1 - alphaC c) *
        (|q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (c ^ 2 + 2)) =
        |q.1| ^ (1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) +
          |q.1| ^ (c ^ 2 + 3 - alphaC c) := by
      rw [mul_add, ← Real.rpow_add hx]
      congr 2
      ring
    convert H' using 1
    · dsimp [chartError]
      rw [abs_mul]
      ring
    · dsimp [fs, f1, f2, f3, f4, f5]
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, abs_mul]
      rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hw, ← sq_abs (eU q)]
      ring
  have hErr := chartError_continuousOn (n := n) hF ha hb htheta heta heU heV
  have hmono := Eii303.regionIIRect_iterated_u_mono hn hc hΛ hp hnd
    ((power_fst_continuous hneg (c ^ 2)).mul (hErr.mul heU).abs)
    (continuousOn_list_sum fs hfs) hpoint
  change regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2) * |chartError n F a b theta eta eU eV q * eU q|) ≤
    regionIntegral n c Λ u V (fun q => (fs.map (fun f => f q)).sum) at hmono
  rw [regionIntegral_list_sum hn hc hΛ hp hnd fs hfs] at hmono
  simp only [fs, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero,
    regionIntegral_const_mul] at hmono
  have HI1 : regionIntegral n c Λ u V f1 ≤ CF * |u| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c) := HF uIn u V δ₂ hp hnd hu1 eU heU hA2
  have hc1 : B1 ≤ C := by dsimp [C]; linarith
  have HB1 : L * regionIntegral n c Λ u V f1 ≤ C * |u| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c) := by
    calc
      _ ≤ L * (CF * |u| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c)) :=
        mul_le_mul_of_nonneg_left HI1 (by positivity)
      _ = B1 * |u| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c) := by dsimp [B1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg (abs_nonneg u) _)
  have HI2 : regionIntegral n c Λ u V f2 ≤ CP * |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) := improveA2Du_energy_second_error_product hn hc hΛ hp hnd hK hVC heU heV hA1 hA2
  have hc2 : B2 ≤ C := by dsimp [C]; linarith
  have HB2 : L * regionIntegral n c Λ u V f2 ≤ C * |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) := by
    calc
      _ ≤ L * (CP * |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2)) :=
        mul_le_mul_of_nonneg_left HI2 (by positivity)
      _ = B2 * |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) := by dsimp [B2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc2 (Real.rpow_nonneg (abs_nonneg u) _)
  have HI3 : regionIntegral n c Λ u V f3 ≤ CS * |u| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) := HS uIn u V δ₂ hp hnd eU heU hA2
  have hc3 : B3 ≤ C := by dsimp [C]; linarith
  have HB3 : L ^ 2 * regionIntegral n c Λ u V f3 ≤ C * |u| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) := by
    calc
      _ ≤ L ^ 2 * (CS * |u| ^ (δ₂ / 2 + 2 * c ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left HI3 (by positivity)
      _ = B3 * |u| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) := by dsimp [B3]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc3 (Real.rpow_nonneg (abs_nonneg u) _)
  have HI4 : regionIntegral n c Λ u V f4 ≤ CM * |u| ^ (δ₂ + 3 - alphaC c + c ^ 2) := HM uIn u V δ₂ hp hnd hu1 eU heU hA2
  have hc4 : B4 ≤ C := by dsimp [C]; linarith
  have HB4 : L * regionIntegral n c Λ u V f4 ≤ C * |u| ^ (δ₂ + 3 - alphaC c + c ^ 2) := by
    calc
      _ ≤ L * (CM * |u| ^ (δ₂ + 3 - alphaC c + c ^ 2)) :=
        mul_le_mul_of_nonneg_left HI4 (by positivity)
      _ = B4 * |u| ^ (δ₂ + 3 - alphaC c + c ^ 2) := by dsimp [B4]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc4 (Real.rpow_nonneg (abs_nonneg u) _)
  have HI5 : regionIntegral n c Λ u V f5 ≤ CA * |u| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2) := HA uIn u V δ₂ hp hnd hu1 eU heU hA2
  have hc5 : B5 ≤ C := by dsimp [C]; linarith
  have HB5 : L ^ 2 * regionIntegral n c Λ u V f5 ≤ C * |u| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2) := by
    calc
      _ ≤ L ^ 2 * (CA * |u| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2)) :=
        mul_le_mul_of_nonneg_left HI5 (by positivity)
      _ = B5 * |u| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2) := by dsimp [B5]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc5 (Real.rpow_nonneg (abs_nonneg u) _)
  have H := hmono.trans (add_le_add HB1 (add_le_add HB2 (add_le_add HB3 (add_le_add HB4 HB5))))
  convert H using 1
  ring

end CriticalCollapse.Riia291
