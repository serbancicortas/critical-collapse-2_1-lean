module

public import CriticalCollapse.Proofs.Riia291.EnergyBulk

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory Riia291 Rii283.Bulk

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1691–1734): all thirteen displayed bulk
integrals with the actual weighted Fa in both forcing terms. -/
theorem energy_bulk_pieces_fixed_c {n : ℕ} (hn : 4 ≤ n) {c Λ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (L : ℝ) (hL : 0 < L) :
    ∃ C > 0,
    ∀ uIn u V δ₁ δ₂ : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V → |u| ≤ 1 →
      ∀ F eU eV : ℝ × ℝ → ℝ,
      let D := regionIIRect n c Λ uIn u V
      ContinuousOn F D → ContinuousOn eU D → ContinuousOn eV D →
      (∀ q ∈ D, |F q| ≤ L *
        (|q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (c ^ 2))) →
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ δ₁ →
      (∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
        (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ₂) →
      2 - alphaC c < δ₁ →
      (∀ t ∈ Icc u (uCurve c Λ (-|V| ^ (2 * n))),
        (∫ W in coordV n (vCurve c Λ t)..V, eV (t, W) ^ 2) ≤ |t| ^ δ₁) →
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 + 1) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 1 + alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => |F q * eV q|) ≤
        C * |u| ^ (δ₁ / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) ∧
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2) * eV q ^ 2) ≤
        C * |u| ^ (δ₁ + c ^ 2 + 1) ∧
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 - 1 / 2) * |q.2| ^ ((n : ℝ) - 1) * |eV q|) ≤
        C * |u| ^ ((δ₁ + 3 * c ^ 2 + alphaC c + 1) / 2) ∧
      regionIntegral n c Λ u V (fun q => (|q.1| ^ (1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (c ^ 2 + 3 - alphaC c)) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => (|q.1| ^ (-alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (c ^ 2 + 2 - alphaC c)) * |eV q|) ≤
        C * |u| ^ ((δ₁ + 4 + 2 * c ^ 2 - alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 1 - alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2) * |F q * eU q|) ≤
        C * |u| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c) ∧
      regionIntegral n c Λ u V (fun q => |q.1| ^ (2 * c ^ 2 - 1 / 2) * |q.2| ^ ((n : ℝ) - 1) * |eU q|) ≤
        C * |u| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) ∧
      regionIntegral n c Λ u V (fun q => |q.1| ^ (2 * c ^ 2) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => (|q.1| ^ (c ^ 2 + 1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (2 * c ^ 2 + 3 - alphaC c)) * eU q ^ 2) ≤
        C * |u| ^ (δ₂ + 3 - alphaC c + c ^ 2) ∧
      regionIntegral n c Λ u V (fun q => (|q.1| ^ (c ^ 2 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (2 * c ^ 2 + 2 - alphaC c)) * |eU q|) ≤
        C * |u| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2) := by
  obtain ⟨K, hK, hVC⟩ := SmallB151.VC_eq_neg n (by omega : 1 ≤ n) c hc Λ hΛ
  obtain ⟨CG, hCG, HG⟩ := improveA1DV_energy_geometric_bulk hn hc hΛ hK hVC
  obtain ⟨CF, hCF, HF⟩ := improveA1DV_energy_fa_models hn hc hΛ hK hVC
  obtain ⟨CS, hCS, HS⟩ := improveA1DV_energy_second_approx_model hn hc hΛ hK hVC
  obtain ⟨CM, hCM, HM⟩ := improveA1DV_energy_last_error_product hn hc hΛ hK hVC
  obtain ⟨CA, hCA, HA⟩ := improveA1DV_energy_last_approx_models hn hc hΛ hK hVC
  obtain ⟨DF, hDF, JF⟩ := improveA2Du_energy_fa_models hn hc hΛ hK hVC
  obtain ⟨DS, hDS, JS⟩ := improveA2Du_energy_second_approx_model hn hc hΛ hK hVC
  obtain ⟨DM, hDM, JM⟩ := improveA2Du_energy_last_error_square hn hc hΛ hK hVC
  obtain ⟨DA, hDA, JA⟩ := improveA2Du_energy_last_approx_models hn hc hΛ hK hVC
  let Cg := ((c ^ 2 + 1 - alphaC c)⁻¹ + K) / 2
  let Cp := (1 + K) / 2
  let C := max 1 (max CG (max (L * CF) (max CS (max CM (max CA (max |Cg| (max (L * DF) (max DS (max Cp (max DM DA))))))))))
  have hCp : 0 < Cp := by dsimp [Cp]; positivity
  have hC : 0 < C := one_pos.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro uIn u V δ₁ δ₂ hp hnd hu1 F eU eV D hF heU heV hFa hA1 hA2 hδ hFlux
  have hG := HG uIn u V δ₁ δ₂ hp hnd eU eV heU heV hA1 hA2
  have h1 := HF uIn u V δ₁ hp hnd hu1 eV heV hA1
  have h2 := improveA1DV_energy_second_error_square hn hc hΛ hp hnd hK hVC heV hA1
  have h3 := HS uIn u V δ₁ hp hnd eV heV hA1
  have h4 := HM uIn u V δ₁ δ₂ hp hnd hu1 eU eV heU heV hA1 hA2
  have h5 := HA uIn u V δ₁ hp hnd hu1 eV heV hA1
  have jG := improveA2Du_energy_first_bulk hn hc hΛ hp hnd hK hVC heU heV hFlux hA2 hδ
  have j1 := JF uIn u V δ₂ hp hnd hu1 eU heU hA2
  have j2 := JS uIn u V δ₂ hp hnd eU heU hA2
  have j3 := improveA2Du_energy_second_error_product hn hc hΛ hp hnd hK hVC heU heV hA1 hA2
  have j4 := JM uIn u V δ₂ hp hnd hu1 eU heU hA2
  have j5 := JA uIn u V δ₂ hp hnd hu1 eU heU hA2
  have hneg := (SmallB151.regionIIRect_geometry hn hc hΛ hp hnd).2.2.1
  have hnegV (q : ℝ × ℝ) (hq : q ∈ D) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn q).1 hq.1).2.2.2
  have hmodel : ContinuousOn (fun q : ℝ × ℝ =>
      |q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (c ^ 2)) D :=
    ((power_fst_continuous hneg _).mul (power_snd_continuous hnegV _)).add (power_fst_continuous hneg _)
  have hmF := Eii303.regionIIRect_iterated_u_mono hn hc hΛ hp hnd
    (F := fun q => |F q * eV q|)
    (G := fun q => L * ((|q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (c ^ 2)) * |eV q|))
    (hF.mul heV).abs (continuousOn_const.mul (hmodel.mul heV.abs)) (by
      intro q hq
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hFa q hq) (abs_nonneg (eV q))).trans_eq (by ring))
  change regionIntegral n c Λ u V (fun q => |F q * eV q|) ≤
    regionIntegral n c Λ u V (fun q => L *
      ((|q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (c ^ 2)) * |eV q|)) at hmF
  rw [regionIntegral_const_mul] at hmF
  have hjmodel : ContinuousOn (fun q : ℝ × ℝ =>
      |q.1| ^ (c ^ 2 + 1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (2 * c ^ 2)) D :=
    ((power_fst_continuous hneg _).mul (power_snd_continuous hnegV _)).add (power_fst_continuous hneg _)
  have jmF := Eii303.regionIIRect_iterated_u_mono hn hc hΛ hp hnd
    (F := fun q => |q.1| ^ (c ^ 2) * |F q * eU q|)
    (G := fun q => L * ((|q.1| ^ (c ^ 2 + 1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (2 * c ^ 2)) * |eU q|))
    ((power_fst_continuous hneg _).mul (hF.mul heU).abs)
    (continuousOn_const.mul (hjmodel.mul heU.abs)) (by
      intro q hq
      rw [abs_mul]
      have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hFa q hq) (abs_nonneg (eU q)))
        (Real.rpow_nonneg (abs_nonneg q.1) (c ^ 2))
      have hx := abs_pos.mpr (hneg q hq).ne
      have hp1 : |q.1| ^ (c ^ 2 + 1 / 2 - alphaC c) =
          |q.1| ^ (c ^ 2) * |q.1| ^ (1 / 2 - alphaC c) := by
        rw [← Real.rpow_add hx]; congr 1; ring
      have hp2 : |q.1| ^ (2 * c ^ 2) = |q.1| ^ (c ^ 2) * |q.1| ^ (c ^ 2) := by
        rw [← Real.rpow_add hx]; congr 1; ring
      convert H using 1
      rw [hp1, hp2]
      ring)
  change regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2) * |F q * eU q|) ≤
    regionIntegral n c Λ u V (fun q => L *
      ((|q.1| ^ (c ^ 2 + 1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (2 * c ^ 2)) * |eU q|)) at jmF
  rw [regionIntegral_const_mul] at jmF
  have hc1 : 1 ≤ C := by
    dsimp only [C]
    exact le_max_left _ _
  have hcG : CG ≤ C := by
    dsimp only [C]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hcF : L * CF ≤ C := by
    dsimp only [C]
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hcS : CS ≤ C := by
    dsimp only [C]
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hcM : CM ≤ C := by
    dsimp only [C]
    exact le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hcA : CA ≤ C := by
    dsimp only [C]
    exact le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hcgAbs : |Cg| ≤ C := by
    dsimp only [C]
    exact le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hcDF : L * DF ≤ C := by
    dsimp only [C]
    exact le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hcDS : DS ≤ C := by
    dsimp only [C]
    exact le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hcCp : Cp ≤ C := by
    dsimp only [C]
    exact le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hcDM : DM ≤ C := by
    dsimp only [C]
    exact le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hcDA : DA ≤ C := by
    dsimp only [C]
    exact le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_rfl) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hcg : Cg ≤ C := (le_abs_self Cg).trans hcgAbs
  have hFbound := hmF.trans (mul_le_mul_of_nonneg_left h1 hL.le)
  have jFbound := jmF.trans (mul_le_mul_of_nonneg_left j1 hL.le)
  rw [← mul_assoc] at hFbound jFbound
  refine ⟨hG.1.trans (mul_le_mul_of_nonneg_right hcG (by positivity)),
    hG.2.trans (mul_le_mul_of_nonneg_right hcG (by positivity)),
    hFbound.trans (mul_le_mul_of_nonneg_right hcF (by positivity)),
    h2.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg (abs_nonneg u) (δ₁ + c ^ 2 + 1))),
    h3.trans (mul_le_mul_of_nonneg_right hcS (by positivity)),
    h4.trans (mul_le_mul_of_nonneg_right hcM (by positivity)),
    h5.trans (mul_le_mul_of_nonneg_right hcA (by positivity)),
    jG.trans (mul_le_mul_of_nonneg_right hcg (by positivity)),
    jFbound.trans (mul_le_mul_of_nonneg_right hcDF (by positivity)),
    j2.trans (mul_le_mul_of_nonneg_right hcDS (by positivity)),
    j3.trans (mul_le_mul_of_nonneg_right hcCp (by positivity)),
    j4.trans (mul_le_mul_of_nonneg_right hcDM (by positivity)),
    j5.trans (mul_le_mul_of_nonneg_right hcDA (by positivity))⟩

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1691–1734): a common constant for all thirteen
bulk estimates, chosen before either canonical sign and every source field. -/
theorem energy_bulk_pieces_uniform (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (L : ℝ) (hL : 0 < L) :
    ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
    ∀ uIn u V δ₁ δ₂ : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V → |u| ≤ 1 →
      ∀ F eU eV : ℝ × ℝ → ℝ,
      let D := regionIIRect n c Λ uIn u V
      ContinuousOn F D → ContinuousOn eU D → ContinuousOn eV D →
      (∀ q ∈ D, |F q| ≤ L *
        (|q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (c ^ 2))) →
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ δ₁ →
      (∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
        (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ₂) →
      2 - alphaC c < δ₁ →
      (∀ t ∈ Icc u (uCurve c Λ (-|V| ^ (2 * n))),
        (∫ W in coordV n (vCurve c Λ t)..V, eV (t, W) ^ 2) ≤ |t| ^ δ₁) →
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 + 1) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 1 + alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => |F q * eV q|) ≤
        C * |u| ^ (δ₁ / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) ∧
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2) * eV q ^ 2) ≤
        C * |u| ^ (δ₁ + c ^ 2 + 1) ∧
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 - 1 / 2) * |q.2| ^ ((n : ℝ) - 1) * |eV q|) ≤
        C * |u| ^ ((δ₁ + 3 * c ^ 2 + alphaC c + 1) / 2) ∧
      regionIntegral n c Λ u V (fun q => (|q.1| ^ (1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (c ^ 2 + 3 - alphaC c)) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => (|q.1| ^ (-alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (c ^ 2 + 2 - alphaC c)) * |eV q|) ≤
        C * |u| ^ ((δ₁ + 4 + 2 * c ^ 2 - alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 1 - alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2) * |F q * eU q|) ≤
        C * |u| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c) ∧
      regionIntegral n c Λ u V (fun q => |q.1| ^ (2 * c ^ 2 - 1 / 2) * |q.2| ^ ((n : ℝ) - 1) * |eU q|) ≤
        C * |u| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) ∧
      regionIntegral n c Λ u V (fun q => |q.1| ^ (2 * c ^ 2) * |eU q * eV q|) ≤
        C * |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) ∧
      regionIntegral n c Λ u V (fun q => (|q.1| ^ (c ^ 2 + 1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (2 * c ^ 2 + 3 - alphaC c)) * eU q ^ 2) ≤
        C * |u| ^ (δ₂ + 3 - alphaC c + c ^ 2) ∧
      regionIntegral n c Λ u V (fun q => (|q.1| ^ (c ^ 2 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (2 * c ^ 2 + 2 - alphaC c)) * |eU q|) ≤
        C * |u| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := div_nonneg (by linarith) (by positivity)
  let cP := Real.sqrt q
  have hcP : cP ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq
  have hcN : (-cP) ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := by simpa only [neg_sq] using hcP
  obtain ⟨CP, hCP, HP⟩ := energy_bulk_pieces_fixed_c hn hcP hΛ L hL
  obtain ⟨CN, hCN, HN⟩ := energy_bulk_pieces_fixed_c hn hcN hΛ L hL
  refine ⟨max CP CN, hCP.trans_le (le_max_left _ _), ?_⟩
  intro c hc uIn u V δ₁ δ₂ hp hnd hu1 F eU eV D hF heU heV hFa hA1 hA2 hδ hFlux
  have hsign : c = cP ∨ c = -cP := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hcP.symm)
  rcases hsign with rfl | rfl
  · obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13⟩ := HP uIn u V δ₁ δ₂ hp hnd hu1 F eU eV hF heU heV hFa hA1 hA2 hδ hFlux
    exact ⟨H1.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      H2.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      H3.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      H4.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      H5.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      H6.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      H7.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      H8.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      H9.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      H10.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      H11.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      H12.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      H13.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity))⟩
  · obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13⟩ := HN uIn u V δ₁ δ₂ hp hnd hu1 F eU eV hF heU heV hFa hA1 hA2 hδ hFlux
    exact ⟨H1.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      H2.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      H3.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      H4.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      H5.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      H6.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      H7.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      H8.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      H9.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      H10.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      H11.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      H12.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      H13.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity))⟩

end CriticalCollapse.RiiOwnerA
