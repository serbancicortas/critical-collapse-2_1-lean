module

public import CriticalCollapse.Proofs.Riia291.EnergyClosure

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riia291

/-- Graph node P:main-proposition-region-ii#improve-A2-du-energy
(arXiv v1 L.1716–1736): all six bulk powers exceed the first boundary exponent. -/
theorem a2_bulk_boundary_powers {n : ℕ} (hn : 4 ≤ n) {c x : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hx : 0 < x) (hx1 : x ≤ 1) :
    x ^ ((delta1 n + delta2 n + c ^ 2 + 1 - alphaC c) / 2) +
      x ^ (delta2 n / 2 + c ^ 2 + 2 - alphaC c) +
      x ^ ((delta1 n + delta2 n + 3 * c ^ 2 + 3 - alphaC c) / 2) +
      x ^ (delta2 n / 2 + 2 * c ^ 2 + 1) +
      x ^ (delta2 n + 3 - alphaC c + c ^ 2) +
      x ^ ((delta2 n + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2) ≤
        6 * x ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 7 / 8 ≤ c ^ 2 := by rw [hc, le_div_iff₀ (by positivity)]; linarith
  have hc1 : c ^ 2 < 1 := by rw [hc, div_lt_one (by positivity)]; linarith
  have hα : alphaC c < 2 := by
    dsimp [alphaC]
    nlinarith [mul_pos (show 0 < 1 - c ^ 2 by linarith) (show 0 < c ^ 2 + 2 by positivity)]
  have hd1 : 2 < delta1 n := by
    unfold delta1
    have H : 0 < (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) := div_pos (by linarith) (by positivity)
    linarith
  have hd2 : 0 < delta2 n := (choiceDelta_parameters hn hc).2.2.1
  let p : ℝ := (5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)
  have hp : p ≤ 5 / 8 := by
    dsimp [p]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 2)).2
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity) (show 0 ≤ (n : ℝ) - 4 by linarith)]
  have h1 := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show p ≤ (delta1 n + delta2 n + c ^ 2 + 1 - alphaC c) / 2 by linarith)
  have h2 := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show p ≤ delta2 n / 2 + c ^ 2 + 2 - alphaC c by linarith)
  have h3 := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show p ≤ (delta1 n + delta2 n + 3 * c ^ 2 + 3 - alphaC c) / 2 by linarith)
  have h4 := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show p ≤ delta2 n / 2 + 2 * c ^ 2 + 1 by linarith)
  have h5 := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show p ≤ delta2 n + 3 - alphaC c + c ^ 2 by linarith)
  have h6 := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show p ≤ (delta2 n + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2 by linarith)
  linarith only [h1, h2, h3, h4, h5, h6]

/-- Graph node P:main-proposition-region-ii#improve-A2-du-energy
(arXiv v1 L.1715–1736): the complete chart estimate at the first boundary power. -/
theorem sharpA2_energy_fixed_chart {n : ℕ} (hn : 4 ≤ n) {c Λ K L : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K) (hL : 0 < L)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    (Cb : ℝ) (hCb : 0 ≤ Cb) :
    ∃ U > 0, ∃ C > 0, ∀ uIn u V : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V → |u| ≤ U →
      ∀ F a b theta eta ψ : ℝ × ℝ → ℝ,
      let D := regionIIRect n c Λ uIn u V
      let eU := partialU D ψ
      let eV := partialV D ψ
      ContDiffOn ℝ 2 ψ D →
      ContinuousOn F D → ContinuousOn a D → ContinuousOn b D →
      ContinuousOn theta D → ContinuousOn eta D →
      (∀ q ∈ D,
        |F q| ≤ L * (|q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (c ^ 2)) ∧
        |a q| ≤ L * |q.1| ^ (c ^ 2) ∧
        |b q| ≤ L * |q.1| ^ (1 - alphaC c) * (|q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (c ^ 2 + 2)) ∧
        |theta q| ≤ L * |q.1| ^ (-(1 / 2) : ℝ) * |q.2| ^ ((n : ℝ) - 1) ∧
        |eta q| ≤ L * |q.1| ^ (-1 : ℝ)) →
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ (delta1 n) →
      (∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
        (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ (delta2 n)) →
      (∀ t ∈ Icc u (uCurve c Λ (-|V| ^ (2 * n))),
        (∫ W in coordV n (vCurve c Λ t)..V, eV (t, W) ^ 2) ≤ |t| ^ (delta1 n)) →
      (∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * eV q +
        (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) +
          kappaLN n c Λ * |q.1| ^ (c ^ 2 + 1)) * eU q =
        2 * (n : ℝ) * chartError n F a b theta eta eU eV q) →
      (∫ W in coordV n (vCurve c Λ u)..V,
        eV (uCurve c Λ (-|W| ^ (2 * n)), W) ^ 2) ≤
        Cb * |u| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) →
      (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
        |t| ^ (c ^ 2) * eU (t, coordV n (vCurve c Λ t)) ^ 2) ≤
        Cb * |u| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) →
      (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, V) ^ 2) ≤ C * |u| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) := by
  obtain ⟨CB, hCB, HB⟩ := improveA2Du_energy_total_chart_bulk hn hc hΛ hK hL hVC
  let CE := max Cb (2 * (n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hCE : 0 < CE := (by linarith : (0 : ℝ) < 2 * n).trans_le (le_max_right _ _)
  let C := CE * (1 + 6 * CB)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨1, one_pos, C, hC, ?_⟩
  intro uIn u V hp hnd hu1 F a b theta eta ψ D eU eV hψ hF ha hb htheta heta hdata hA1 hA2 hFlux hDifferenceEquationPsi hbV hbU
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  have heU : ContinuousOn eU D := (contDiffOn_partialU (n := 1) hψ hgeom.1).continuousOn
  have heV : ContinuousOn eV D := (contDiffOn_partialV (n := 1) hψ hgeom.1).continuousOn
  have Hbulk := HB uIn u V (delta1 n) (delta2 n) hp hnd hu1 F a b theta eta eU eV
    hF ha hb htheta heta heU heV hdata hA1 hA2 (choiceDelta_parameters hn hc).2.1 hFlux
  let Err : ℝ × ℝ → ℝ := fun q =>
    chartError n F a b theta eta eU eV q / |q.2| ^ (2 * (n : ℝ) - 1)
  have hwpos (q : ℝ × ℝ) (hq : q ∈ D) : 0 < |q.2| ^ (2 * (n : ℝ) - 1) :=
    Real.rpow_pos_of_pos (abs_pos.mpr
      (((SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1).2.2.2).ne) _
  have hEq : ∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * eV q +
      (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) +
        kappaLN n c Λ * |q.1| ^ (c ^ 2 + 1)) * eU q =
      2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q := by
    intro q hq
    rw [hDifferenceEquationPsi q hq]
    dsimp [Err]
    field_simp [(hwpos q hq).ne']
  have hbulkEq : regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q| +
        |q.1| ^ (c ^ 2) * |q.2| ^ (2 * (n : ℝ) - 1) * |Err q * eU q|) =
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q| +
        |q.1| ^ (c ^ 2) * |chartError n F a b theta eta eU eV q * eU q|) := by
    apply regionIntegral_congr_on hn hc hΛ hp hnd
    intro q hq
    have hcancel := weighted_error_abs (hwpos q hq)
      (chartError n F a b theta eta eU eV q) (eU q)
    change |q.2| ^ (2 * (n : ℝ) - 1) * |Err q * eU q| = _ at hcancel
    calc
      _ = |q.1| ^ (c ^ 2 - 1) * |eU q * eV q| +
          |q.1| ^ (c ^ 2) * (|q.2| ^ (2 * (n : ℝ) - 1) * |Err q * eU q|) := by ring
      _ = _ := by rw [hcancel]
  have hx : 0 < |u| := abs_pos.mpr (((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn (u, V)).1 hp).2.1).ne
  have hsum := a2_bulk_boundary_powers hn hc hx hu1
  have hbulkSharp := Hbulk.trans (mul_le_mul_of_nonneg_left hsum hCB.le)
  have hEii := (Eii303.energyEstimatesII_of_boundaryBounds n hn hc hΛ hp ψ Err
    hψ hEq hCb hbV hbU).2
  change (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, V) ^ 2) ≤
    CE * (|u| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) +
      regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q| +
        |q.1| ^ (c ^ 2) * |q.2| ^ (2 * (n : ℝ) - 1) * |Err q * eU q|)) at hEii
  rw [hbulkEq] at hEii
  have H := hEii.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hbulkSharp) hCE.le)
  convert H using 1
  dsimp [C]; ring

/-- Graph node P:main-proposition-region-ii#improve-A2-du-energy
(arXiv v1 L.1715–1736): uniform sharp boundary-power control before both signs. -/
theorem sharpA2_energy_universal_chart (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (L : ℝ) (hL : 0 < L) (Cb : ℝ) (hCb : 0 ≤ Cb) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn u V : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → coordV n (vCurve c Λ u) < V → |u| ≤ U →
      ∀ F a b theta eta ψ : ℝ × ℝ → ℝ,
      let D := regionIIRect n c Λ uIn u V
      let eU := partialU D ψ
      let eV := partialV D ψ
      ContDiffOn ℝ 2 ψ D →
      ContinuousOn F D → ContinuousOn a D → ContinuousOn b D →
      ContinuousOn theta D → ContinuousOn eta D →
      (∀ q ∈ D,
        |F q| ≤ L * (|q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ ((n : ℝ) - 1) + |q.1| ^ (c ^ 2)) ∧
        |a q| ≤ L * |q.1| ^ (c ^ 2) ∧
        |b q| ≤ L * |q.1| ^ (1 - alphaC c) * (|q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (c ^ 2 + 2)) ∧
        |theta q| ≤ L * |q.1| ^ (-(1 / 2) : ℝ) * |q.2| ^ ((n : ℝ) - 1) ∧
        |eta q| ≤ L * |q.1| ^ (-1 : ℝ)) →
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ (delta1 n) →
      (∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
        (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ (delta2 n)) →
      (∀ t ∈ Icc u (uCurve c Λ (-|V| ^ (2 * n))),
        (∫ W in coordV n (vCurve c Λ t)..V, eV (t, W) ^ 2) ≤ |t| ^ (delta1 n)) →
      (∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * eV q +
        (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) +
          kappaLN n c Λ * |q.1| ^ (c ^ 2 + 1)) * eU q =
        2 * (n : ℝ) * chartError n F a b theta eta eU eV q) →
      (∫ W in coordV n (vCurve c Λ u)..V,
        eV (uCurve c Λ (-|W| ^ (2 * n)), W) ^ 2) ≤
        Cb * |u| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) →
      (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
        |t| ^ (c ^ 2) * eU (t, coordV n (vCurve c Λ t)) ^ 2) ≤
        Cb * |u| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) →
      (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, V) ^ 2) ≤ C * |u| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := div_nonneg (by linarith) (by positivity)
  let cP := Real.sqrt q
  have hcP : cP ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq
  have hcN : (-cP) ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := by simpa only [neg_sq] using hcP
  obtain ⟨KP, hKP, hVCP⟩ := SmallB151.VC_eq_neg n (by omega : 1 ≤ n) cP hcP Λ hΛ
  obtain ⟨KN, hKN, hVCN⟩ := SmallB151.VC_eq_neg n (by omega : 1 ≤ n) (-cP) hcN Λ hΛ
  obtain ⟨UP, hUP, CP, hCP, HP⟩ := sharpA2_energy_fixed_chart hn hcP hΛ hKP hL hVCP Cb hCb
  obtain ⟨UN, hUN, CN, hCN, HN⟩ := sharpA2_energy_fixed_chart hn hcN hΛ hKN hL hVCN Cb hCb
  refine ⟨min UP UN, lt_min hUP hUN, max CP CN, hCP.trans_le (le_max_left _ _), ?_⟩
  intro c hc uIn u V hp hnd hu F a b theta eta ψ D eU eV hψ hF ha hb htheta heta hdata hA1 hA2 hFlux hEq hbV hbU
  have hsign : c = cP ∨ c = -cP := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hcP.symm)
  rcases hsign with rfl | rfl
  · exact (HP uIn u V hp hnd (hu.trans (min_le_left _ _)) F a b theta eta ψ hψ hF ha hb htheta heta hdata hA1 hA2 hFlux hEq hbV hbU).trans
      (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity))
  · exact (HN uIn u V hp hnd (hu.trans (min_le_right _ _)) F a b theta eta ψ hψ hF ha hb htheta heta hdata hA1 hA2 hFlux hEq hbV hbU).trans
      (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity))

end CriticalCollapse.RiiOwnerA
