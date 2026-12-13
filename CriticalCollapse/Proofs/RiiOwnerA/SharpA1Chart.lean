module

public import CriticalCollapse.Proofs.RiiOwnerA.SharpA1Numeric
public import CriticalCollapse.Proofs.Riia291.EnergyClosure

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riia291

/-- Graph node P:main-proposition-region-ii#improve-A1-dV-energy
(RII-MAIN-GAPS §6.3 absorption refinement): the a priori energy estimate
and the actual-energy Fa term yield the sharp boundary power on the chart. -/
theorem sharpA1_energy_fixed_chart {n : ℕ} (hn : 4 ≤ n) {c Λ K L : ℝ}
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
      (∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
        (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ (delta2 n)) →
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
      ((∫ W in coordV n (vCurve c Λ u)..V, eV (u, W) ^ 2) +
        regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2)) ≤ C * |u| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) := by
  obtain ⟨CB, hCB, HB⟩ := improveA1DV_energy_total_chart_bulk hn hc hΛ hK hL hVC
  let CE := max Cb (2 * (n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hCE : 0 < CE := (by linarith : (0 : ℝ) < 2 * n).trans_le (le_max_right _ _)
  obtain ⟨UN, hUN, C, hC, HN⟩ := sharpA1_absorption n hn CE (CE * CB) hCE.le (mul_pos hCE hCB)
  refine ⟨min UN (1 / 2), lt_min hUN (by norm_num), C, hC, ?_⟩
  intro uIn u V hp hnd hu F a b theta eta ψ D eU eV hψ hF ha hb htheta heta hdata hA2 hDifferenceEquationPsi hbV hbU
  have huN : |u| ≤ UN := hu.trans (min_le_left _ _)
  have huHalf : |u| ≤ 1 / 2 := hu.trans (min_le_right _ _)
  have hu1 : |u| ≤ 1 := by linarith
  have hx : 0 < |u| := abs_pos.mpr (((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn (u, V)).1 hp).2.1).ne
  let E := (∫ W in coordV n (vCurve c Λ u)..V, eV (u, W) ^ 2) +
    regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2)
  change E ≤ _
  by_cases hEpos : 0 < E
  · let d := Real.log E / Real.log |u|
    have hl : Real.log |u| ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx (by linarith)
    have heq : E = |u| ^ d := by
      rw [Real.rpow_def_of_pos hx]
      have hh : Real.log |u| * d = Real.log E := by dsimp [d]; field_simp
      rw [hh, Real.exp_log hEpos]
    have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
    have heU : ContinuousOn eU D := (contDiffOn_partialU (n := 1) hψ hgeom.1).continuousOn
    have heV : ContinuousOn eV D := (contDiffOn_partialV (n := 1) hψ hgeom.1).continuousOn
    have hflux0 : 0 ≤ ∫ W in coordV n (vCurve c Λ u)..V, eV (u, W) ^ 2 := by
      apply intervalIntegral.integral_nonneg hnd.le
      intro W hW; positivity
    have hA1 : regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ d := by
      rw [← heq]; dsimp [E]; linarith
    have Hbulk := HB uIn u V d (delta2 n) hp hnd hu1 F a b theta eta eU eV
      hF ha hb htheta heta heU heV hdata hA1 hA2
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
    have hbulkEq : regionIntegral n c Λ u V (fun q => kappaLN n c Λ * |q.1| ^ (c ^ 2 + 1) * |eU q * eV q| +
          (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * |eU q * eV q| +
          (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * |Err q * eV q|) =
        regionIntegral n c Λ u V (fun q => kappaLN n c Λ * (|q.1| ^ (c ^ 2 + 1) * |eU q * eV q|) +
          (n : ℝ) * (|q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * |eU q * eV q|) +
          (n : ℝ) * |chartError n F a b theta eta eU eV q * eV q|) := by
      apply regionIntegral_congr_on hn hc hΛ hp hnd
      intro q hq
      have hcancel := weighted_error_abs (hwpos q hq)
        (chartError n F a b theta eta eU eV q) (eV q)
      change |q.2| ^ (2 * (n : ℝ) - 1) * |Err q * eV q| = _ at hcancel
      calc
        _ = kappaLN n c Λ * (|q.1| ^ (c ^ 2 + 1) * |eU q * eV q|) +
            (n : ℝ) * (|q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * |eU q * eV q|) +
            (n : ℝ) * (|q.2| ^ (2 * (n : ℝ) - 1) * |Err q * eV q|) := by ring
        _ = _ := by rw [hcancel]
    have hEii := (Eii303.energyEstimatesII_of_boundaryBounds n hn hc hΛ hp ψ Err
      hψ hEq hCb hbV hbU).1
    change E ≤ CE * (|u| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) +
      regionIntegral n c Λ u V (fun q => kappaLN n c Λ * |q.1| ^ (c ^ 2 + 1) * |eU q * eV q| +
        (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * |eU q * eV q| +
        (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * |Err q * eV q|)) at hEii
    rw [hbulkEq] at hEii
    have hEb := hEii.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl Hbulk) hCE.le)
    apply HN c hc |u| d E hx huN heq
    convert hEb using 1 <;> ring
  · exact (le_of_not_gt hEpos).trans (by positivity)


/-- Graph node P:main-proposition-region-ii#improve-A1-dV-energy
(RII-MAIN-GAPS §6.3 absorption refinement): one cutoff and sharp-energy
constant work for both canonical signs and every source chart and field. -/
theorem sharpA1_energy_universal_chart (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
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
      (∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
        (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ (delta2 n)) →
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
      ((∫ W in coordV n (vCurve c Λ u)..V, eV (u, W) ^ 2) +
        regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2)) ≤ C * |u| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := div_nonneg (by linarith) (by positivity)
  let cP := Real.sqrt q
  have hcP : cP ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq
  have hcN : (-cP) ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := by simpa only [neg_sq] using hcP
  obtain ⟨KP, hKP, hVCP⟩ := SmallB151.VC_eq_neg n (by omega : 1 ≤ n) cP hcP Λ hΛ
  obtain ⟨KN, hKN, hVCN⟩ := SmallB151.VC_eq_neg n (by omega : 1 ≤ n) (-cP) hcN Λ hΛ
  obtain ⟨UP, hUP, CP, hCP, HP⟩ := sharpA1_energy_fixed_chart hn hcP hΛ hKP hL hVCP Cb hCb
  obtain ⟨UN, hUN, CN, hCN, HN⟩ := sharpA1_energy_fixed_chart hn hcN hΛ hKN hL hVCN Cb hCb
  refine ⟨min UP UN, lt_min hUP hUN, max CP CN, hCP.trans_le (le_max_left _ _), ?_⟩
  intro c hc uIn u V hp hnd hu F a b theta eta ψ D eU eV hψ hF ha hb htheta heta hdata hA2 hEq hbV hbU
  have hsign : c = cP ∨ c = -cP := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hcP.symm)
  rcases hsign with rfl | rfl
  · exact (HP uIn u V hp hnd (hu.trans (min_le_left _ _)) F a b theta eta ψ hψ hF ha hb htheta heta hdata hA2 hEq hbV hbU).trans
      (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity))
  · exact (HN uIn u V hp hnd (hu.trans (min_le_right _ _)) F a b theta eta ψ hψ hF ha hb htheta heta hdata hA2 hEq hbV hbU).trans
      (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity))

end CriticalCollapse.RiiOwnerA
