module

public import CriticalCollapse.Proofs.Riia291.EnergyBulkTotal
public import CriticalCollapse.Proofs.Riia291.EnergyChoices

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory DoubleNull

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1547–1550): cancellation of the positive chart
weight in the source bulk integrals. -/
lemma weighted_error_abs {w : ℝ} (hw : 0 < w) (E Z : ℝ) :
    w * |E / w * Z| = |E * Z| := by
  simp only [abs_mul, abs_div, abs_of_pos hw]
  field_simp

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy
and #choice-delta1 (arXiv v1 L.1690–1713): the full factor-1/2 source energy
improvement on the chart carrier. The source difference equation is a named
input; every bulk estimate is proved above, and the landed Eii303 theorem is
used directly through choiceDelta1_on_energyII. The actual fields remain within-domain. -/
theorem improveA1DV_energy_on_chart {n : ℕ} (hn : 4 ≤ n) {c Λ K L : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K) (hL : 0 < L)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    (Cb : ℝ) (hCb : 0 ≤ Cb) :
    ∃ U > 0, ∀ uIn u V : ℝ,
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
        regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2)) ≤ (1 / 2) * |u| ^ (delta1 n) := by
  obtain ⟨CB, hCB, HB⟩ := improveA1DV_energy_total_chart_bulk hn hc hΛ hK hL hVC
  obtain ⟨UN, hUN, HN⟩ := choiceDelta1_on_energyII n hn Λ hΛ Cb CB hCb hCB
  refine ⟨min UN 1, lt_min hUN one_pos, ?_⟩
  intro uIn u V hp hnd hu F a b theta eta ψ D eU eV hψ hF ha hb htheta heta hdata hA1 hA2 hDifferenceEquationPsi hbV hbU
  have huN : |u| ≤ UN := hu.trans (min_le_left _ _)
  have hu1 : |u| ≤ 1 := hu.trans (min_le_right _ _)
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  have heU : ContinuousOn eU D := (contDiffOn_partialU (n := 1) hψ hgeom.1).continuousOn
  have heV : ContinuousOn eV D := (contDiffOn_partialV (n := 1) hψ hgeom.1).continuousOn
  have Hbulk := HB uIn u V (delta1 n) (delta2 n) hp hnd hu1 F a b theta eta eU eV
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
  apply HN c hc uIn (u, V) hp huN ψ Err hψ hEq hbV hbU
  exact hbulkEq.le.trans Hbulk

/-- Graph nodes P:main-proposition-region-ii#improve-A2-du-energy
and #choice-delta2 (arXiv v1 L.1715–1736): the full factor-1/2 source energy
improvement on the chart carrier. The source difference equation is a named
input; every bulk estimate is proved above, and the landed Eii303 theorem is
used directly through choiceDelta2_on_energyII. The actual fields remain within-domain. -/
theorem improveA2Du_energy_on_chart {n : ℕ} (hn : 4 ≤ n) {c Λ K L : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K) (hL : 0 < L)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    (Cb : ℝ) (hCb : 0 ≤ Cb) :
    ∃ U > 0, ∀ uIn u V : ℝ,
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
      (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, V) ^ 2) ≤ (1 / 2) * |u| ^ (delta2 n) := by
  obtain ⟨CB, hCB, HB⟩ := improveA2Du_energy_total_chart_bulk hn hc hΛ hK hL hVC
  obtain ⟨UN, hUN, HN⟩ := choiceDelta2_on_energyII n hn Λ hΛ Cb CB hCb hCB
  refine ⟨min UN 1, lt_min hUN one_pos, ?_⟩
  intro uIn u V hp hnd hu F a b theta eta ψ D eU eV hψ hF ha hb htheta heta hdata hA1 hA2 hFlux hDifferenceEquationPsi hbV hbU
  have huN : |u| ≤ UN := hu.trans (min_le_left _ _)
  have hu1 : |u| ≤ 1 := hu.trans (min_le_right _ _)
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
  apply HN c hc uIn (u, V) hp huN ψ Err hψ hEq hbV hbU
  convert hbulkEq.le.trans Hbulk using 1
  ring

end CriticalCollapse.Riia291
