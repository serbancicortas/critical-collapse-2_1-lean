module

public import CriticalCollapse.Proofs.Riia291.EnergyClosure

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory DoubleNull

/-- Graph nodes P:main-proposition-region-ii#choice-delta1 and #choice-delta2
(arXiv v1 L.1600–1601, L.1654, L.1677): both literal source energies vanish
on the matching curve, including the curvilinear bulk integral. -/
theorem regionII_energy_on_curve {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn) (hdeg : coordV n (vCurve c Λ u) = V)
    (ψ : ℝ × ℝ → ℝ) :
    let D := regionIIRect n c Λ uIn u V
    let eU := partialU D ψ
    let eV := partialV D ψ
    ((∫ W in coordV n (vCurve c Λ u)..V, eV (u, W) ^ 2) +
      regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2)) = 0 ∧
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, V) ^ 2) = 0 := by
  intro D eU eV
  have hgeom := SmallB151.regionIIRect_degenerate hn hc hΛ hp hdeg
  simp [regionIntegral, hgeom.2, hdeg]

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy
and #choice-delta1 (arXiv v1 L.1690–1713): complete chart improvement,
including the collapsed integration region on the matching curve. -/
theorem improveA1DV_energy_on_closed_chart {n : ℕ} (hn : 4 ≤ n) {c Λ K L : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K) (hL : 0 < L)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    (Cb : ℝ) (hCb : 0 ≤ Cb) :
    ∃ U > 0, ∀ uIn u V : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → |u| ≤ U →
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
  obtain ⟨U, hU, H⟩ := improveA1DV_energy_on_chart hn hc hΛ hK hL hVC Cb hCb
  refine ⟨U, hU, ?_⟩
  intro uIn u V hp hu F a b theta eta ψ D eU eV hψ hF ha hb htheta heta hdata hA1 hA2 hDifferenceEquationPsi hbV hbU
  have hle := ((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.2.1
  rcases lt_or_eq_of_le hle with hnd | hdeg
  · exact H uIn u V hp hnd hu F a b theta eta ψ hψ hF ha hb htheta heta hdata hA1 hA2 hDifferenceEquationPsi hbV hbU
  · have hzero := regionII_energy_on_curve hn hc hΛ hp hdeg ψ
    rw [hzero.1]
    positivity

/-- Graph nodes P:main-proposition-region-ii#improve-A2-du-energy
and #choice-delta2 (arXiv v1 L.1715–1736): complete chart improvement,
including the collapsed integration region on the matching curve. -/
theorem improveA2Du_energy_on_closed_chart {n : ℕ} (hn : 4 ≤ n) {c Λ K L : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K) (hL : 0 < L)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    (Cb : ℝ) (hCb : 0 ≤ Cb) :
    ∃ U > 0, ∀ uIn u V : ℝ,
      (u, V) ∈ regionIIV n c Λ uIn → |u| ≤ U →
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
  obtain ⟨U, hU, H⟩ := improveA2Du_energy_on_chart hn hc hΛ hK hL hVC Cb hCb
  refine ⟨U, hU, ?_⟩
  intro uIn u V hp hu F a b theta eta ψ D eU eV hψ hF ha hb htheta heta hdata hA1 hA2 hFlux hDifferenceEquationPsi hbV hbU
  have hle := ((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.2.1
  rcases lt_or_eq_of_le hle with hnd | hdeg
  · exact H uIn u V hp hnd hu F a b theta eta ψ hψ hF ha hb htheta heta hdata hA1 hA2 hFlux hDifferenceEquationPsi hbV hbU
  · have hzero := regionII_energy_on_curve hn hc hΛ hp hdeg ψ
    rw [hzero.2]
    positivity

end CriticalCollapse.Riia291
