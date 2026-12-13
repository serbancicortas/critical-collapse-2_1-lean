module

public import CriticalCollapse.Proofs.Riia291.UniversalChart

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riia291

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy,
#improve-A2-du-energy and #choice-delta1/2 (arXiv v1 L.1690–1736):
a single cutoff supplies both factor-1/2 energy improvements on the source
chart, including collapsed domains. This intermediate reuses all thirteen
proved bulk powers; the actual source-field/domain adapter remains open. -/
theorem improveA1A2_energy_common_chart (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (L : ℝ) (hL : 0 < L) (Cb : ℝ) (hCb : 0 ≤ Cb) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
 ∀ uIn u V : ℝ,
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
      (((∫ W in coordV n (vCurve c Λ u)..V, eV (u, W) ^ 2) +
        regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2)) ≤ (1 / 2) * |u| ^ (delta1 n)) ∧
      (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, V) ^ 2) ≤ (1 / 2) * |u| ^ (delta2 n) := by
  obtain ⟨U₁, hU₁, H₁⟩ := Riia291.improveA1DV_energy_universal_chart n hn Λ hΛ L hL Cb hCb
  obtain ⟨U₂, hU₂, H₂⟩ := Riia291.improveA2Du_energy_universal_chart n hn Λ hΛ L hL Cb hCb
  refine ⟨min U₁ U₂, lt_min hU₁ hU₂, ?_⟩
  intro c hc uIn u V hp hu F a b theta eta ψ D eU eV hψ hF ha hb htheta heta hbounds hA1 hA2 hFlux hEq hbV hbU
  exact ⟨H₁ c hc uIn u V hp (hu.trans (min_le_left _ _)) F a b theta eta ψ
      hψ hF ha hb htheta heta hbounds hA1 hA2 hEq hbV hbU,
    H₂ c hc uIn u V hp (hu.trans (min_le_right _ _)) F a b theta eta ψ
      hψ hF ha hb htheta heta hbounds hA1 hA2 hFlux hEq hbV hbU⟩

end CriticalCollapse.RiiOwnerA
