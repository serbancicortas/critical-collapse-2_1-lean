module

public import CriticalCollapse.Proofs.Riia291.ClosedChart

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory DoubleNull

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy
and #choice-delta1 (arXiv v1 L.1690–1713, CONSTANT_SCOPE):
one positive cutoff is chosen before both signs of c and every source field,
point, and initial time. L and Cb are the parameter-only pointwise and boundary
constants. The source energies use the frozen within-domain derivatives. -/
theorem improveA1DV_energy_universal_chart (n : ℕ) (hn : 4 ≤ n)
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
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  let c₀ := Real.sqrt q
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by positivity)
  have hc₀ : c₀ ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq
  obtain ⟨K, hK, hVC⟩ := SmallB151.VC_eq_neg n (by omega) c₀ hc₀ Λ hΛ
  obtain ⟨U, hU, H⟩ := improveA1DV_energy_on_closed_chart hn hc₀ hΛ hK hL hVC Cb hCb
  refine ⟨U, hU, ?_⟩
  intro c hc
  have hsq : c ^ 2 = c₀ ^ 2 := hc.trans hc₀.symm
  simpa only [regionIntegral, regionIIRect, regionIIV, regionII, vCurve, uCurve, alphaC, zC, kappaLN, hsq] using H

/-- Graph nodes P:main-proposition-region-ii#improve-A2-du-energy
and #choice-delta2 (arXiv v1 L.1715–1736, CONSTANT_SCOPE):
one positive cutoff is chosen before both signs of c and every source field,
point, and initial time. L and Cb are the parameter-only pointwise and boundary
constants. The source energies use the frozen within-domain derivatives. -/
theorem improveA2Du_energy_universal_chart (n : ℕ) (hn : 4 ≤ n)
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
      (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, V) ^ 2) ≤ (1 / 2) * |u| ^ (delta2 n) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  let c₀ := Real.sqrt q
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by positivity)
  have hc₀ : c₀ ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq
  obtain ⟨K, hK, hVC⟩ := SmallB151.VC_eq_neg n (by omega) c₀ hc₀ Λ hΛ
  obtain ⟨U, hU, H⟩ := improveA2Du_energy_on_closed_chart hn hc₀ hΛ hK hL hVC Cb hCb
  refine ⟨U, hU, ?_⟩
  intro c hc
  have hsq : c ^ 2 = c₀ ^ 2 := hc.trans hc₀.symm
  simpa only [regionIntegral, regionIIRect, regionIIV, regionII, vCurve, uCurve, alphaC, zC, kappaLN, hsq] using H

end CriticalCollapse.Riia291
