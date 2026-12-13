module

public import CriticalCollapse.Proofs.Riia291.ChoiceNumeric
public import CriticalCollapse.Proofs.Riia291.EnergyCalculus

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory DoubleNull

/-- Graph node P:main-proposition-region-ii#choice-delta1 (arXiv v1 L.1713):
the actual source energy improves by a factor 1/2 after the displayed bulk bounds
are inserted. The landed Eii303 energy theorem is applied directly. The named
hImproveA1 premise is the sum of the source bulk bounds with their seven/six
powers, with their parameter-only coefficients absorbed in CB. All derivatives
and regularity are within the exact source integration domain. -/
theorem choiceDelta1_on_energyII (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (Cb CB : ℝ) (hCb : 0 ≤ Cb) (hCB : 0 < CB) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn : ℝ, ∀ p ∈ regionIIV n c Λ uIn, |p.1| ≤ U →
      ∀ ψ Err : ℝ × ℝ → ℝ,
      let D := regionIIRect n c Λ uIn p.1 p.2
      let VC : ℝ → ℝ := fun t => coordV n (vCurve c Λ t)
      let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
      let eU := partialU D ψ
      let eV := partialV D ψ
      ContDiffOn ℝ 2 ψ D →
      (∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * eV q +
        (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) +
          kappaLN n c Λ * |q.1| ^ (c ^ 2 + 1)) * eU q =
        2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q) →
      (∫ W in VC p.1..p.2, eV (uC W, W) ^ 2) ≤
        Cb * |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) →
      (∫ t in p.1..uC p.2, |t| ^ (c ^ 2) * eU (t, VC t) ^ 2) ≤
        Cb * |p.1| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) →
      (regionIntegral n c Λ p.1 p.2 (fun q => (kappaLN n c Λ * |q.1| ^ (c ^ 2 + 1) * |eU q * eV q| +
          (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * |eU q * eV q| +
          (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * |Err q * eV q|)) ≤
        CB * (|p.1| ^ ((delta1 n + delta2 n + c ^ 2 + 5 - alphaC c) / 2) +
          |p.1| ^ ((delta1 n + delta2 n + c ^ 2 + 1 + alphaC c) / 2) +
          |p.1| ^ (delta1 n / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) +
          |p.1| ^ (delta1 n + c ^ 2 + 1) +
          |p.1| ^ ((delta1 n + 3 * c ^ 2 + alphaC c + 1) / 2) +
          |p.1| ^ ((delta1 n + delta2 n + c ^ 2 + 5 - alphaC c) / 2) +
          |p.1| ^ ((delta1 n + 4 + 2 * c ^ 2 - alphaC c) / 2))) →
      ((∫ W in VC p.1..p.2, eV (p.1, W) ^ 2) +
        regionIntegral n c Λ p.1 p.2 (fun q => |q.1|⁻¹ * eV q ^ 2)) ≤ (1 / 2) * |p.1| ^ (delta1 n) := by
  let CE : ℝ := max Cb (2 * (n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hCE : 0 < CE := lt_max_of_lt_right (by linarith)
  obtain ⟨U, hU, H⟩ := choiceDelta1_absorb n hn (CE * (1 + CB)) (by positivity)
  refine ⟨U, hU, ?_⟩
  intro c hc uIn p hp hpU ψ Err D VC uC eU eV hψ hDifferenceEquationPsi hbV hbU hImproveA1
  have hx : 0 < |p.1| := abs_pos.mpr
    (((SmallB151.regionIIV_iff (by omega) c Λ uIn p).1 hp).2.1).ne
  have hE := (Eii303.energyEstimatesII_of_boundaryBounds n hn hc hΛ hp ψ Err
    hψ hDifferenceEquationPsi hCb hbV hbU).1
  let S : ℝ := |p.1| ^ ((delta1 n + delta2 n + c ^ 2 + 5 - alphaC c) / 2) +
          |p.1| ^ ((delta1 n + delta2 n + c ^ 2 + 1 + alphaC c) / 2) +
          |p.1| ^ (delta1 n / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) +
          |p.1| ^ (delta1 n + c ^ 2 + 1) +
          |p.1| ^ ((delta1 n + 3 * c ^ 2 + alphaC c + 1) / 2) +
          |p.1| ^ ((delta1 n + delta2 n + c ^ 2 + 5 - alphaC c) / 2) +
          |p.1| ^ ((delta1 n + 4 + 2 * c ^ 2 - alphaC c) / 2)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hb0 : 0 ≤ |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) := Real.rpow_nonneg (abs_nonneg p.1) _
  have hE' : ((∫ W in VC p.1..p.2, eV (p.1, W) ^ 2) +
        regionIntegral n c Λ p.1 p.2 (fun q => |q.1|⁻¹ * eV q ^ 2)) ≤
      CE * (|p.1| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) + CB * S) :=
    hE.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hImproveA1) hCE.le)
  have hm : |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) + CB * S ≤
      (1 + CB) * (|p.1| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) + S) := by
    nlinarith only [mul_nonneg hCB.le hb0, hS]
  have hE'' := hE'.trans (mul_le_mul_of_nonneg_left hm hCE.le)
  apply H c hc |p.1| _ hx hpU
  convert hE'' using 1
  dsimp [S]
  ring

/-- Graph node P:main-proposition-region-ii#choice-delta2 (arXiv v1 L.1736):
the actual source energy improves by a factor 1/2 after the displayed bulk bounds
are inserted. The landed Eii303 energy theorem is applied directly. The named
hImproveA2 premise is the sum of the source bulk bounds with their seven/six
powers, with their parameter-only coefficients absorbed in CB. All derivatives
and regularity are within the exact source integration domain. -/
theorem choiceDelta2_on_energyII (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (Cb CB : ℝ) (hCb : 0 ≤ Cb) (hCB : 0 < CB) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn : ℝ, ∀ p ∈ regionIIV n c Λ uIn, |p.1| ≤ U →
      ∀ ψ Err : ℝ × ℝ → ℝ,
      let D := regionIIRect n c Λ uIn p.1 p.2
      let VC : ℝ → ℝ := fun t => coordV n (vCurve c Λ t)
      let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
      let eU := partialU D ψ
      let eV := partialV D ψ
      ContDiffOn ℝ 2 ψ D →
      (∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * eV q +
        (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) +
          kappaLN n c Λ * |q.1| ^ (c ^ 2 + 1)) * eU q =
        2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q) →
      (∫ W in VC p.1..p.2, eV (uC W, W) ^ 2) ≤
        Cb * |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) →
      (∫ t in p.1..uC p.2, |t| ^ (c ^ 2) * eU (t, VC t) ^ 2) ≤
        Cb * |p.1| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) →
      (regionIntegral n c Λ p.1 p.2 (fun q => (|q.1| ^ (c ^ 2 - 1) * |eU q * eV q| +
          |q.1| ^ (c ^ 2) * |q.2| ^ (2 * (n : ℝ) - 1) * |Err q * eU q|)) ≤
        CB * (|p.1| ^ ((delta1 n + delta2 n + c ^ 2 + 1 - alphaC c) / 2) +
          |p.1| ^ (delta2 n / 2 + c ^ 2 + 2 - alphaC c) +
          |p.1| ^ (delta2 n / 2 + 2 * c ^ 2 + 1) +
          |p.1| ^ ((delta1 n + delta2 n + 3 * c ^ 2 + 3 - alphaC c) / 2) +
          |p.1| ^ (delta2 n + 3 - alphaC c + c ^ 2) +
          |p.1| ^ ((delta2 n + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2))) →
      (∫ t in p.1..uC p.2, |t| ^ (c ^ 2) * eU (t, p.2) ^ 2) ≤ (1 / 2) * |p.1| ^ (delta2 n) := by
  let CE : ℝ := max Cb (2 * (n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hCE : 0 < CE := lt_max_of_lt_right (by linarith)
  obtain ⟨U, hU, H⟩ := choiceDelta2_absorb n hn (CE * (1 + CB)) (by positivity)
  refine ⟨U, hU, ?_⟩
  intro c hc uIn p hp hpU ψ Err D VC uC eU eV hψ hDifferenceEquationPsi hbV hbU hImproveA2
  have hx : 0 < |p.1| := abs_pos.mpr
    (((SmallB151.regionIIV_iff (by omega) c Λ uIn p).1 hp).2.1).ne
  have hE := (Eii303.energyEstimatesII_of_boundaryBounds n hn hc hΛ hp ψ Err
    hψ hDifferenceEquationPsi hCb hbV hbU).2
  let S : ℝ := |p.1| ^ ((delta1 n + delta2 n + c ^ 2 + 1 - alphaC c) / 2) +
          |p.1| ^ (delta2 n / 2 + c ^ 2 + 2 - alphaC c) +
          |p.1| ^ (delta2 n / 2 + 2 * c ^ 2 + 1) +
          |p.1| ^ ((delta1 n + delta2 n + 3 * c ^ 2 + 3 - alphaC c) / 2) +
          |p.1| ^ (delta2 n + 3 - alphaC c + c ^ 2) +
          |p.1| ^ ((delta2 n + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hb0 : 0 ≤ |p.1| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) := Real.rpow_nonneg (abs_nonneg p.1) _
  have hE' : (∫ t in p.1..uC p.2, |t| ^ (c ^ 2) * eU (t, p.2) ^ 2) ≤
      CE * (|p.1| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) + CB * S) :=
    hE.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hImproveA2) hCE.le)
  have hm : |p.1| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) + CB * S ≤
      (1 + CB) * (|p.1| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) + S) := by
    nlinarith only [mul_nonneg hCB.le hb0, hS]
  have hE'' := hE'.trans (mul_le_mul_of_nonneg_left hm hCE.le)
  apply H c hc |p.1| _ hx hpU
  convert hE'' using 1
  dsimp [S]
  ring

end CriticalCollapse.Riia291
