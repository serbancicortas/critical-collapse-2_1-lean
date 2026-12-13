module

public import CriticalCollapse.Proofs.Rii283.BulkLeading

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1508–1509, L.1640–1675): uniform source scalar
leading bounds, with one cutoff and constant for both canonical signs and all
caller fields at the standing curve-data parameter A. -/
theorem scalar_leading_bounds (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      IsDoubleNullSolution 2 Λ RI Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      ∀ p ∈ R,
        |partialU R φa p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
        |2 * (n : ℝ) * |coordV n p.2| ^ (2 * (n : ℝ) - 1) * partialV R φa p| ≤
          C * (|p.1| ^ (-(1 / 2 : ℝ)) * |coordV n p.2| ^ ((n : ℝ) - 1)) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := div_nonneg (by linarith) (by positivity)
  let cP := Real.sqrt q
  have hcP : cP ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq
  have hcN : (-cP) ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := by simpa only [neg_sq] using hcP
  obtain ⟨UP, hUP, CP, hCP, HP⟩ := Rii283.Bulk.scalar_leading_bounds_fixedC n hn cP Λ hcP hΛ A hA
  obtain ⟨UN, hUN, CN, hCN, HN⟩ := Rii283.Bulk.scalar_leading_bounds_fixedC n hn (-cP) Λ hcN hΛ A hA
  refine ⟨min UP UN, lt_min hUP hUN, max CP CN, hCP.trans_le (le_max_left _ _), ?_⟩
  intro c hc uIn huIn Ω2 r φ RI R θC φC φa hRI hData p hp
  have hsign : c = cP ∨ c = -cP := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hcP.symm)
  rcases hsign with rfl | rfl
  · obtain ⟨hU, hV⟩ := HP uIn ⟨by linarith [huIn.1, min_le_left UP UN], huIn.2⟩ Ω2 r φ hRI hData p hp
    exact ⟨hU.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)),
      hV.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity))⟩
  · obtain ⟨hU, hV⟩ := HN uIn ⟨by linarith [huIn.1, min_le_right UP UN], huIn.2⟩ Ω2 r φ hRI hData p hp
    exact ⟨hU.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)),
      hV.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity))⟩

end CriticalCollapse.RiiOwnerA
