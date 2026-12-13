module

public import CriticalCollapse.Proofs.GarfEight.Eight

@[expose] public section

namespace CriticalCollapse.Loc4Uc185

open Set GarfExact GarfEight

/-- The parameter rectangle `K_n` from RR-63A-CLOSE §4.1, with its source bounds
`3/4 ≤ c'^2 ≤ 1 - 1/(2n)` and `-4 ≤ z' ≤ -2` recorded explicitly. The z-coordinate
parametrizes the family of Region-I domains and does not enter the closed Garfinkle formulas. -/
def rr63aParameterSet (n : ℕ) : Set (ℝ × ℝ) :=
  {q | (3 : ℝ) / 4 ≤ q.1 ^ 2 ∧ q.1 ^ 2 ≤ 1 - 1 / (2 * (n : ℝ)) ∧
    -4 ≤ q.2 ∧ q.2 ≤ -2}

/-- Graph node RR-63A-GB (RR-63A-CLOSE §5, L143-L185): on the source parameter
rectangle `K_n`, the eight normalized scalar and lapse derivatives have the common
bound `max(|c'|,c'^2)`, the u-derivative of the logarithmic lapse has bound
`c'^2 |u|⁻¹`, the lapse is at most `X^{c'^2}`, and the gamma ratio lies in
`[2·4^{-2c'^2},2]`. The result is stated as its source clauses, without a result bundle. -/
theorem rr63aGb {n : ℕ} (hn : 1 ≤ n) {c z : ℝ} (hq : (c,z) ∈ rr63aParameterSet n) :
    ∀ p ∈ D0,
      |partialU D0 (phi c) p| ≤ max |c| (c^2) * |p.1| ^ (-1 : ℝ) ∧
      |partialV D0 (phi c) p| ≤ max |c| (c^2) * |p.1 * p.2| ^ (-(1 : ℝ) / 2) ∧
      |partialU D0 (partialV D0 (phi c)) p| ≤
        (max |c| (c^2) / 2) * (|p.1| ^ (-(3 : ℝ) / 2) * |p.2| ^ (-(1 : ℝ) / 2)) ∧
      |partialV D0 (partialV D0 (phi c)) p| ≤
        (max |c| (c^2) / 2) * (|p.1| ^ (-(1 : ℝ) / 2) * |p.2| ^ (-(3 : ℝ) / 2)) ∧
      |partialU D0 (partialV D0 (partialV D0 (phi c))) p| ≤
        (max |c| (c^2) / 4) * |p.1 * p.2| ^ (-(3 : ℝ) / 2) ∧
      |partialV D0 (partialV D0 (partialV D0 (phi c))) p| ≤
        (3 * max |c| (c^2) / 4) * (|p.1| ^ (-(1 : ℝ) / 2) * |p.2| ^ (-(5 : ℝ) / 2)) ∧
      |partialV D0 (fun q => Real.log (lapse c q)) p| ≤ max |c| (c^2) * |p.2| ^ (-1 : ℝ) ∧
      |partialV D0 (partialV D0 (fun q => Real.log (lapse c q))) p| ≤
        max |c| (c^2) * |p.2| ^ (-2 : ℝ) ∧
      |partialU D0 (fun q => Real.log (lapse c q)) p| ≤ c^2 * |p.1| ^ (-1 : ℝ) ∧
      lapse c p / (scaleRatio p) ^ (c^2) ≤ 1 ∧
      2 * (4 : ℝ) ^ (-2 * c^2) ≤ gamma c p / (scaleRatio p) ^ (c^2) ∧
      gamma c p / (scaleRatio p) ^ (c^2) ≤ 2 := by
  have hq' := hq
  change (3 : ℝ) / 4 ≤ c ^ 2 ∧ c ^ 2 ≤ 1 - 1 / (2 * (n : ℝ)) ∧ -4 ≤ z ∧ z ≤ -2 at hq'
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hc2 : c ^ 2 ≤ 1 := by
    have h := hq'.2.1
    have hpos : 0 < 2 * (n : ℝ) := by positivity
    have : 0 < 1 / (2 * (n : ℝ)) := by positivity
    linarith
  have hc : |c| ≤ 1 := (abs_le).2 ⟨by nlinarith [sq_nonneg c], by nlinarith [sq_nonneg c]⟩
  have hM1 : |c| ≤ max |c| (c ^ 2) := le_max_left _ _
  have hM2 : c ^ 2 ≤ max |c| (c ^ 2) := le_max_right _ _
  intro p hp
  have hW := garfEight_boundsMono (garfEight_weightedBounds c hp) hM1 hM2
  have hW' :
      |partialU D0 (phi c) p| ≤ max |c| (c ^ 2) * |p.1| ^ (-1 : ℝ) ∧
      |partialV D0 (phi c) p| ≤ max |c| (c ^ 2) * |p.1 * p.2| ^ (-(1 : ℝ) / 2) ∧
      |partialU D0 (partialV D0 (phi c)) p| ≤
        (max |c| (c ^ 2) / 2) * (|p.1| ^ (-(3 : ℝ) / 2) * |p.2| ^ (-(1 : ℝ) / 2)) ∧
      |partialV D0 (partialV D0 (phi c)) p| ≤
        (max |c| (c ^ 2) / 2) * (|p.1| ^ (-(1 : ℝ) / 2) * |p.2| ^ (-(3 : ℝ) / 2)) ∧
      |partialU D0 (partialV D0 (partialV D0 (phi c))) p| ≤
        (max |c| (c ^ 2) / 4) * |p.1 * p.2| ^ (-(3 : ℝ) / 2) ∧
      |partialV D0 (partialV D0 (partialV D0 (phi c))) p| ≤
        (3 * max |c| (c ^ 2) / 4) * (|p.1| ^ (-(1 : ℝ) / 2) * |p.2| ^ (-(5 : ℝ) / 2)) ∧
      |partialV D0 (fun q => Real.log (lapse c q)) p| ≤ max |c| (c ^ 2) * |p.2| ^ (-1 : ℝ) ∧
      |partialV D0 (partialV D0 (fun q => Real.log (lapse c q))) p| ≤
        max |c| (c ^ 2) * |p.2| ^ (-2 : ℝ) := by
    simpa only [WeightedBounds] using hW
  have hU := garfEight_lapseU c hp
  have hSize := garfEight_lapseSize c hp
  have hGamma := garfEight_gammaSize c hp
  have hscale : 0 < (scaleRatio p) ^ (c ^ 2) := by
    apply Real.rpow_pos_of_pos
    unfold scaleRatio
    exact div_pos (abs_pos.mpr (ne_of_lt (lt_of_le_of_lt hp.1 hp.2)))
      (abs_pos.mpr hp.2.ne)
  have hX : lapse c p / (scaleRatio p) ^ (c ^ 2) ≤ 1 :=
    (div_le_one hscale).2 hSize.2.2.1
  exact ⟨hW'.1, hW'.2.1, hW'.2.2.1, hW'.2.2.2.1,
    hW'.2.2.2.2.1, hW'.2.2.2.2.2.1, hW'.2.2.2.2.2.2.1,
    hW'.2.2.2.2.2.2.2, hU, hX, hGamma.1, hGamma.2⟩

end CriticalCollapse.Loc4Uc185
