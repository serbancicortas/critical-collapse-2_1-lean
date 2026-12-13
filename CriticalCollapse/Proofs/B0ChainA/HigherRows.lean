module

public import CriticalCollapse.Proofs.B0ChainA.BaseAssembly
public import CriticalCollapse.Proofs.B0ChainA.MixedRows

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 B0.Hyp51 Elem

/-- Graph node B0-HYP51: derive ALL FIVE
higher mixed bounds from the raw quantitative cone limits and the same-field
REG41 local source solution. The canonical BaseBounds are constructed, F1-F5
come from the landed order45 proof, and the final derivatives are exactly the
source V-derivatives of UVf. One coefficient is chosen before u_in and fields.
This is a source-data helper, not a conditional node export with a fragmentary
named IN41 hypothesis. -/
theorem hyp51_higherRows_from_limits (n : ℕ) (hn : 4 ≤ n) (Λ κ C : ℝ)
    (hΛ : Λ < 0) (hC : 0 < C) :
    ∃ C_H > 0, ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ 1 →
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
      let q := b0c n ^ 2
      let l : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
      IsDoubleNullSolution 3 Λ D Ω r φ →
      ConeInputs n Λ uIn r l φ →
      (∀ u ∈ Ico uIn 0,
        |u|/2 ≤ r (u,0) ∧ r (u,0) ≤ C*|u| ∧
        |partialU D r (u,0)+1/2| ≤ C*|u|^2 ∧
        |partialV D r (u,0)-κ/2*|u|^(q+2)| ≤ C*(|κ/2*|u|^(q+2)| * |u|^(2-b0alpha n)) ∧
        |partialU D φ (u,0)-b0c n/(|u|)| ≤ C*|u|^(1-b0alpha n) ∧
        Ω (u,0) ≤ C*|u|^q ∧
        |partialV D φ (u,0)| ≤ C*|u|^(q+1) ∧
        |partialU D (partialV D φ) (u,0)| ≤ C*|u|^q ∧
        |partialV D l (u,0)| ≤ C*|u|^(q+1) ∧
        |partialV D (partialV D r) (u,0)| ≤ C*|u|^(2*q+3) ∧
        |Real.sqrt (r (u,0))*partialV D (partialV D φ) (u,0)| ≤ C*|u|^(2*q+5/2) ∧
        |partialU D (partialV D (partialV D φ)) (u,0)| ≤ C*|u|^(2*q+1) ∧
        |partialV D (partialV D l) (u,0)| ≤ C*|u|^(2*q+2) ∧
        |partialU D (partialV D (partialV D r)) (u,0)| ≤ C*|u|^(2*q+2) ∧
        |partialV D (partialV D (partialV D r)) (u,0)| ≤ C*|u|^(3*q+4) ∧
        |Real.sqrt (r (u,0))*partialV D (partialV D (partialV D φ)) (u,0)| ≤ C*|u|^(3*q+7/2) ∧
        |partialV D (partialV D (partialV D l)) (u,0)| ≤ C*|u|^(3*q+3)) →
      ∀ u ∈ Ico uIn 0,
        |(partialV D)^[2] (partialU D (partialV D φ)) (u,0)| ≤
          C_H*|u|^(3*(q+1)-1) ∧
        |partialV D (partialU D (partialV D l)) (u,0)| ≤
          C_H*|u|^(2*(q+1)-1) ∧
        |(partialV D)^[2] (partialU D (partialV D l)) (u,0)| ≤
          C_H*|u|^(3*(q+1)-1) ∧
        |(partialV D)^[2] (partialU D (partialV D r)) (u,0)| ≤
          C_H*|u|^(3*(q+1)) ∧
        |(partialV D)^[3] (partialU D (partialV D r)) (u,0)| ≤
          C_H*|u|^(4*(q+1)) := by
  obtain ⟨C0,hC0,hBase⟩ := hyp51_baseBounds n hn Λ κ C hC
  obtain ⟨K,hK⟩ := b0Weight_cSq n Λ C0
  refine ⟨max 1 K,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro uIn huIn hU Ω r φ
  dsimp only
  intro hsol hBackground hrows u hu
  have hb := hBase uIn huIn hU Ω r φ hsol hrows
  have hF := original_formulas (by omega : 1 ≤ n) hΛ huIn hBackground
  have hh := hK uIn _ hb hF u hu
  obtain ⟨_,hP,hl2,hl3,_,hr3,hr4⟩ := hyp51_canonical_mixed (by omega) hΛ huIn hBackground u hu
  rw [hP,hl2,hl3,hr3,hr4] at hh
  have widen {s x : ℝ} (hx : |x| ≤ K*|u|^s) : |x| ≤ max 1 K*|u|^s :=
    hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg u) s))
  exact ⟨widen hh.1,widen hh.2.1,widen hh.2.2.1,widen hh.2.2.2.1,widen hh.2.2.2.2⟩

end CriticalCollapse.B0ChainA
