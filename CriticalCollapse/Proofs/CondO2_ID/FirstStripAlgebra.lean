module

public import CriticalCollapse.Proofs.CondO2_ID.FirstStrip

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom NCData O2Chain

set_option autoImplicit false

/-- The chart, matching-power, and coefficient rows hold uniformly on the
first strip for the ambient derivatives of the two radii. -/
theorem o2Id_firstStripAlgebra {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioc (0 : ℝ) (1 / 2),
      let ce := cEps c ε
      let m := RrChainC.firstStripIndex c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let DB := b0D uIn
      let K := curveCoeffEps c Λ ε
      ∀ {S' : Set (ℝ × ℝ)}, IsBPast S S' → ∀ p ∈ S',
        ∀ {D : Set (ℝ × ℝ)} {R Rb : ℝ × ℝ → ℝ},
          0 < partialV D R p → 0 < partialV DB Rb p →
        let b := uCurve ce Λ p.2
        let L := ε * (2 - ε) * c ^ 2 * Real.log (1 / |p.2|)
        let kε := ce ^ 2 * (ce ^ 2 + 2)
        let kb := c ^ 2 * (ce ^ 2 + 2)
        let A := (4 : ℝ) ^ (2 * ce ^ 2 - 1 / 2) * (4 / |Λ|)
        let B := (4 : ℝ) ^ (-2 * ce ^ 2 - 1 / 2) * |Λ|
        0 ≤ L ∧
        Real.log (chartVPartial m (ce ^ 2) D R p) -
            Real.log (chartVPartial (n : ℝ) (c ^ 2) DB Rb p) =
          Real.log (m / (n : ℝ)) + L +
            (Real.log (partialV D R p) - Real.log (partialV DB Rb p)) ∧
        kb = (ce ^ 2 + alphaC ce) / (1 - ε) ^ 2 ∧
        |b| ^ kε = A * |p.2| ^ (ce ^ 2) ∧
        |b| ^ kb = A ^ (1 / (1 - ε) ^ 2) * |p.2| ^ (c ^ 2) ∧
        |b| ^ (-kε) = B * |p.2| ^ (-ce ^ 2) ∧
        |b| ^ (-kb) = B ^ (1 / (1 - ε) ^ 2) * |p.2| ^ (-c ^ 2) ∧
        |Real.log (K ^ (ce ^ 2 - c ^ 2))| ≤ C * ε := by
  intro c
  obtain ⟨U, hU, hgeom⟩ := o2Id_firstStripCharacteristic hn hΛ
  let C := 10 * (Real.log 4 + |Real.log (|Λ|)|)
  have hC : 0 < C := mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg (Real.log_pos (by norm_num)) (abs_nonneg _))
  refine ⟨U, hU, C, hC, ?_⟩
  intro uIn huIn ε hε ce m S DB K S' hpast p hp D R Rb hR hRb b L kε kb A B
  obtain ⟨hce, hce1, _, hv, hv1, _, _⟩ := hgeom uIn huIn ε hε hpast p hp
  have he1 : ε < 1 := hε.2.trans_lt (by norm_num)
  have he : 1 - ε ≠ 0 := (sub_pos.mpr he1).ne'
  have hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)) := b0Par_c_sq n hn
  have hcne : c ≠ 0 := by
    intro hz
    change 0 < ((1 - ε) * c) ^ 2 at hce
    simp [hz] at hce
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm : 0 < m := one_div_pos.mpr (mul_pos zero_lt_two (sub_pos.mpr hce1))
  have hL : 0 ≤ L := by
    have hv0 := abs_pos.mpr hv.ne
    exact mul_nonneg (mul_nonneg (mul_nonneg hε.1.le (by linarith)) (sq_nonneg c))
      (Real.log_nonneg ((le_div_iff₀ hv0).2 (by simpa using hv1)))
  have hkb : kb = (ce ^ 2 + alphaC ce) / (1 - ε) ^ 2 := by
    dsimp [kb, ce, cEps, alphaC]
    field_simp [he]
    ring
  obtain ⟨hAε, hAb, hBε, hBb⟩ := o2Id_matchingPrefactors hcne hΛ hv he1
  refine ⟨hL, o2Id_chartLog_distinctDomains hn0 hm hv hR hRb, hkb,
    hAε, hAb, hBε, hBb, ?_⟩
  change |Real.log ((Riid288.curveK ((1 - ε) * c) Λ) ^ (((1 - ε) * c) ^ 2 - c ^ 2))|
    ≤ C * ε
  exact o2Id_coefficientLog n hn hΛ hc hε.1.le hε.2

end CriticalCollapse.Cond
