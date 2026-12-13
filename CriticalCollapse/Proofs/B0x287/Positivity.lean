module

public import Mathlib
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section

namespace CriticalCollapse.B0x287

open Set B0 Elem

/-- Graph node B0-EXTPOS (corrected by
P51E3-CLOSE C5): the absolute H7 error is at most one quarter of the leading
coefficient at the stated threshold. This scalar lemma is uniform in the cone. -/
theorem b0Extpos_threshold {κ C β x : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (hβ : 0 < β) (hx : 0 ≤ x) (hsmall : x ≤ (κ / (4 * C)) ^ (1 / β)) :
    C * x ^ β ≤ κ / 4 := by
  have hratio : 0 ≤ κ / (4 * C) := by positivity
  have hp := Real.rpow_le_rpow hx hsmall hβ.le
  have hpow : ((κ / (4 * C)) ^ (1 / β)) ^ β = κ / (4 * C) := by
    simpa only [one_div] using Real.rpow_inv_rpow hratio hβ.ne'
  rw [hpow] at hp
  calc
    C * x ^ β ≤ C * (κ / (4 * C)) := mul_le_mul_of_nonneg_left hp hC.le
    _ = κ / 4 := by field_simp

/-- Graph node B0-EXTPOS (DEPGRAPH corrected
absolute-error threshold): under the full B0-IN51 conclusion for the selected
exterior extension, the frozen within-domain radius derivative is positive with
lower bound `(κ/4)|u|^(c²+2)`. The constants κ and C_E are fixed before the cone
and width; no dependence on u_in, V_0 or the point is introduced. -/
theorem b0Extpos_of_inputs {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ}
    (κ C_E : ℝ) (hκ : 0 < κ) (hCE : 0 < C_E)
    {uIn V0 : ℝ} {Ω2 r φ Ωminus rminus φminus : ℝ × ℝ → ℝ}
    (hsmall : |uIn| ≤ min (1 / 2) ((κ / (4 * C_E)) ^ (1 / (2 - b0alpha n))))
    (hB0IN51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) Ω2 r φ ∧
      EqOn Ω2 Ωminus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn φ φminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        C_E⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_E * |Real.log (-p.1)| ∧
        C_E⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
        |partialU (regionExt uIn V0) φ p| ≤ C_E * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φ) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C_E * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C_E ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        C_E⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C_E * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C_E * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))) :
    ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) := by
  intro p hp
  have hu : p.1 < 0 := hp.2.1
  have hui : uIn < 0 := lt_of_le_of_lt hp.1 hu
  have habs : |p.1| ≤ |uIn| := by rw [abs_of_neg hu, abs_of_neg hui]; linarith [hp.1]
  have hβ : 0 < 2 - b0alpha n := (b0Par_two_sub_alpha n hn).2.1
  have hc := b0Extpos_threshold hκ hCE hβ (abs_nonneg p.1)
    (habs.trans (hsmall.trans (min_le_right _ _)))
  have hpow : 0 < |p.1| ^ (b0c n ^ 2 + 2) :=
    Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
  have hH7 := (hB0IN51.2.2.2.2 p hp).2.2.2.2.2.2.2.2.1
  have herr := (abs_le.mp hH7).1
  have hmul := mul_le_mul_of_nonneg_right hc hpow.le
  constructor
  · nlinarith [show C_E * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) =
      (C_E * |p.1| ^ (2 - b0alpha n)) * |p.1| ^ (b0c n ^ 2 + 2) by ring]
  · exact mul_pos (by positivity) hpow

end CriticalCollapse.B0x287
