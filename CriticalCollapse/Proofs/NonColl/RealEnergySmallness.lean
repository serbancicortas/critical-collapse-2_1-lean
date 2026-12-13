module

public import CriticalCollapse.Proofs.NonColl.AllMargins
public import CriticalCollapse.Proofs.Riia291.Smallness

@[expose] public section

namespace CriticalCollapse.NonColl

/-- Graph node L94-AUDIT (L1294-CLOSE §3.3–3.4; source L.1654, L.1677):
for each fixed real parameter the two boundary powers and all thirteen
bulk powers have one positive cutoff giving both half-energy factors.
The coefficients are chosen before the cutoff. -/
theorem l94Audit_realEnergySmallness {c : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (C : ℝ) (hC : 0 < C) :
    let t := 1 - c ^ 2
    let δ₁ := l94Delta1 t
    let δ₂ := l94Delta2 t
    ∃ U > 0, ∀ x : ℝ, 0 < x → x ≤ U →
      C * (x ^ (2 + 2 * t - t ^ 2) +
        x ^ ((δ₁ + δ₂ + c ^ 2 + 5 - l94Alpha t) / 2) +
        x ^ ((δ₁ + δ₂ + c ^ 2 + 1 + l94Alpha t) / 2) +
        x ^ (δ₁ / 2 + 1 + t - t ^ 2 / 2) +
        x ^ (δ₁ + c ^ 2 + 1) +
        x ^ ((δ₁ + 3 * c ^ 2 + l94Alpha t + 1) / 2) +
        x ^ ((δ₁ + δ₂ + c ^ 2 + 5 - l94Alpha t) / 2) +
        x ^ ((δ₁ + 4 + 2 * c ^ 2 - l94Alpha t) / 2)) ≤ (1 / 2) * x ^ δ₁ ∧
      C * (x ^ (3 + c ^ 2 - 2 * l94Alpha t) +
        x ^ ((δ₁ + δ₂ + c ^ 2 + 1 - l94Alpha t) / 2) +
        x ^ (δ₂ / 2 + c ^ 2 + 2 - l94Alpha t) +
        x ^ (δ₂ / 2 + 2 * c ^ 2 + 1) +
        x ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - l94Alpha t) / 2) +
        x ^ (δ₂ + c ^ 2 + 3 - l94Alpha t) +
        x ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * l94Alpha t) / 2)) ≤ (1 / 2) * x ^ δ₂ := by
  intro t δ₁ δ₂
  have ht : 0 < t := sub_pos.mpr hc1
  have ht4 : t ≤ 1 / 4 := by dsimp only [t]; linarith
  have hq : c ^ 2 = l94Q t := by dsimp only [l94Q,t]; ring
  have hmargin := l94Margins_bulk ht ht4
  have hflux := l94Margins_preliminaryJFlux ht ht4
  have hbulk (i : Fin 13) : l94BulkTarget t i < l94BulkExponent t i := by
    linarith [hmargin.2 i, hmargin.1]
  let powers₁ := [2 + 2 * t - t ^ 2,
    l94BulkExponent t 0,l94BulkExponent t 1,l94BulkExponent t 2,l94BulkExponent t 3,
    l94BulkExponent t 4,l94BulkExponent t 5,l94BulkExponent t 6]
  let powers₂ := [3 + l94Q t - 2 * l94Alpha t,
    l94BulkExponent t 7,l94BulkExponent t 8,l94BulkExponent t 9,
    l94BulkExponent t 10,l94BulkExponent t 11,l94BulkExponent t 12]
  have hp₁ : ∀ b ∈ powers₁, δ₁ < b := by
    intro b hb
    simp only [powers₁,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [δ₁]; linarith [hflux.2.2.2.2.2.2.2.1]
    all_goals first
      | exact hbulk 0
      | exact hbulk 1
      | exact hbulk 2
      | exact hbulk 3
      | exact hbulk 4
      | exact hbulk 5
      | exact hbulk 6
  have hp₂ : ∀ b ∈ powers₂, δ₂ < b := by
    intro b hb
    simp only [powers₂,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [δ₂]; linarith [hflux.2.2.2.2.2.2.2.2.1]
    all_goals first
      | exact hbulk 7
      | exact hbulk 8
      | exact hbulk 9
      | exact hbulk 10
      | exact hbulk 11
      | exact hbulk 12
  obtain ⟨U₁,hU₁,H₁⟩ := Riia291.power_sum_absorb δ₁ C (1 / 2) hC (by norm_num) powers₁ hp₁
  obtain ⟨U₂,hU₂,H₂⟩ := Riia291.power_sum_absorb δ₂ C (1 / 2) hC (by norm_num) powers₂ hp₂
  refine ⟨min U₁ U₂,lt_min hU₁ hU₂,?_⟩
  intro x hx hxU
  have H₁' := H₁ x hx (hxU.trans (min_le_left _ _))
  have H₂' := H₂ x hx (hxU.trans (min_le_right _ _))
  have he : (l94Delta1 t + (2 + 2 * t - t ^ 2)) / 2 = δ₁ / 2 + 1 + t - t ^ 2 / 2 := by
    dsimp only [δ₁]; ring
  simp only [powers₁,powers₂,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    l94BulkExponent,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,
    add_zero] at H₁' H₂'
  change C * (x ^ (2 + 2 * t - t ^ 2) +
    (x ^ ((δ₁ + δ₂ + l94Q t + 5 - l94Alpha t) / 2) +
    (x ^ ((δ₁ + δ₂ + l94Q t + 1 + l94Alpha t) / 2) +
    (x ^ ((δ₁ + (2 + 2 * t - t ^ 2)) / 2) +
    (x ^ (δ₁ + l94Q t + 1) +
    (x ^ ((δ₁ + 3 * l94Q t + l94Alpha t + 1) / 2) +
    (x ^ ((δ₁ + δ₂ + l94Q t + 5 - l94Alpha t) / 2) +
      x ^ ((δ₁ + 4 + 2 * l94Q t - l94Alpha t) / 2)))))))) ≤ _ at H₁'
  change C * (x ^ (3 + l94Q t - 2 * l94Alpha t) +
    (x ^ ((δ₁ + δ₂ + l94Q t + 1 - l94Alpha t) / 2) +
    (x ^ (δ₂ / 2 + l94Q t + 2 - l94Alpha t) +
    (x ^ (δ₂ / 2 + 2 * l94Q t + 1) +
    (x ^ ((δ₁ + δ₂ + 3 * l94Q t + 3 - l94Alpha t) / 2) +
    (x ^ (δ₂ + l94Q t + 3 - l94Alpha t) +
      x ^ ((δ₂ + 3 * l94Q t + 5 - 2 * l94Alpha t) / 2))))))) ≤ _ at H₂'
  rw [he] at H₁'
  rw [hq]
  constructor
  · convert H₁' using 1 <;> ring
  · convert H₂' using 1 <;> ring

end CriticalCollapse.NonColl
