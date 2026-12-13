module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Riia291

/-- Graph nodes P:main-proposition-region-ii#choice-delta1 and #choice-delta2
(arXiv v1 L.1713, L.1677): a strictly higher power can be absorbed at a cutoff
chosen before the evaluation point and the energy. -/
lemma power_absorb {a b C ε : ℝ} (hab : a < b) (hC : 0 < C) (hε : 0 < ε) :
    ∃ U > 0, ∀ x : ℝ, 0 < x → x ≤ U → C * x ^ b ≤ ε * x ^ a := by
  let U : ℝ := (ε / C) ^ (1 / (b - a))
  have hU : 0 < U := Real.rpow_pos_of_pos (div_pos hε hC) _
  refine ⟨U, hU, ?_⟩
  intro x hx hxU
  have hp : x ^ (b - a) ≤ ε / C := by
    have h := Real.rpow_le_rpow hx.le hxU (by linarith : 0 ≤ b - a)
    have he : U ^ (b - a) = ε / C := by
      dsimp [U]
      rw [← Real.rpow_mul (div_pos hε hC).le,
        one_div_mul_cancel (by linarith : b - a ≠ 0), Real.rpow_one]
    exact h.trans_eq he
  have hm : C * x ^ (b - a) ≤ ε := by simpa only [mul_comm] using (le_div_iff₀ hC).1 hp
  calc
    C * x ^ b = (C * x ^ (b - a)) * x ^ a := by
      rw [mul_assoc, ← Real.rpow_add hx, sub_add_cancel]
    _ ≤ ε * x ^ a := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hx.le _)

/-- Graph nodes P:main-proposition-region-ii#choice-delta1 and #choice-delta2
(arXiv v1 L.1713, L.1677): simultaneous absorption of a finite list of bulk powers,
with a single positive cutoff and any prescribed positive improvement factor. -/
lemma power_sum_absorb (a C ε : ℝ) (hC : 0 < C) (hε : 0 < ε)
    (powers : List ℝ) (hpowers : ∀ b ∈ powers, a < b) :
    ∃ U > 0, ∀ x : ℝ, 0 < x → x ≤ U →
      C * (powers.map (fun b => x ^ b)).sum ≤ ε * x ^ a := by
  induction powers generalizing ε with
  | nil =>
    refine ⟨1, one_pos, ?_⟩
    intro x hx _
    simp only [List.map_nil, List.sum_nil, mul_zero]
    exact mul_nonneg hε.le (Real.rpow_nonneg hx.le _)
  | cons b bs ih =>
    obtain ⟨U₁, hU₁, H₁⟩ := power_absorb (hpowers b (by simp)) hC
      (show 0 < ε / 2 by positivity)
    obtain ⟨U₂, hU₂, H₂⟩ := ih (ε / 2) (by positivity)
      (fun z hz => hpowers z (by simp [hz]))
    refine ⟨min U₁ U₂, lt_min hU₁ hU₂, ?_⟩
    intro x hx hxU
    have h1 := H₁ x hx (hxU.trans (min_le_left _ _))
    have h2 := H₂ x hx (hxU.trans (min_le_right _ _))
    simp only [List.map_cons, List.sum_cons, mul_add]
    linarith

end CriticalCollapse.Riia291
