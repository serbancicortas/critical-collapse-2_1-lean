module

public import CriticalCollapse.Proofs.Loc4.Constants

@[expose] public section
namespace CriticalCollapse.Loc4Tame157
open Loc4

/-- Graph node LOC4-TAME: the three top-order contributions
are bounded by the prescribed b_m, which depends only on m. -/
theorem loc4Tame_topCoefficient (m : ℕ) :
    (4 : ℝ) + (16 / 3) * (3 / 2 : ℝ) ^ (m / 2) ≤ (bConst m : ℝ) := by
  have hs : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (m / 2) := one_le_pow₀ (by norm_num)
  unfold bConst
  push_cast
  nlinarith

/-- Graph node LOC4-TAME: replacing every lower power
by L^(m+2) is valid with precisely L ≥ 1 and δ ≤ 1. -/
theorem loc4Tame_lowerPower {m n : ℕ} {L δ : ℝ}
    (hL : 1 ≤ L) (hδ : δ ≤ 1) (hn : n ≤ m + 2) :
    L ^ n ≤ L ^ (m + 2) ∧ δ * L ^ n ≤ L ^ (m + 2) := by
  have hp := pow_le_pow_right₀ hL hn
  exact ⟨hp, (mul_le_of_le_one_left (by positivity : 0 ≤ L ^ n) hδ).trans hp⟩

/-- Graph node LOC4-TAME: the source's c_m
is exactly the sum of all lower-order coefficients in Step 5. -/
theorem loc4Tame_lowerCoefficient (m : ℕ) (hm : 3 ≤ m) :
    (((m + 1) / 2 : ℕ) : ℝ) * 2 ^ (m + 1) * ((m - 1).bell : ℝ) +
      2 * (m.bell : ℝ) + (2 : ℝ) ^ (m + 2) / 2 * ((m - 1).bell : ℝ) +
      ((m / 2 : ℕ) : ℝ) * (2 ^ (m - 1) + 4 * ((m - 2).bell : ℝ)) +
      (2 : ℝ) ^ m / 2 + 2 * ((m - 1).bell : ℝ) +
      (3 / 2 : ℝ) ^ (m / 2) *
        (((m / 2 : ℕ) : ℝ) * 2 ^ (3 * m - 4) * (fubini (m - 2) : ℝ) +
          (2 / 3) * (2 ^ (m + 1) + 2 ^ (3 * m - 2) * (fubini (m - 1) : ℝ))) =
      (cConst m : ℝ) := by
  have hpow1 : (2 : ℝ) ^ (m + 2) / 2 = 2 ^ (m + 1) := by rw [pow_succ]; ring
  have hpow2 : (2 : ℝ) ^ m / 2 = 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ]
    ring
  rw [hpow1, hpow2]
  unfold cConst
  push_cast
  ring

/-- Graph node LOC4-TAME, Step 5: substituting the
six source bounds gives exactly the prescribed tame constants. -/
theorem loc4Tame_assemble {m : ℕ} (hm : 3 ≤ m) {L δ T κ V : ℝ}
    (hL : 1 ≤ L) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hT : 0 ≤ T)
    (hV : V ≤
      (((m + 1) / 2 : ℕ) : ℝ) * (2 ^ (m + 1) * ((m - 1).bell : ℝ) * L ^ (m + 1)) +
      (δ / 2) * (4 * L * T + 4 * (m.bell : ℝ) * L ^ (m + 1) +
        2 ^ (m + 2) * ((m - 1).bell : ℝ) * L ^ (m + 1)) +
      ((m / 2 : ℕ) : ℝ) * (2 ^ (m - 1) * L ^ 2 + 4 * ((m - 2).bell : ℝ) * L ^ (m - 1)) +
      (δ / 2) * (4 * L * T + 2 ^ m * L ^ 2 + 4 * ((m - 1).bell : ℝ) * L ^ m) + κ +
      (3 / 2 : ℝ) ^ (m / 2) *
        (((m / 2 : ℕ) : ℝ) * (2 ^ (3 * m - 4) * (fubini (m - 2) : ℝ) * L ^ m) +
          (2 / 3) * δ * (8 * L * T + 2 ^ (m + 1) * L ^ 2 +
            2 ^ (3 * m - 2) * (fubini (m - 1) : ℝ) * L ^ (m + 1)))) :
    V ≤ κ + (cConst m : ℝ) * L ^ (m + 2) + (bConst m : ℝ) * L * δ * T := by
  have low (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : n ≤ m + 2) :
      c * L ^ n ≤ c * L ^ (m + 2) :=
    mul_le_mul_of_nonneg_left (loc4Tame_lowerPower hL hδ1 hn).1 hc
  have lowδ (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : n ≤ m + 2) :
      c * δ * L ^ n ≤ c * L ^ (m + 2) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (loc4Tame_lowerPower hL hδ1 hn).2 hc
  have h1 := low ((((m + 1) / 2 : ℕ) : ℝ) * 2 ^ (m + 1) * ((m - 1).bell : ℝ))
    (by positivity) (m + 1) (by omega)
  have h2 := lowδ (2 * (m.bell : ℝ)) (by positivity) (m + 1) (by omega)
  have h3 := lowδ ((2 : ℝ) ^ (m + 2) / 2 * ((m - 1).bell : ℝ)) (by positivity) (m + 1) (by omega)
  have h4 := low (((m / 2 : ℕ) : ℝ) * 2 ^ (m - 1)) (by positivity) 2 (by omega)
  have h5 := low (((m / 2 : ℕ) : ℝ) * 4 * ((m - 2).bell : ℝ)) (by positivity) (m - 1) (by omega)
  have h6 := lowδ ((2 : ℝ) ^ m / 2) (by positivity) 2 (by omega)
  have h7 := lowδ (2 * ((m - 1).bell : ℝ)) (by positivity) m (by omega)
  have h8 := low ((3 / 2 : ℝ) ^ (m / 2) * ((m / 2 : ℕ) : ℝ) *
      2 ^ (3 * m - 4) * (fubini (m - 2) : ℝ)) (by positivity) m (by omega)
  have h9 := lowδ ((3 / 2 : ℝ) ^ (m / 2) * (2 / 3) * 2 ^ (m + 1)) (by positivity) 2 (by omega)
  have h10 := lowδ ((3 / 2 : ℝ) ^ (m / 2) * (2 / 3) * 2 ^ (3 * m - 2) *
      (fubini (m - 1) : ℝ)) (by positivity) (m + 1) (by omega)
  have htop := mul_le_mul_of_nonneg_right (loc4Tame_topCoefficient m)
    (show 0 ≤ L * δ * T by positivity)
  have hcoeff := congrArg (fun x : ℝ => x * L ^ (m + 2)) (loc4Tame_lowerCoefficient m hm)
  linarith

/-- Graph node LOC4-INV#constants: the cutoff chosen
from b_j and L makes the top-order multiplier at most one half. -/
theorem loc4Inv_halfMultiplier {j : ℕ} {L δ : ℝ} (hL : 0 < L)
    (hδ : δ ≤ 1 / (2 * (bConst j : ℝ) * L)) :
    (bConst j : ℝ) * L * δ ≤ 1 / 2 := by
  have hb : (0 : ℝ) < (bConst j : ℝ) := by unfold bConst; positivity
  have hd : 0 < 2 * (bConst j : ℝ) * L := by positivity
  have h := (le_div_iff₀ hd).mp hδ
  nlinarith

/-- Graph node LOC4-INV: the exact recursion M_j
absorbs the tame forcing and the one-half top-order contribution. -/
theorem loc4Inv_absorb {κ : ℕ → ℝ} {j : ℕ} {L δ T : ℝ}
    (hL : 0 < L) (hδ : δ ≤ 1 / (2 * (bConst j : ℝ) * L))
    (hT : 0 ≤ T) (hTM : T ≤ MStep κ j L) :
    κ j + (cConst j : ℝ) * L ^ (j + 2) + (bConst j : ℝ) * L * δ * T ≤
      MStep κ j L := by
  have hhalf := mul_le_mul_of_nonneg_right (loc4Inv_halfMultiplier hL hδ) hT
  have hnon : 0 ≤ (j + 2 : ℝ) * 2 ^ (j - 3) * κ j ^ 2 := by positivity
  unfold MStep at hTM ⊢
  nlinarith

end CriticalCollapse.Loc4Tame157
