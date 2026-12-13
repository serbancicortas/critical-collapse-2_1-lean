module

public import CriticalCollapse.Proofs.RiEps.ScalarNormalizedJets

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- RIE-BCU: the nine positive-order null rows give the ordered
mixed-jet estimate in the normalization used by the Bondi conversion. -/
theorem bondi_normalized_mixedJets {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {B U V X s : ℝ} (hU : 0 < U)
    (hv : |partialV D f p| ≤ B*X^s/V)
    (hvv : |partialV D (partialV D f) p| ≤ B*X^s/V^2)
    (hvvv : |partialV D (partialV D (partialV D f)) p| ≤ B*X^s/V^3)
    (hu : |partialU D f p| ≤ B/U*X^(s+1))
    (hvu : |partialV D (partialU D f) p| ≤ B/U*X^(s+1)/V)
    (hvvu : |partialV D (partialV D (partialU D f)) p| ≤ B/U*X^(s+1)/V^2)
    (huu : |partialU D (partialU D f) p| ≤ B/U^2*X^(s+2))
    (hvuu : |partialV D (partialU D (partialU D f)) p| ≤ B/U^2*X^(s+2)/V)
    (huuu : |partialU D (partialU D (partialU D f)) p| ≤ B/U^3*X^(s+3)) :
    ∀ a j : ℕ, a+j ≤ 3 → 0 < a+j →
      |((partialV D)^[a] ((partialU D)^[j] f)) p| ≤
        B*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a := by
  intro a j haj hpos
  have hweight : B*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a =
      B/U^j*X^(s+(j:ℝ))/V^a := by
    rw [Real.rpow_neg hU.le, Real.rpow_natCast]
    ring
  rw [hweight]
  clear hweight
  have ha : a ≤ 3 := by omega
  have hj : j ≤ 3 := by omega
  interval_cases a <;> interval_cases j <;> try omega
  all_goals first
    | simpa using hu
    | simpa using huu
    | simpa using huuu
    | simpa using hv
    | simpa using hvu
    | simpa using hvuu
    | simpa using hvv
    | simpa using hvvu
    | simpa using hvvv

/-- RIE-BCU: a bounded field or a gamma-weighted field satisfies
the common zeroth-order normalization on the small cone. -/
theorem bondi_normalized_value {x B U X s : ℝ} (hB : 0 ≤ B)
    (hU : 0 < U) (hU1 : U ≤ 1) (hX : 1 ≤ X) (hx : |x| ≤ B*X^s) :
    |x| ≤ B*U^(-3:ℝ)*X^(s+3) := by
  have hUp : 1 ≤ U^(-3:ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hU hU1 (by norm_num)
  have hXp : X^s ≤ X^(s+3) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  calc
    _ ≤ B*X^s := hx
    _ ≤ (B*U^(-3:ℝ))*X^(s+3) := by
      exact mul_le_mul (le_mul_of_one_le_right hB hUp) hXp
        (Real.rpow_nonneg (zero_le_one.trans hX) _) (by positivity)

end CriticalCollapse.RiEps
