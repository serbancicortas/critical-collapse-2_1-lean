module

public import CriticalCollapse.Proofs.RiEps.Gamma

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.6): the first two
pure-u squared-lapse jets in terms of the actual logarithmic lapse.
Finite C2 and positivity suffice on the closed carrier. -/
theorem squaredLapse_pureU_jets
    {D : Set (ℝ × ℝ)} {O : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hO : ContDiffOn ℝ 2 O D)
    (hpos : ∀ q ∈ D, 0 < O q) {p : ℝ × ℝ} (hp : p ∈ D) :
    let L := fun q => Real.log (O q)
    partialU D O p = O p*partialU D L p ∧
    partialU D (partialU D O) p =
      O p*(partialU D (partialU D L) p+(partialU D L p)^2) := by
  intro L
  have hL : ContDiffOn ℝ 2 L D := hO.log (fun q hq => (hpos q hq).ne')
  have he (q : ℝ × ℝ) (hq : q ∈ D) : partialU D O q = O q*partialU D L q := by
    rw [GT03.partialU_log (hD q hq) ((hO.differentiableOn (by norm_num)) q hq) (hpos q hq).ne']
    field_simp [(hpos q hq).ne']
  refine ⟨he p hp,?_⟩
  rw [partialU_congr he hp,partialU_mul (f := O) (g := partialU D L) (hD p hp)
    ((hO.differentiableOn (by norm_num)) p hp) (differentiableWithinAt_partialU hL hD hp),he p hp]
  ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.6): the quantitative
squared-lapse jet bounds used by U6/U8 follow from U1/U5, preserving
the logarithmic factor and a coefficient fixed before fields/scales. -/
theorem squaredLapse_pureU_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {O : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ D → ContDiffOn ℝ 2 O D → (∀ q ∈ D, 0 < O q) →
      ∀ {p : ℝ × ℝ}, p ∈ D → ∀ {U X s : ℝ}, 0 < U → 1 ≤ X →
      let L := fun q => Real.log (O q)
      |O p| ≤ B*X^s → |partialU D L p| ≤ B/U →
      |partialU D (partialU D L) p| ≤ B/U^2*(1+Real.log X) →
      |partialU D O p| ≤ C*X^s/U ∧
      |partialU D (partialU D O) p| ≤ C*X^s/U^2*(1+Real.log X) := by
  let C := 1+B^2+B^3
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D O hD hO hpos p hp U X s hU hX L h0 h1 h2
  have hXp : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hlog : 1 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX]
  have he := squaredLapse_pureU_jets hD hO hpos hp
  change partialU D O p = O p*partialU D L p ∧
    partialU D (partialU D O) p = O p*(partialU D (partialU D L) p+(partialU D L p)^2) at he
  constructor
  · rw [he.1,abs_mul]
    calc
      _ ≤ (B*X^s)*(B/U) := by gcongr
      _ = B^2*X^s/U := by ring
      _ ≤ C*X^s/U := by gcongr; dsimp only [C]; linarith only [pow_nonneg hB 3]
  · rw [he.2,abs_mul]
    calc
      _ ≤ |O p| *(|partialU D (partialU D L) p|+|partialU D L p|^2) := by
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_pow])
      _ ≤ (B*X^s)*(B/U^2*(1+Real.log X)+(B/U)^2) := by gcongr
      _ = B^2*X^s/U^2*(1+Real.log X)+B^3*X^s/U^2 := by ring
      _ ≤ (B^2+B^3)*X^s/U^2*(1+Real.log X) := by
        have H := le_mul_of_one_le_right (show 0 ≤ B^3*X^s/U^2 by positivity) hlog
        simp only [div_eq_mul_inv] at H ⊢
        nlinarith only [H]
      _ ≤ C*X^s/U^2*(1+Real.log X) := by gcongr; dsimp only [C]; linarith only []

/-- Graph node RIE-HU (RIEOPEN-CLOSE §1.2, L): the integrable
exponent s<1 absorbs the logarithm with an explicit coefficient. -/
theorem integrableExponent_log_weight
    {X s : ℝ} (hX : 1 ≤ X) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    X^s*(1+Real.log X) ≤ (1-s)⁻¹*X := by
  have hXp : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have ht : 0 < 1-s := by linarith only [hs1]
  have H := mul_le_mul_of_nonneg_left
    (one_add_log_le_rpow hX ht (by linarith only [hs0])) (Real.rpow_nonneg hXp.le s)
  calc
    _ ≤ X^s*((1-s)⁻¹*X^(1-s)) := H
    _ = (1-s)⁻¹*(X^s*X^(1-s)) := by ring
    _ = _ := by rw [← Real.rpow_add hXp]; norm_num

end CriticalCollapse.RiEps
