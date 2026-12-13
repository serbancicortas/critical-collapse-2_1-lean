module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import Mathlib

@[expose] public section
namespace CriticalCollapse.B03265
open Set

/-- Graph node BNC09-03, step 3 (paper
L.766-768): the mixed radius derivative is controlled by the wave
equation from the frozen double-null solution carrier. -/
theorem bnc0903_mixedRadius_bound {Λ L B R : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hp : p ∈ D)
    (hL : |Λ| ≤ L) (hB : |Ω2 p| ≤ B) (hR : |r p| ≤ R)
    (hL0 : 0 ≤ L) (hB0 : 0 ≤ B) (_hR0 : 0 ≤ R) :
    |partialU D (partialV D r) p| ≤ L*B*R/2 := by
  obtain ⟨_,_,_,_,_,_,hw⟩ := hX
  have he := (hw p hp).2.1
  have hmul : |Λ * Ω2 p * r p| ≤ L*B*R := by
    rw [abs_mul,abs_mul]
    gcongr
  have he' : 2 * |partialU D (partialV D r) p| = |Λ * Ω2 p * r p| := by
    rw [← he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

/-- Graph node BNC09-03, step 5 (paper
L.767): the mixed log-lapse derivative is controlled by the scalar
first derivatives and the cosmological source. -/
theorem bnc0903_mixedLogLapse_bound {Λ L B P Q : ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hp : p ∈ D)
    (hL : |Λ| ≤ L) (hB : |Ω2 p| ≤ B)
    (hP : |partialU D φ p| ≤ P) (hQ : |partialV D φ p| ≤ Q)
    (hL0 : 0 ≤ L) (_hB0 : 0 ≤ B) (hP0 : 0 ≤ P) (_hQ0 : 0 ≤ Q) :
    |partialU D (partialV D (fun q => Real.log (Ω2 q))) p| ≤
      P*Q+L*B/2 := by
  obtain ⟨_,_,_,_,_,_,hw⟩ := hX
  have he := (hw p hp).2.2.1
  have hprod : |partialU D φ p * partialV D φ p| ≤ P*Q := by
    rw [abs_mul]
    gcongr
  have hcos : |Λ * Ω2 p| ≤ L*B := by
    rw [abs_mul]
    gcongr
  have htri := abs_add_le (-2 * partialU D φ p * partialV D φ p)
    (Λ * Ω2 p)
  have habs : |2 * partialU D (partialV D (fun q => Real.log (Ω2 q))) p| ≤
      2*P*Q+L*B := by
    rw [he]
    calc
      _ ≤ |-2 * partialU D φ p * partialV D φ p| + |Λ * Ω2 p| := htri
      _ ≤ 2*P*Q+L*B := by
        have h : |-2 * partialU D φ p * partialV D φ p| =
            2*|partialU D φ p * partialV D φ p| := by
          calc
            _ = |(-2:ℝ) * (partialU D φ p * partialV D φ p)| := by ring
            _ = _ := by rw [abs_mul]; norm_num
        rw [h]
        convert add_le_add
          (mul_le_mul_of_nonneg_left hprod (show 0 ≤ (2:ℝ) by norm_num)) hcos using 1
        ring
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at habs
  linarith

/-- Graph node BNC09-03, order-one wave step (arXiv v1 L.825): the scalar mixed derivative is bounded pointwise once
the radius is positive and the two radius slopes and scalar first
derivatives have their current bootstrap bounds. -/
theorem bnc0903_mixedScalar_bound {Λ R A B P Q : ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hp : p ∈ D)
    (hr : R ≤ r p) (hR : 0 < R)
    (hA : |partialU D r p| ≤ A) (hB : |partialV D r p| ≤ B)
    (hP : |partialU D φ p| ≤ P) (hQ : |partialV D φ p| ≤ Q)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q) :
    |partialU D (partialV D φ) p| ≤ (A*Q+B*P)/(2*R) := by
  obtain ⟨_,_,_,_,_,_,hw⟩ := hX
  have he := (hw p hp).1
  have hprod1 : |partialU D r p * partialV D φ p| ≤ A*Q := by
    rw [abs_mul]
    gcongr
  have hprod2 : |partialV D r p * partialU D φ p| ≤ B*P := by
    rw [abs_mul]
    gcongr
  have hnum : |2*r p*partialU D (partialV D φ) p| ≤ A*Q+B*P := by
    rw [he]
    calc
      _ ≤ |partialU D r p * partialV D φ p| +
          |partialV D r p * partialU D φ p| := by
        simpa only [abs_neg,sub_zero,sub_eq_add_neg,abs_neg] using
          abs_add_le (-(partialU D r p * partialV D φ p))
            (-(partialV D r p * partialU D φ p))
      _ ≤ _ := add_le_add hprod1 hprod2
  have hr0 : 0 < r p := hR.trans_le hr
  have hden : 0 < 2*R := by positivity
  have hdenr : 0 < 2*r p := by positivity
  have hnum0 : 0 ≤ A*Q+B*P := add_nonneg (mul_nonneg hA0 hQ0) (mul_nonneg hB0 hP0)
  have hmul : 2*R*|partialU D (partialV D φ) p| ≤ A*Q+B*P := by
    have hmul' : 2*r p*|partialU D (partialV D φ) p| ≤ A*Q+B*P := by
      simpa only [abs_mul,abs_of_pos hdenr] using hnum
    nlinarith [abs_nonneg (partialU D (partialV D φ) p)]
  apply (le_div_iff₀ hden).2
  convert hmul using 1
  ring

/-- Graph node BNC09-03, order-one transport input: on the punctured corner the geometric radius lower
bound turns the scalar wave equation into the sharp radial weight
`4P/(x+y)` when all first derivatives have size at most `P` and
the two radius slopes have size at most one. -/
theorem bnc0903_scalar_corner_weight {Λ x y P : ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hp : p ∈ D)
    (hxy : 0 < x+y) (hr : (x+y)/4 ≤ r p)
    (hU : |partialU D r p| ≤ 1) (hV : |partialV D r p| ≤ 1)
    (hP : |partialU D φ p| ≤ P) (hQ : |partialV D φ p| ≤ P)
    (hP0 : 0 ≤ P) :
    |partialU D (partialV D φ) p| ≤ 4*P/(x+y) := by
  have h := bnc0903_mixedScalar_bound hX hp hr
    (show 0 < (x+y)/4 by positivity) hU hV hP hQ
    (by norm_num) (by norm_num) hP0 hP0
  convert h using 1
  field_simp
  ring

end CriticalCollapse.B03265
