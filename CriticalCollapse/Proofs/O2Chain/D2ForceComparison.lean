module

public import CriticalCollapse.Proofs.O2Chain.D2KernelComparison
public import CriticalCollapse.Proofs.O2Chain.RadiusQuotientErrors

@[expose] public section

namespace CriticalCollapse.O2Chain

/-- Graph node O2-D2 (RR-63D-64C1 §3.5): the two radius differences
in II-f give the ingoing quotient defect, with the loss only in the
ingoing variable. The constants are the incoming radius comparability
and difference constants. -/
theorem o2D2_ingoingQuotientEnvelope
    {s q θ ε L H r re ru rue : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hq : q ≤ 1)
    (hε : 0 ≤ ε) (hL : 0 < L) (hH : 0 ≤ H)
    (hr : L * s ≤ r) (hre : L * s ≤ re) (hru : |ru| ≤ H)
    (hδr : |re - r| ≤ H * ε * s ^ (q + 2 - θ))
    (hδru : |rue - ru| ≤ H * ε * s ^ (2 - θ)) :
    |rue / (2 * re) - ru / (2 * r)| ≤
      (H / (2 * L) + H ^ 2 / (2 * L ^ 2)) * ε * s ^ (q - θ) := by
  have hLs : 0 < L * s := mul_pos hL hs
  have hr0 := hLs.trans_le hr
  have hre0 := hLs.trans_le hre
  have hsPow : s ^ (1 - θ) ≤ s ^ (q - θ) :=
    Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)
  have hR : 2 * (L * s) * (L * s) ≤ 2 * r * re := by gcongr
  have hprod : |ru| * |re - r| ≤ H * (H * ε * s ^ (q + 2 - θ)) :=
    mul_le_mul hru hδr (abs_nonneg _) hH
  have hfirst : |rue - ru| / (2 * re) ≤ H / (2 * L) * ε * s ^ (1 - θ) := by
    calc
      _ ≤ (H * ε * s ^ (2 - θ)) / (2 * (L * s)) :=
        div_le_div₀ (by positivity) hδru (by positivity) (by gcongr)
      _ = _ := by
        rw [show 2 - θ = (1 - θ) + 1 by ring, Real.rpow_add hs, Real.rpow_one]
        field_simp
  have hsecond : |ru| * |re - r| / (2 * r * re) ≤
      H ^ 2 / (2 * L ^ 2) * ε * s ^ (q - θ) := by
    calc
      _ ≤ (H * (H * ε * s ^ (q + 2 - θ))) / (2 * (L * s) * (L * s)) :=
        div_le_div₀ (by positivity) hprod (by positivity) hR
      _ = _ := by
        rw [show q + 2 - θ = (q - θ) + 2 by ring, Real.rpow_add hs, Real.rpow_two]
        field_simp
  calc
    _ ≤ (|rue - ru| * |re⁻¹| + |ru| * |re - r| * |r⁻¹| * |re⁻¹|) / 2 :=
      o2D2_ingoingQuotientError hr0.ne' hre0.ne'
    _ = |rue - ru| / (2 * re) + |ru| * |re - r| / (2 * r * re) := by
      rw [abs_of_pos (inv_pos.mpr hr0), abs_of_pos (inv_pos.mpr hre0)]
      field_simp
    _ ≤ (H / (2 * L) * ε) * s ^ (q - θ) +
        H ^ 2 / (2 * L ^ 2) * ε * s ^ (q - θ) :=
      add_le_add (hfirst.trans (mul_le_mul_of_nonneg_left hsPow (by positivity))) hsecond
    _ = _ := by ring

/-- Graph node O2-D2 (RR-O2 §8.3(ii)): the radius difference in II-f
gives a bounded relative error, with a spare positive ingoing power.
This is the contribution of the radius difference to the lapse-radius
product in the transport coefficient. -/
theorem o2D2_relativeRadiusEnvelope {s q θ ε L H r re : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hqθ : 0 ≤ q + 1 - θ)
    (hε : 0 ≤ ε) (hL : 0 < L) (hH : 0 ≤ H)
    (hr : L * s ≤ r) (hδr : |re - r| ≤ H * ε * s ^ (q + 2 - θ)) :
    |(re - r) / r| ≤ (H / L) * ε := by
  have hLs : 0 < L * s := mul_pos hL hs
  rw [abs_div, abs_of_pos (hLs.trans_le hr)]
  calc
    _ ≤ (H * ε * s ^ (q + 2 - θ)) / (L * s) :=
      div_le_div₀ (by positivity) hδr hLs hr
    _ = (H / L) * ε * s ^ (q + 1 - θ) := by
      rw [show q + 2 - θ = (q + 1 - θ) + 1 by ring, Real.rpow_add hs, Real.rpow_one]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hs.le hs1 hqθ)

/-- Graph node O2-D2 (RR-O2 §8.3(ii)–(iii)): split the coefficient
part of the actual second Bondi forcing into its ingoing quotient and
its weighted lapse-radius product. The relative radius error is paid
by the same logarithmic weight as the relative lapse error. -/
theorem o2D2_forceComparison
    {Λ ε k W A R ell : ℝ} {D De : Set (ℝ × ℝ)}
    {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hk : 0 ≤ k) (hW : 0 ≤ W)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hell : 1 ≤ ell) (hr : r p ≠ 0) :
    let γ := Model2.renormLapse D Ω2 r p
    let γe := Model2.renormLapse De Ω2e re p
    let Θ := bondiRadial D r (bondiRadial D r φ) p
    let ΔS := bondiSecondSource Λ De Ω2e re φe p -
      (1 - ε) * bondiSecondSource Λ D Ω2 r φ p
    let Q := partialU De re p / (2 * re p) - partialU D r p / (2 * r p)
    γ ≠ 0 → |γe / γ - 1| ≤ A * ε * ell →
    |(re p - r p) / r p| ≤ R * ε → |γe / γ| ≤ 1 + A →
    k * |Λ * γ * r p| ≤ W →
    k * |ΔS - (1 - ε) * (bondiSecondCoefficient Λ De Ω2e re p -
        bondiSecondCoefficient Λ D Ω2 r p) * Θ| ≤
      k * |ΔS| + k * |Q| * |Θ| + (A + (1 + A) * R) * ε * W * ell * |Θ| := by
  intro γ γe Θ ΔS Q hγ ha hrel hγrel hw
  have h1ε : |1 - ε| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hε1)]; linarith
  have hproduct :
      Λ * γe * (re p - r p) = (Λ * γ * r p) * ((γe / γ) * ((re p - r p) / r p)) := by
    field_simp
  have hsplit := o2D2_coefficientSplit (Λ := Λ) (De := De) (Ω2e := Ω2e) (re := re) hγ
  change _ = Q + Λ * γ * r p * (γe / γ - 1) + Λ * γe * (re p - r p) at hsplit
  let defect := (γe / γ - 1) + (γe / γ) * ((re p - r p) / r p)
  have heq : bondiSecondCoefficient Λ De Ω2e re p -
      bondiSecondCoefficient Λ D Ω2 r p = Q + (Λ * γ * r p) * defect := by
    rw [hsplit, hproduct]
    dsimp [defect]
    ring
  have hdef : |defect| ≤ (A + (1 + A) * R) * ε * ell := by
    calc
      _ ≤ |γe / γ - 1| + |γe / γ| * |(re p - r p) / r p| := by
        simpa only [defect, abs_mul] using
          abs_add_le (γe / γ - 1) ((γe / γ) * ((re p - r p) / r p))
      _ ≤ A * ε * ell + (1 + A) * (R * ε) :=
        add_le_add ha (mul_le_mul hγrel hrel (abs_nonneg _) (by positivity))
      _ ≤ _ := by
        have hEll := mul_nonneg (show 0 ≤ (1 + A) * R * ε by positivity)
          (sub_nonneg.mpr hell)
        nlinarith only [hEll]
  rw [heq]
  have hsum :
      |ΔS - (1 - ε) * (Q + (Λ * γ * r p) * defect) * Θ| ≤
        |ΔS| + (|Q| + |Λ * γ * r p| * |defect|) * |Θ| := by
    calc
      _ ≤ |ΔS| + |1 - ε| * |Q + (Λ * γ * r p) * defect| * |Θ| := by
        simpa only [abs_mul] using
          (abs_sub _ _ : |ΔS - (1 - ε) * (Q + (Λ * γ * r p) * defect) * Θ| ≤
            |ΔS| + |(1 - ε) * (Q + (Λ * γ * r p) * defect) * Θ|)
      _ ≤ _ := by
        have htri := abs_add_le Q ((Λ * γ * r p) * defect)
        rw [abs_mul] at htri
        have hh := mul_le_mul h1ε htri (abs_nonneg _) zero_le_one
        rw [one_mul] at hh
        exact add_le_add (le_refl |ΔS|) (mul_le_mul_of_nonneg_right hh (abs_nonneg Θ))
  calc
    _ ≤ k * (|ΔS| + (|Q| + |Λ * γ * r p| * |defect|) * |Θ|) :=
      mul_le_mul_of_nonneg_left hsum hk
    _ = k * |ΔS| + k * |Q| * |Θ| + (k * |Λ * γ * r p|) * |defect| * |Θ| := by ring
    _ ≤ k * |ΔS| + k * |Q| * |Θ| + (W * ((A + (1 + A) * R) * ε * ell)) * |Θ| := by
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
        (mul_le_mul hw hdef (abs_nonneg _) hW) (abs_nonneg _))
    _ = _ := by ring

/-- Graph node O2-D2 (RR-64-B §4.2 and RR-O2 §8.3): the weight upper
bound gives the required outgoing-derivative ratio upper bound using
the diagonal lower bound at `u'`, where the ratio equals one. Here `A` is
`(X' + Y) / (X + Y)`, and `g` is the positive scale
`X' / ((X' + Y) |u'|)`. -/
theorem o2D2_outgoingRatio_of_weight {d A g G W C : ℝ}
    (hd : 0 ≤ d) (hA : 0 ≤ A) (hg : 0 < g) (hG : 0 < G) (hC : 0 ≤ C)
    (hLower : G * g ≤ W) (hUpper : d ^ 2 * W ≤ C * A ^ 2 * g) :
    d ≤ Real.sqrt (C / G) * A := by
  have hsq : d ^ 2 ≤ C / G * A ^ 2 := by
    have h := (mul_le_mul_of_nonneg_left hLower (sq_nonneg d)).trans hUpper
    have hh := (le_div_iff₀ (mul_pos hG hg)).2 (by simpa only [mul_assoc] using h)
    convert hh using 1
    field_simp
  have hh := Real.sqrt_le_sqrt hsq
  simpa only [Real.sqrt_sq hd, Real.sqrt_mul (div_nonneg hC hG.le),
    Real.sqrt_sq hA] using hh

/-- Graph node O2-D2 (RR-64-B §4.2): extract the actual ratio estimate
from the two-sided weight comparison by evaluating its lower side
with both points equal to the segment point. No independent lapse-radius
estimate is required for this conversion. -/
theorem o2D2_ratio_from_diagonal {Λ v u t X T Y L H : ℝ}
    {De : Set (ℝ × ℝ)} {Ω2e re : ℝ × ℝ → ℝ}
    (ht : 0 < |t|) (hX : 0 < X) (hT : 0 < T) (hY : 0 ≤ Y)
    (hL : 0 < L) (hH : 0 ≤ H)
    (hdu : 0 < partialV De re (u, v)) (hdt : 0 < partialV De re (t, v)) :
    let W := fun a b : ℝ =>
      (partialV De re (b, v) / partialV De re (a, v)) ^ 2 *
        (|Λ| * Model2.renormLapse De Ω2e re (b, v) * re (b, v))
    L * ((T + Y) * T / ((T + Y) ^ 2 * |t|)) ≤ W t t →
    W u t ≤ H * ((T + Y) * T / ((X + Y) ^ 2 * |t|)) →
    partialV De re (t, v) / partialV De re (u, v) ≤
      Real.sqrt (H / L) * ((T + Y) / (X + Y)) := by
  intro W hLower hUpper
  have hTY : 0 < T + Y := add_pos_of_pos_of_nonneg hT hY
  have hXY : 0 < X + Y := add_pos_of_pos_of_nonneg hX hY
  have hDiag : (T + Y) * T / ((T + Y) ^ 2 * |t|) = T / ((T + Y) * |t|) := by
    field_simp [hTY.ne', ht.ne']
  have hOff : (T + Y) * T / ((X + Y) ^ 2 * |t|) =
      ((T + Y) / (X + Y)) ^ 2 * (T / ((T + Y) * |t|)) := by
    field_simp [hTY.ne', hXY.ne', ht.ne']
  rw [hDiag] at hLower
  simp only [W, div_self hdt.ne', one_pow, one_mul] at hLower
  rw [hOff] at hUpper
  apply o2D2_outgoingRatio_of_weight (div_nonneg hdt.le hdu.le)
    (div_nonneg hTY.le hXY.le) (div_pos hT (mul_pos hTY ht)) hL hH hLower
  simpa only [W, mul_assoc] using hUpper

/-- Graph node O2-D2 (RR-O2 §8.2 and RR-64-B §4.2): positivity
of the diagonal weight and of the perturbed radius forces positivity
of the actual outgoing derivative. Positivity of the lapse comes
from the solution contract. -/
theorem o2D2_outgoingPositive_from_diagonal {Λ : ℝ} {De : Set (ℝ × ℝ)}
    {Ω2e re φe : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hsol : IsDoubleNullSolution 3 Λ De Ω2e re φe)
    (hp : p ∈ De) (hr : 0 < re p)
    (hW : 0 <
      (partialV De re p / partialV De re p) ^ 2 *
        (|Λ| * Model2.renormLapse De Ω2e re p * re p)) :
    0 < partialV De re p := by
  have hΩ := hsol.2.2.2.2.2.1 p hp
  by_contra! hd
  have hγ : Model2.renormLapse De Ω2e re p ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos hΩ.le hd
  have hW' := mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg (partialV De re p / partialV De re p))
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg Λ) hγ) hr.le)
  exact hW.not_ge hW'

/-- Graph node O2-D2 (RR-O2 §8.2): the two radius errors in II-f
preserve the strict background radius and ingoing derivative signs
after choosing the smallness bound independently of the segment point.
The diagonal weight then supplies the outgoing derivative sign. -/
theorem o2D2_perturbedSigns_from_radiusErrors
    {Λ s q θ ε L B H : ℝ} {D De : Set (ℝ × ℝ)}
    {r Ω2e re φe : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hsol : IsDoubleNullSolution 3 Λ De Ω2e re φe) (hp : p ∈ De)
    (hs : 0 < s) (hs1 : s ≤ 1) (hqθ : 0 ≤ q + 1 - θ) (hθ : θ ≤ 2)
    (hε : 0 ≤ ε) (hL : 0 < L) (hB : 0 < B) (hH : 0 ≤ H)
    (hsmall : H * ε ≤ min (L / 2) (B / 2))
    (hr : L * s ≤ r p) (hru : partialU D r p ≤ -B)
    (hδr : |re p - r p| ≤ H * ε * s ^ (q + 2 - θ))
    (hδru : |partialU De re p - partialU D r p| ≤ H * ε * s ^ (2 - θ))
    (hW : 0 <
      (partialV De re p / partialV De re p) ^ 2 *
        (|Λ| * Model2.renormLapse De Ω2e re p * re p)) :
    (L / 2) * s ≤ re p ∧ 0 < partialV De re p ∧ partialU De re p ≤ -B / 2 := by
  have hRpow : s ^ (q + 2 - θ) ≤ s := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      hs hs1 (show 1 ≤ q + 2 - θ by linarith)
  have hUpow : s ^ (2 - θ) ≤ 1 := Real.rpow_le_one hs.le hs1 (sub_nonneg.mpr hθ)
  have hRerr : |re p - r p| ≤ (L / 2) * s :=
    hδr.trans ((mul_le_mul_of_nonneg_left hRpow (mul_nonneg hH hε)).trans
      (mul_le_mul_of_nonneg_right (hsmall.trans (min_le_left _ _)) hs.le))
  have hUerr : |partialU De re p - partialU D r p| ≤ B / 2 :=
    hδru.trans ((mul_le_of_le_one_right (mul_nonneg hH hε) hUpow).trans
      (hsmall.trans (min_le_right _ _)))
  have hre : (L / 2) * s ≤ re p := by
    have hh := (abs_le.mp hRerr).1
    linarith
  have hUe : partialU De re p ≤ -B / 2 := by
    have hh := (abs_le.mp hUerr).2
    linarith
  exact ⟨hre, o2D2_outgoingPositive_from_diagonal hsol hp
    ((by positivity : 0 < (L / 2) * s).trans_le hre) hW, hUe⟩

end CriticalCollapse.O2Chain
