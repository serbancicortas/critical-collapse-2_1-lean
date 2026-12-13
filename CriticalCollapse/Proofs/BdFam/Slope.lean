module

public import CriticalCollapse.Proofs.BdFam.EndpointBounds
public import CriticalCollapse.Proofs.BdFam.EndpointIdentities

@[expose] public section

namespace CriticalCollapse.BdFam

open Set Gt36 BdBondi

/-- Graph node BD-SLOPE, direct background radial-null slope
(P65-BONDI-DIFFS section 2.2, Step 4): the quotient formula gives U^(-8)
from the primitive first/mixed-second scalar and radius bounds. -/
theorem background_null_slope {D : Set (ℝ × ℝ)}
    {Omega2 r phi : ℝ × ℝ → ℝ} {Lambda U M : ℝ} {p : ℝ × ℝ}
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hp : p ∈ D) (hU : 0 < U) (hU1 : U ≤ 1)
    (hiv : |(partialV D r p)⁻¹| ≤ M * U ^ (-3 : ℝ))
    (hr2 : |partialV D (partialV D r) p| ≤ M * U ^ (0 : ℝ))
    (hp1 : |partialV D (partialU D phi) p| ≤ M * U ^ (-3 / 2 : ℝ))
    (hp2 : |partialV D (partialV D (partialU D phi)) p| ≤ M * U ^ (-3 / 2 : ℝ))
    (hv : partialV D r p ≠ 0) :
    |partialV D (radial D r (partialU D phi)) p| ≤ (M ^ 2 + M ^ 4) * U ^ (-8 : ℝ) := by
  have hD := hsol.2.1
  have hr : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hphi : ContDiffOn ℝ 3 phi D := hsol.2.2.2.2.1
  have hpu : ContDiffOn ℝ 2 (partialU D phi) D := Calc.contDiffOn_partialU hD hphi
  have he : partialV D (radial D r (partialU D phi)) p =
      partialV D (partialV D (partialU D phi)) p * (partialV D r p)⁻¹ -
      partialV D (partialU D phi) p * partialV D (partialV D r) p * (partialV D r p)⁻¹ ^ 2 := by
    unfold radial
    rw [outgoing_div (hD p hp)
      (DoubleNull.differentiableWithinAt_partialV hpu hD hp)
      (DoubleNull.differentiableWithinAt_partialV hr hD hp) hv]
    field_simp
  have ht1 : |partialV D (partialV D (partialU D phi)) p * (partialV D r p)⁻¹| ≤
      M ^ 2 * U ^ (-9 / 2 : ℝ) := by
    convert weighted_mul hU hp2 hiv using 1 <;> ring_nf
  have ht2 : |partialV D (partialU D phi) p * partialV D (partialV D r) p *
      (partialV D r p)⁻¹ ^ 2| ≤ M ^ 4 * U ^ (-15 / 2 : ℝ) := by
    convert weighted_mul hU (weighted_mul hU hp1 hr2) (weighted_pow hU hiv 2) using 1 <;> ring_nf
  have ht1' : |partialV D (partialV D (partialU D phi)) p * (partialV D r p)⁻¹| ≤
      M ^ 2 * U ^ (-8 : ℝ) := ht1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num)) (sq_nonneg M))
  have ht2' : |partialV D (partialU D phi) p * partialV D (partialV D r) p *
      (partialV D r p)⁻¹ ^ 2| ≤ M ^ 4 * U ^ (-8 : ℝ) := ht2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num)) (by positivity))
  rw [he]
  exact weighted_sub ht1' ht2'

/-- Graph node BD-SLOPE (BDFAM-CLOSE sections 2.2 and 2.6): S2-K20
supplies only its stated U^(-12) family bound; S2-SLOPE-E supplies the
epsilon U^(-8) radial-null row. The background U^(-8) row is proved here
from the named primitive background rows, rather than assumed in S2-K20.
The index j can include epsilon and the initial cone, so C6 is uniform. -/
theorem bdSlope_source_of_inputs {J : Type*} {S : J → Set (ℝ × ℝ)}
    {D De : J → Set (ℝ × ℝ)}
    {Omega2 r phi Omega2e re phie : J → ℝ × ℝ → ℝ}
    {T : J → ℝ × ℝ → ℝ × ℝ} {Lambda M : ℝ}
    (hsol : ∀ j, IsDoubleNullSolution 3 Lambda (D j) (Omega2 j) (r j) (phi j))
    (hDomain : ∀ j p, p ∈ S j → p ∈ D j)
    (hU : ∀ j p, p ∈ S j → 0 < |p.1| ∧ |p.1| ≤ 1)
    (hv : ∀ j p, p ∈ S j → partialV (D j) (r j) p ≠ 0)
    (hBackgroundC0 : ∀ j p, p ∈ S j →
      |(partialV (D j) (r j) p)⁻¹| ≤ M * |p.1| ^ (-3 : ℝ))
    (hBackgroundRadiusSecond : ∀ j p, p ∈ S j →
      |partialV (D j) (partialV (D j) (r j)) p| ≤ M * |p.1| ^ (0 : ℝ))
    (hBackgroundFirstDerivative : ∀ j p, p ∈ S j →
      |partialV (D j) (partialU (D j) (phi j)) p| ≤ M * |p.1| ^ (-3 / 2 : ℝ))
    (hBackgroundScalarSecond : ∀ j p, p ∈ S j →
      |partialV (D j) (partialV (D j) (partialU (D j) (phi j))) p| ≤ M * |p.1| ^ (-3 / 2 : ℝ))
    (hS2K20 : ∃ C12 : ℝ, 0 < C12 ∧ ∀ j p, p ∈ S j → ∀ q : KFamily,
      |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) (T j p)| +
      |partialV (D j) (q.value (D j) (Omega2 j) (r j) (phi j)) p| ≤ C12 * |p.1| ^ (-12 : ℝ))
    (hS2SlopeE : ∃ Ce8 : ℝ, 0 < Ce8 ∧ ∀ j p, p ∈ S j →
      |partialV (De j) (KFamily.value .radialNull (De j) (Omega2e j) (re j) (phie j)) (T j p)| ≤
        Ce8 * |p.1| ^ (-8 : ℝ)) :
    ∃ C6 : ℝ, 0 < C6 ∧ ∀ j p, p ∈ S j →
      (∀ q : KFamily,
        |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) (T j p)| +
        |partialV (D j) (q.value (D j) (Omega2 j) (r j) (phi j)) p| ≤ C6 * |p.1| ^ (-20 : ℝ)) ∧
      (∀ q : KFamily,
        |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) (T j p)| +
        |partialV (D j) (q.value (D j) (Omega2 j) (r j) (phi j)) p| ≤ C6 * |p.1| ^ (-100 : ℝ)) ∧
      |partialV (De j) (KFamily.value .radialNull (De j) (Omega2e j) (re j) (phie j)) (T j p)| +
      |partialV (D j) (KFamily.value .radialNull (D j) (Omega2 j) (r j) (phi j)) p| ≤ C6 * |p.1| ^ (-8 : ℝ) := by
  obtain ⟨C12, h12, hFam⟩ := hS2K20
  obtain ⟨Ce8, hCe, hE⟩ := hS2SlopeE
  let C6 := max C12 (Ce8 + (M ^ 2 + M ^ 4))
  have hC6 : 0 < C6 := h12.trans_le (le_max_left _ _)
  refine ⟨C6, hC6, fun j p hp => ⟨?_, ?_, ?_⟩⟩
  · intro q
    exact (hFam j p hp q).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (hU j p hp).1
        (hU j p hp).2 (by norm_num)) hC6.le))
  · intro q
    exact (hFam j p hp q).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (hU j p hp).1
        (hU j p hp).2 (by norm_num)) hC6.le))
  · have hB := background_null_slope (hsol j) (hDomain j p hp) (hU j p hp).1 (hU j p hp).2
      (hBackgroundC0 j p hp) (hBackgroundRadiusSecond j p hp) (hBackgroundFirstDerivative j p hp)
      (hBackgroundScalarSecond j p hp) (hv j p hp)
    change |partialV (D j) (KFamily.value .radialNull (D j) (Omega2 j) (r j) (phi j)) p| ≤ _ at hB
    calc
      _ ≤ Ce8 * |p.1| ^ (-8 : ℝ) + (M ^ 2 + M ^ 4) * |p.1| ^ (-8 : ℝ) :=
        add_le_add (hE j p hp) hB
      _ = (Ce8 + (M ^ 2 + M ^ 4)) * |p.1| ^ (-8 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end CriticalCollapse.BdFam
