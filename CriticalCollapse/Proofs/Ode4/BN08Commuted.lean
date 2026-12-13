module

public import CriticalCollapse.Proofs.Ode4.BN08JetTransport

@[expose] public section

namespace CriticalCollapse.Ode4

open Set

/-- Graph node BN-08 (BRANCH-NEGATIVE L278-L281): the first two transverse
commutations of wave-phi, with the highest transverse scalar jet isolated linearly.
The PDE makes the mixed derivative C2 even when phi is only C3. -/
theorem bn08_phi_commuted
    {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 3 ≤ k)
    (hrpos : ∀ q ∈ D, 0 < r q) (hcl : D ⊆ closure (interior D))
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    let H := U (V r)
    2 * r p * V M p = -U r p * V (V φ) p - 3 * V r p * M p -
      H p * V φ p - V (V r) p * U φ p ∧
    2 * r p * V (V M) p = -U r p * V (V (V φ)) p -
      5 * V r p * V M p - 4 * V (V r) p * M p -
      2 * H p * V (V φ) p - V H p * V φ p - V (V (V r)) p * U φ p := by
  have hD := hsol.2.1
  rcases bn08_sources hsol hk hrpos with ⟨hφ, _, hr, hF, _, _, heφ, _, _⟩
  have hr3 : ContDiffOn ℝ 3 r D := hr.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  let U := partialU D
  let V := partialV D
  let A := U r
  let B := V r
  let P := U φ
  let Q := V φ
  let M := U Q
  let H := U (V r)
  have hA : ContDiffOn ℝ 2 A D := DoubleNull.contDiffOn_partialU (n := 2) hr3 hD
  have hB : ContDiffOn ℝ 2 B D := DoubleNull.contDiffOn_partialV (n := 2) hr3 hD
  have hP : ContDiffOn ℝ 2 P D := DoubleNull.contDiffOn_partialU (n := 2) hφ hD
  have hQ : ContDiffOn ℝ 2 Q D := DoubleNull.contDiffOn_partialV (n := 2) hφ hD
  have hM : ContDiffOn ℝ 2 M D := hF.congr (fun q hq => heφ hq)
  have hCP : EqOn (V P) M D := fun q hq =>
    (DoubleNull.partialU_partialV_comm (hφ.of_le (by norm_num)) hD hq (hcl hq)).symm
  have hCA : EqOn (V A) H D := fun q hq =>
    (DoubleNull.partialU_partialV_comm hr2 hD hq (hcl hq)).symm
  have hVP : V P p = M p := hCP hp
  have hVVP : V (V P) p = V M p := DoubleNull.partialV_congr hCP hp
  have hVA : V A p = H p := hCA hp
  have hVVA : V (V A) p = V H p := DoubleNull.partialV_congr hCA hp
  have heq : EqOn (fun q => 2 * (r q * M q))
      (fun q => -1 * (A q * Q q + B q * P q)) D := by
    intro q hq
    have h := (hsol.2.2.2.2.2.2 q hq).1
    change 2 * r q * M q = -(A q * Q q) - B q * P q at h
    linarith
  have e1 := jetPartial_congr heq hp (0, 1)
  have e2 := jetPartial_congr (fun q hq => jetPartial_congr heq hq (0, 1)) hp (0, 1)
  rw [jetPartial_const_mul (hD p hp) ((hr2.mul hM).differentiableOn (by norm_num) p hp) (0, 1) 2,
    jetPartial_const_mul (hD p hp) (((hA.mul hQ).add (hB.mul hP)).differentiableOn
      (by norm_num) p hp) (0, 1) (-1),
    jetPartial_add (f := fun q => A q * Q q) (g := fun q => B q * P q) (hD p hp)
      ((hA.mul hQ).differentiableOn (by norm_num) p hp)
      ((hB.mul hP).differentiableOn (by norm_num) p hp) (0, 1),
    jetPartial_mul (hD p hp) (hr2.differentiableOn (by norm_num) p hp)
      (hM.differentiableOn (by norm_num) p hp) (0, 1),
    jetPartial_mul (hD p hp) (hA.differentiableOn (by norm_num) p hp)
      (hQ.differentiableOn (by norm_num) p hp) (0, 1),
    jetPartial_mul (hD p hp) (hB.differentiableOn (by norm_num) p hp)
      (hP.differentiableOn (by norm_num) p hp) (0, 1)] at e1
  rw [jetPartial_second_const_mul ((hr2.mul hM).differentiableOn (by norm_num))
      ((contDiffOn_jetPartial (n := 1) (hr2.mul hM) hD (0, 1)).differentiableOn (by norm_num) p hp)
      hD hp (0, 1) 2,
    jetPartial_second_const_mul (((hA.mul hQ).add (hB.mul hP)).differentiableOn (by norm_num))
      ((contDiffOn_jetPartial (n := 1) ((hA.mul hQ).add (hB.mul hP)) hD (0, 1)).differentiableOn
        (by norm_num) p hp) hD hp (0, 1) (-1),
    jetPartial_second_add (hA.mul hQ) (hB.mul hP) hD hp (0, 1) (0, 1),
    jetPartial_second_mul hr2 hM hD hp (0, 1) (0, 1),
    jetPartial_second_mul hA hQ hD hp (0, 1) (0, 1),
    jetPartial_second_mul hB hP hD hp (0, 1) (0, 1)] at e2
  have e1' : 2 * (V r p * M p + r p * V M p) =
      -1 * ((V A p * Q p + A p * V Q p) + (V B p * P p + B p * V P p)) := e1
  have e2' : 2 * (V (V r) p * M p + V r p * V M p + V r p * V M p + r p * V (V M) p) =
      -1 * ((V (V A) p * Q p + V A p * V Q p + V A p * V Q p + A p * V (V Q) p) +
        (V (V B) p * P p + V B p * V P p + V B p * V P p + B p * V (V P) p)) := e2
  rw [hVA, hVP] at e1'
  rw [hVVA, hVA, hVVP, hVP] at e2'
  dsimp only [U, V, A, B, P, Q, M, H] at e1' e2' ⊢
  constructor
  · linear_combination e1'
  · linear_combination e2'

/-- Graph node BN-08 (BRANCH-NEGATIVE L278-L281): the first two transverse
commutations of wave-log-Omega2. The source at each order involves the scalar jet at
that order and lower transverse jets. -/
theorem bn08_log_commuted
    {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 3 ≤ k)
    (hcl : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    let U := partialU D
    let V := partialV D
    let G := U (V (fun q => Real.log (Ω2 q)))
    let M := U (V φ)
    2 * V G p = -2 * (U φ p * V (V φ) p + M p * V φ p) + Λ * V Ω2 p ∧
    2 * V (V G) p = -2 * (U φ p * V (V (V φ)) p +
      2 * M p * V (V φ) p + V M p * V φ p) + Λ * V (V Ω2) p := by
  have hD := hsol.2.1
  have hφ : ContDiffOn ℝ 3 φ D := hsol.2.2.2.2.1.of_le (by exact_mod_cast hk)
  have hΩ : ContDiffOn ℝ 2 Ω2 D := hsol.2.2.1.of_le
    (by exact_mod_cast (show 2 ≤ k by omega))
  let U := partialU D
  let V := partialV D
  let P := U φ
  let Q := V φ
  let M := U Q
  let G := U (V (fun q => Real.log (Ω2 q)))
  have hP : ContDiffOn ℝ 2 P D := DoubleNull.contDiffOn_partialU (n := 2) hφ hD
  have hQ : ContDiffOn ℝ 2 Q D := DoubleNull.contDiffOn_partialV (n := 2) hφ hD
  have hCP : EqOn (V P) M D := fun q hq =>
    (DoubleNull.partialU_partialV_comm (hφ.of_le (by norm_num)) hD hq (hcl hq)).symm
  have hVP : V P p = M p := hCP hp
  have hVVP : V (V P) p = V M p := DoubleNull.partialV_congr hCP hp
  have heq : EqOn G (fun q => -1 * (P q * Q q) + (Λ / 2) * Ω2 q) D := by
    intro q hq
    have h := (hsol.2.2.2.2.2.2 q hq).2.2.1
    change 2 * G q = -2 * P q * Q q + Λ * Ω2 q at h
    linarith
  have e1 := jetPartial_congr heq hp (0, 1)
  have e2 := jetPartial_congr (fun q hq => jetPartial_congr heq hq (0, 1)) hp (0, 1)
  rw [jetPartial_add (f := fun q => -1 * (P q * Q q)) (g := fun q => (Λ / 2) * Ω2 q)
      (hD p hp) ((contDiffOn_const.mul (hP.mul hQ)).differentiableOn (by norm_num) p hp)
      ((contDiffOn_const.mul hΩ).differentiableOn (by norm_num) p hp) (0, 1),
    jetPartial_const_mul (hD p hp) ((hP.mul hQ).differentiableOn (by norm_num) p hp) (0, 1) (-1),
    jetPartial_const_mul (hD p hp) (hΩ.differentiableOn (by norm_num) p hp) (0, 1) (Λ / 2),
    jetPartial_mul (hD p hp) (hP.differentiableOn (by norm_num) p hp)
      (hQ.differentiableOn (by norm_num) p hp) (0, 1)] at e1
  rw [jetPartial_second_add (contDiffOn_const.mul (hP.mul hQ)) (contDiffOn_const.mul hΩ) hD hp (0, 1) (0, 1),
    jetPartial_second_const_mul ((hP.mul hQ).differentiableOn (by norm_num))
      ((contDiffOn_jetPartial (n := 1) (hP.mul hQ) hD (0, 1)).differentiableOn (by norm_num) p hp)
      hD hp (0, 1) (-1),
    jetPartial_second_const_mul (hΩ.differentiableOn (by norm_num))
      ((contDiffOn_jetPartial (n := 1) hΩ hD (0, 1)).differentiableOn (by norm_num) p hp)
      hD hp (0, 1) (Λ / 2),
    jetPartial_second_mul hP hQ hD hp (0, 1) (0, 1)] at e2
  have e1' : V G p = -1 * (V P p * Q p + P p * V Q p) + (Λ / 2) * V Ω2 p := e1
  have e2' : V (V G) p = -1 * (V (V P) p * Q p +
      V P p * V Q p + V P p * V Q p + P p * V (V Q) p) + (Λ / 2) * V (V Ω2) p := e2
  rw [hVP] at e1'
  rw [hVVP, hVP] at e2'
  dsimp only [U, V, P, Q, M, G] at e1' e2' ⊢
  constructor
  · linear_combination 2 * e1'
  · linear_combination 2 * e2'

/-- Graph node BN-08 (BRANCH-NEGATIVE L278-L281): the transverse derivative of
the radius wave source depends only on the fields and first transverse jets. -/
theorem bn08_radius_source_derivative
    {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 3 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialU D (partialV D r)) p =
      (Λ / 2) * (partialV D Ω2 p * r p + Ω2 p * partialV D r p) := by
  have hD := hsol.2.1
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hsol.2.2.1.of_le
    (by exact_mod_cast (show 1 ≤ k by omega))
  have hr1 : ContDiffOn ℝ 1 r D := hsol.2.2.2.1.of_le
    (by exact_mod_cast (show 1 ≤ k + 1 by omega))
  have heq : EqOn (partialU D (partialV D r)) (fun q => (Λ / 2) * (Ω2 q * r q)) D := by
    intro q hq
    have h := (hsol.2.2.2.2.2.2 q hq).2.1
    linarith
  have h := jetPartial_congr heq hp (0, 1)
  rw [jetPartial_const_mul (hD p hp) ((hΩ1.mul hr1).differentiableOn (by norm_num) p hp)
    (0, 1) (Λ / 2), jetPartial_mul (hD p hp) (hΩ1.differentiableOn (by norm_num) p hp)
    (hr1.differentiableOn (by norm_num) p hp) (0, 1)] at h
  exact h

end CriticalCollapse.Ode4
