module

public import CriticalCollapse.Proofs.Ode4.BN08JetTransport
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section

namespace CriticalCollapse.Ode4

open Set

/-- Graph node BN-08 (BRANCH-NEGATIVE L278-L281): the transverse Raychaudhuri
equation, in log-lapse variables, determines the second radius jet from lower jets. -/
theorem bn08_radius_constraint
    {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 3 ≤ k) :
    EqOn (partialV D (partialV D r))
      (fun p => partialV D (fun q => Real.log (Ω2 q)) p * partialV D r p -
        r p * (partialV D φ p) ^ 2) D := by
  obtain ⟨_, hD, hΩc, hrc, _, hpos, heqs⟩ := hsol
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hΩc.of_le (by exact_mod_cast (show 1 ≤ k by omega))
  have hr2 : ContDiffOn ℝ 2 r D := hrc.of_le (by exact_mod_cast (show 2 ≤ k + 1 by omega))
  intro p hp
  have hne := (hpos p hp).ne'
  have dΩ := hΩ1.differentiableOn (by norm_num) p hp
  have hinv := (hasFDerivAt_inv hne).comp_hasFDerivWithinAt p dΩ.hasFDerivWithinAt
  simp only [Function.comp_def] at hinv
  have hInv : partialV D (fun q => (Ω2 q)⁻¹) p =
      -((Ω2 p)⁻¹ ^ 2) * partialV D Ω2 p := by
    rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt hinv (hD p hp)]
    simp [partialV, ContinuousLinearMap.comp_apply, inv_pow]
    ring
  have hlog := GT03.partialV_log (hD p hp) dΩ hne
  have hRay := (heqs p hp).2.2.2.2
  rw [DoubleNull.partialV_mul (hD p hp) hinv.differentiableWithinAt
    (DoubleNull.differentiableWithinAt_partialV hr2 hD hp), hInv] at hRay
  have hmul : (Ω2 p)⁻¹ * (partialV D (partialV D r) p -
      partialV D (fun q => Real.log (Ω2 q)) p * partialV D r p +
      r p * (partialV D φ p) ^ 2) = 0 := by
    rw [hlog]
    linear_combination hRay
  have hz := (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hne)
  linarith

/-- Graph node BN-08 (BRANCH-NEGATIVE L278-L281): the transverse radius jets
through order four are fixed by the radius first jet and the scalar/log-lapse jets through
order three. These identities are derived by differentiating the frozen constraint twice. -/
theorem bn08_radius_recursion
    {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 3 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let V := partialV D
    let ω := fun q => Real.log (Ω2 q)
    V (V r) p = V ω p * V r p - r p * (V φ p) ^ 2 ∧
    V (V (V r)) p = V (V ω) p * V r p + V ω p * V (V r) p -
      V r p * (V φ p) ^ 2 - 2 * r p * V φ p * V (V φ) p ∧
    V (V (V (V r))) p = V (V (V ω)) p * V r p +
      2 * V (V ω) p * V (V r) p + V ω p * V (V (V r)) p -
      V (V r) p * (V φ p) ^ 2 - 4 * V r p * V φ p * V (V φ) p -
      2 * r p * (V (V φ) p) ^ 2 - 2 * r p * V φ p * V (V (V φ)) p := by
  have hD := hsol.2.1
  have hr4 : ContDiffOn ℝ 4 r D := hsol.2.2.2.1.of_le
    (by exact_mod_cast (show 4 ≤ k + 1 by omega))
  have hΩ3 : ContDiffOn ℝ 3 Ω2 D := hsol.2.2.1.of_le (by exact_mod_cast hk)
  have hφ3 : ContDiffOn ℝ 3 φ D := hsol.2.2.2.2.1.of_le (by exact_mod_cast hk)
  have hω3 := hΩ3.log (fun q hq => (hsol.2.2.2.2.2.1 q hq).ne')
  let Q := partialV D φ
  let B := partialV D r
  let W := partialV D (fun q => Real.log (Ω2 q))
  have hQ : ContDiffOn ℝ 2 Q D := DoubleNull.contDiffOn_partialV (n := 2) hφ3 hD
  have hB : ContDiffOn ℝ 2 B D :=
    DoubleNull.contDiffOn_partialV (n := 2) (hr4.of_le (by norm_num)) hD
  have hW : ContDiffOn ℝ 2 W D := DoubleNull.contDiffOn_partialV (n := 2) hω3 hD
  have hr2 : ContDiffOn ℝ 2 r D := hr4.of_le (by norm_num)
  have hR2 : ContDiffOn ℝ 2 (partialV D (partialV D r)) D :=
    DoubleNull.contDiffOn_partialV (n := 2) (DoubleNull.contDiffOn_partialV (n := 3) hr4 hD) hD
  have hbase := bn08_radius_constraint hsol hk
  have heq : EqOn (fun q => partialV D (partialV D r) q + r q * (Q q * Q q))
      (fun q => W q * B q) D := by
    intro q hq
    have h := hbase hq
    change partialV D (partialV D r) q = W q * B q - r q * (Q q) ^ 2 at h
    nlinarith only [h]
  have e1 := jetPartial_congr heq hp (0, 1)
  have e2 := jetPartial_congr (fun q hq => jetPartial_congr heq hq (0, 1)) hp (0, 1)
  rw [jetPartial_add (f := partialV D (partialV D r))
      (g := fun q => r q * (Q q * Q q)) (hD p hp)
      (hR2.differentiableOn (by norm_num) p hp)
      ((hr2.mul (hQ.mul hQ)).differentiableOn (by norm_num) p hp) (0, 1),
    jetPartial_mul (hD p hp) (hr2.differentiableOn (by norm_num) p hp)
      ((hQ.mul hQ).differentiableOn (by norm_num) p hp) (0, 1),
    jetPartial_mul (hD p hp) (hQ.differentiableOn (by norm_num) p hp)
      (hQ.differentiableOn (by norm_num) p hp) (0, 1),
    jetPartial_mul (hD p hp) (hW.differentiableOn (by norm_num) p hp)
      (hB.differentiableOn (by norm_num) p hp) (0, 1)] at e1
  rw [jetPartial_second_add hR2 (hr2.mul (hQ.mul hQ)) hD hp (0, 1) (0, 1),
    jetPartial_second_mul hr2 (hQ.mul hQ) hD hp (0, 1) (0, 1),
    jetPartial_second_mul hQ hQ hD hp (0, 1) (0, 1),
    jetPartial_mul (hD p hp) (hQ.differentiableOn (by norm_num) p hp)
      (hQ.differentiableOn (by norm_num) p hp) (0, 1),
    jetPartial_second_mul hW hB hD hp (0, 1) (0, 1)] at e2
  have hV : jetPartial D (0, 1) = partialV D := rfl
  simp only [hV] at e1 e2
  dsimp only [Q, B, W] at e1 e2 ⊢
  refine ⟨hbase hp, ?_, ?_⟩
  · linear_combination e1
  · linear_combination e2

end CriticalCollapse.Ode4
