module

public import CriticalCollapse.Proofs.Loc4b.D1Third
public import CriticalCollapse.Proofs.Loc4D2.NormBridge

@[expose] public section

namespace CriticalCollapse.Loc4D3

open Set Abel Loc4 Loc4b _root_.CriticalCollapse.Inv

/-- Graph node LOC4-D: the radial average respects
agreement on the triangle. -/
theorem avgI_congr_on {D : Set (ℝ × ℝ)} (hstar : RhoStar D) (a : ℕ)
    {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g D) : EqOn (avgI a f) (avgI a g) D := by
  intro p hp
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  dsimp only
  rw [hfg (hstar p hp s hs)]

/-- Graph node LOC4-D: one t derivative commutes with
D, under exactly the C¹ regularity needed for that derivative. -/
theorem loc4D_tCommute_one {t₀ δ : ℝ} (hδ : 0 < δ) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 H (sideTriangle t₀ δ)) :
    EqOn (partialV (sideTriangle t₀ δ) (sideD H))
      (sideD (partialV (sideTriangle t₀ δ) H)) (sideTriangle t₀ δ) := by
  let Δ := sideTriangle t₀ δ
  have hDD := d1Dom_sideTriangle t₀ hδ
  have hF := contDiffOn_charF hDD 1 hH
  have heq : EqOn (sideD H) (solW H) Δ := fun p hp => sideD_eq_solW hH.continuousOn hp
  have hVc : ContinuousOn (partialV Δ H) Δ :=
    (contDiffOn_dirD (e := (0, 1)) hDD.udiff hH).continuousOn
  have hchar : EqOn (partialV Δ (charF H)) (charF (partialV Δ H)) Δ :=
    fun p hp => pV_charF hDD hH hp
  intro p hp
  rw [partialV_congr heq hp]
  have hd := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := Δ)).mul
    (hasFDerivWithinAt_avgI hDD.compact hDD.convex hDD.rstar hDD.udiff 0 hF hp)
  have heval := (hd.const_mul (1 / 2)).fderivWithin (hDD.udiff p hp)
  change fderivWithin ℝ (solW H) Δ p (0, 1) = _
  change fderivWithin ℝ (solW H) Δ p = _ at heval
  rw [heval]
  have e1 : (ContinuousLinearMap.fst ℝ ℝ ℝ) ((0 : ℝ), 1) = 0 := rfl
  have e2 : (ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), 1) = 1 := rfl
  simp only [add_apply, smul_apply, smul_eq_mul, e1, e2,
    mul_zero, add_zero, zero_add, mul_one]
  rw [avgI_congr_on hDD.rstar 0 hchar hp]
  exact (sideD_eq_solW hVc hp).symm

/-- Graph node LOC4-D: every admissible iterated
t derivative commutes with D, using the frozen within-domain partials. -/
theorem loc4D_tCommute_iterate {t₀ δ : ℝ} (hδ : 0 < δ) (b : ℕ) :
    ∀ (n : ℕ) {H : ℝ × ℝ → ℝ},
      ContDiffOn ℝ (n + b : ℕ) H (sideTriangle t₀ δ) →
      EqOn ((partialV (sideTriangle t₀ δ))^[b] (sideD H))
        (sideD ((partialV (sideTriangle t₀ δ))^[b] H)) (sideTriangle t₀ δ) := by
  induction b with
  | zero => intro n H hH p hp; rfl
  | succ b ih =>
    intro n H hH
    have hH1 : ContDiffOn ℝ 1 H (sideTriangle t₀ δ) :=
      hH.of_le (by exact_mod_cast (show 1 ≤ n + (b + 1) by omega))
    have hHV : ContDiffOn ℝ (n + b : ℕ)
        (partialV (sideTriangle t₀ δ) H) (sideTriangle t₀ δ) :=
      contDiffOn_dirD (e := (0, 1)) (d1Dom_sideTriangle t₀ hδ).udiff
        (by simpa [Nat.add_assoc] using hH)
    have heq : EqOn ((partialV (sideTriangle t₀ δ))^[b]
        (partialV (sideTriangle t₀ δ) (sideD H)))
        ((partialV (sideTriangle t₀ δ))^[b] (sideD (partialV (sideTriangle t₀ δ) H)))
        (sideTriangle t₀ δ) :=
      iterate_dirD_congr (e := (0, 1)) b (loc4D_tCommute_one hδ hH1)
    intro p hp
    rw [Function.iterate_succ_apply, heq hp, ih n hHV hp, Function.iterate_succ_apply]

end CriticalCollapse.Loc4D3
