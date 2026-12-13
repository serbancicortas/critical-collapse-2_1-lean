module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.GGGou2.Identities

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set

/-- The scalar wave forcing, using derivatives within the rectangle. -/
noncomputable def phiForcing (Q : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(partialU Q r p * partialV Q φ p + partialV Q r p * partialU Q φ p) / (2 * r p)

/-- The logarithmic lapse forcing in, with `Ω2 = exp ω`. -/
noncomputable def omegaForcing (Λ : ℝ) (Q : Set (ℝ × ℝ))
    (Ω2 φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(partialU Q φ p * partialV Q φ p) + Λ / 2 * Ω2 p

/-- The area-radius forcing in, with `Ω2 = exp ω`. -/
noncomputable def radiusForcing (Λ : ℝ) (Ω2 r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Λ / 2 * Ω2 p * r p

/-- Graph node CTX-HOL: the frozen solution
predicate supplies exactly the logarithmic lapse regularity and forcing regularities
needed to commute and integrate the pure derivatives at both levels. -/
theorem ctxHol_forcing_regular {Λ : ℝ} {Q : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ Q Ω2 r φ) (hr : ∀ p ∈ Q, 0 < r p) :
    ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) Q ∧
    ContDiffOn ℝ 1 (phiForcing Q r φ) Q ∧
    ContDiffOn ℝ 1 (omegaForcing Λ Q Ω2 φ) Q ∧
    ContDiffOn ℝ 2 (radiusForcing Λ Ω2 r) Q := by
  obtain ⟨_, hQ, hΩ, hrC, hφ, hΩpos, _⟩ := hsol
  have hr2 : ContDiffOn ℝ 2 r Q := hrC.of_le (by norm_num)
  have hru := Calc.contDiffOn_partialU hQ (n := 1) hr2
  have hrv := Calc.contDiffOn_partialV hQ (n := 1) hr2
  have hφu := Calc.contDiffOn_partialU hQ (n := 1) hφ
  have hφv := Calc.contDiffOn_partialV hQ (n := 1) hφ
  refine ⟨hΩ.log (fun p hp => (hΩpos p hp).ne'), ?_, ?_, ?_⟩
  · exact ((hru.mul hφv).add (hrv.mul hφu)).neg.div
      (contDiffOn_const.mul (hr2.of_le (by norm_num))) (fun p hp => by
        exact mul_ne_zero (by norm_num) (hr p hp).ne')
  · exact (hφu.mul hφv).neg.add (contDiffOn_const.mul (hΩ.of_le (by norm_num)))
  · exact (contDiffOn_const.mul hΩ).mul hr2

/-- Graph node CTX-HOL: the three mixed wave equations
in forcing form are consequences of the frozen solution predicate and positive radius. -/
theorem ctxHol_mixed_equations {Λ : ℝ} {Q : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ Q Ω2 r φ) (hr : ∀ p ∈ Q, 0 < r p) :
    EqOn (partialU Q (partialV Q φ)) (phiForcing Q r φ) Q ∧
    EqOn (partialU Q (partialV Q (fun p => Real.log (Ω2 p))))
      (omegaForcing Λ Q Ω2 φ) Q ∧
    EqOn (partialU Q (partialV Q r)) (radiusForcing Λ Ω2 r) Q := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have h := (hsol.2.2.2.2.2.2 p hp).1
    unfold phiForcing
    apply (eq_div_iff (mul_ne_zero (by norm_num) (hr p hp).ne')).mpr
    nlinarith only [h]
  · intro p hp
    have h := (hsol.2.2.2.2.2.2 p hp).2.2.1
    unfold omegaForcing
    linarith
  · intro p hp
    have h := (hsol.2.2.2.2.2.2 p hp).2.1
    unfold radiusForcing
    linarith

/-- Graph node CTX-HOL: the pure-`u` transport
identity follows from the mixed equation, using asymmetric Schwarz at the top order.
No regularity above the displayed `C^(n+1)` and `C^n` is assumed. -/
theorem ctxHol_wave_transportU {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    {n : ℕ} {f H : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hf2 : ContDiffOn ℝ 2 f (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hH : ContDiffOn ℝ n H (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (heq : EqOn (partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
      (partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f)) H (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)) :
    ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      ((partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))^[n + 1] f) p =
        iteratedDerivWithin (n + 1) (fun u => f (u, v₀)) (uIcc u₀ u₁) p.1 +
          ∫ t in v₀..p.2, ((partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))^[n] H) (p.1, t) := by
  have hcv : Convex ℝ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :=
    (convex_uIcc u₀ u₁).prod (convex_uIcc v₀ v₁)
  have hint := GGGou2.rectangle_interior_nonempty hu hv
  have hQ := uniqueDiffOn_convex hcv hint
  apply GGGou2.volterraU_identity hu hv n hf hH
  intro p hp
  have hd := Calc.hasDerivWithinAt_slice_partialV hp.1
    ((Calc.contDiffOn_partialU hQ (n := 1) hf2).differentiableOn one_ne_zero p hp)
  rw [Calc.partialV_partialU_comm hQ (by
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure) hf2 hp, heq hp] at hd
  exact hd

/-- Graph node CTX-HOL: the symmetric pure-`v`
transport identity, with the left-edge term an actual within-edge derivative. -/
theorem ctxHol_wave_transportV {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    {n : ℕ} {f H : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hf2 : ContDiffOn ℝ 2 f (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hH : ContDiffOn ℝ n H (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (heq : EqOn (partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
      (partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f)) H (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)) :
    ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      ((partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))^[n + 1] f) p =
        iteratedDerivWithin (n + 1) (fun v => f (u₀, v)) (uIcc v₀ v₁) p.2 +
          ∫ s in u₀..p.1, ((partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))^[n] H) (s, p.2) := by
  have hQ := uniqueDiffOn_convex ((convex_uIcc u₀ u₁).prod (convex_uIcc v₀ v₁))
    (GGGou2.rectangle_interior_nonempty hu hv)
  apply GGGou2.volterraV_identity hu hv n hf hH
  intro p hp
  have hd := Calc.hasDerivWithinAt_slice_partialU hp.2
    ((Calc.contDiffOn_partialV hQ (n := 1) hf2).differentiableOn one_ne_zero p hp)
  rw [heq hp] at hd
  exact hd

/-- Graph node CTX-HOL: both characteristic
transport identities for the phi field, through every source derivative order.
Only the node's classical solution and positive-radius assumptions are used. -/
theorem ctxHol_phi_transports {Λ u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω2 r φ)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < r p) (n : ℕ) (hn : n ≤ 1) :
    let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
    (∀ p ∈ Q, ((partialU Q)^[n + 1] φ) p =
      iteratedDerivWithin (n + 1) (fun u => (φ) (u, v₀)) (uIcc u₀ u₁) p.1 +
        ∫ t in v₀..p.2, ((partialU Q)^[n] (phiForcing Q r φ)) (p.1, t)) ∧
    (∀ p ∈ Q, ((partialV Q)^[n + 1] φ) p =
      iteratedDerivWithin (n + 1) (fun v => (φ) (u₀, v)) (uIcc v₀ v₁) p.2 +
        ∫ s in u₀..p.1, ((partialV Q)^[n] (phiForcing Q r φ)) (s, p.2)) := by
  dsimp only
  have hreg := ctxHol_forcing_regular hsol hr
  have heq := ctxHol_mixed_equations hsol hr
  have hf : ContDiffOn ℝ (n + 1 : ℕ) φ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :=
    hsol.2.2.2.2.1.of_le (by norm_cast; omega)
  have hH : ContDiffOn ℝ n (phiForcing (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) r φ)
      (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := hreg.2.1.of_le (by exact_mod_cast hn)
  exact ⟨ctxHol_wave_transportU hu hv hf hsol.2.2.2.2.1 hH heq.1,
    ctxHol_wave_transportV hu hv hf hsol.2.2.2.2.1 hH heq.1⟩

/-- Graph node CTX-HOL: both characteristic
transport identities for the omega field, through every source derivative order.
Only the node's classical solution and positive-radius assumptions are used. -/
theorem ctxHol_omega_transports {Λ u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω2 r φ)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < r p) (n : ℕ) (hn : n ≤ 1) :
    let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
    (∀ p ∈ Q, ((partialU Q)^[n + 1] (fun p => Real.log (Ω2 p))) p =
      iteratedDerivWithin (n + 1) (fun u => ((fun p => Real.log (Ω2 p))) (u, v₀)) (uIcc u₀ u₁) p.1 +
        ∫ t in v₀..p.2, ((partialU Q)^[n] (omegaForcing Λ Q Ω2 φ)) (p.1, t)) ∧
    (∀ p ∈ Q, ((partialV Q)^[n + 1] (fun p => Real.log (Ω2 p))) p =
      iteratedDerivWithin (n + 1) (fun v => ((fun p => Real.log (Ω2 p))) (u₀, v)) (uIcc v₀ v₁) p.2 +
        ∫ s in u₀..p.1, ((partialV Q)^[n] (omegaForcing Λ Q Ω2 φ)) (s, p.2)) := by
  dsimp only
  have hreg := ctxHol_forcing_regular hsol hr
  have heq := ctxHol_mixed_equations hsol hr
  have hf : ContDiffOn ℝ (n + 1 : ℕ) (fun p => Real.log (Ω2 p)) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :=
    hreg.1.of_le (by norm_cast; omega)
  have hH : ContDiffOn ℝ n (omegaForcing Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω2 φ)
      (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := hreg.2.2.1.of_le (by exact_mod_cast hn)
  exact ⟨ctxHol_wave_transportU hu hv hf hreg.1 hH heq.2.1,
    ctxHol_wave_transportV hu hv hf hreg.1 hH heq.2.1⟩

/-- Graph node CTX-HOL: both characteristic
transport identities for the radius field, through every source derivative order.
Only the node's classical solution and positive-radius assumptions are used. -/
theorem ctxHol_radius_transports {Λ u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω2 r φ)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < r p) (n : ℕ) (hn : n ≤ 2) :
    let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
    (∀ p ∈ Q, ((partialU Q)^[n + 1] r) p =
      iteratedDerivWithin (n + 1) (fun u => (r) (u, v₀)) (uIcc u₀ u₁) p.1 +
        ∫ t in v₀..p.2, ((partialU Q)^[n] (radiusForcing Λ Ω2 r)) (p.1, t)) ∧
    (∀ p ∈ Q, ((partialV Q)^[n + 1] r) p =
      iteratedDerivWithin (n + 1) (fun v => (r) (u₀, v)) (uIcc v₀ v₁) p.2 +
        ∫ s in u₀..p.1, ((partialV Q)^[n] (radiusForcing Λ Ω2 r)) (s, p.2)) := by
  dsimp only
  have hreg := ctxHol_forcing_regular hsol hr
  have heq := ctxHol_mixed_equations hsol hr
  have hf : ContDiffOn ℝ (n + 1 : ℕ) r (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :=
    hsol.2.2.2.1.of_le (by norm_cast; omega)
  have hH : ContDiffOn ℝ n (radiusForcing Λ Ω2 r)
      (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := hreg.2.2.2.of_le (by exact_mod_cast hn)
  exact ⟨ctxHol_wave_transportU hu hv hf (hsol.2.2.2.1.of_le (by norm_num)) hH heq.2.2,
    ctxHol_wave_transportV hu hv hf (hsol.2.2.2.1.of_le (by norm_num)) hH heq.2.2⟩

end CriticalCollapse.CtxHol
