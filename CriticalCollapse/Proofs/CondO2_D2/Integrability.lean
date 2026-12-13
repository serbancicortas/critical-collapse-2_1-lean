module

public import CriticalCollapse.Proofs.CondO2_D2.Transport

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set MeasureTheory O2Chain

set_option autoImplicit false

/-- Restrict the original fields and transport expressions to an outgoing ray.
Only the points of the ray need positive radius and outgoing derivative. -/
theorem rayContinuous {a b v Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hseg : ∀ t ∈ Icc a b, (t, v) ∈ D ∧ 0 < r (t, v) ∧ 0 < partialV D r (t, v)) :
    let p := fun t : ℝ => (t, v)
    ContinuousOn (r ∘ p) (Icc a b) ∧
    ContinuousOn (partialV D r ∘ p) (Icc a b) ∧
    ContinuousOn (fun t => partialU D r (p t) / (2 * r (p t))) (Icc a b) ∧
    ContinuousOn (Model2.renormLapse D Ω r ∘ p) (Icc a b) ∧
    ContinuousOn (bondiRadial D r (bondiRadial D r φ) ∘ p) (Icc a b) ∧
    ContinuousOn (bondiSecondSource Λ D Ω r φ ∘ p) (Icc a b) := by
  intro p
  have hp : ContinuousOn p (Icc a b) := by dsimp [p]; fun_prop
  have hm : MapsTo p (Icc a b) D := fun t ht => (hseg t ht).1
  obtain ⟨O, hO, hsub, hpos⟩ := positivePatch hSol (S := p '' Icc a b)
    (by rintro _ ⟨t, ht, rfl⟩; exact hm ht)
    (by rintro _ ⟨t, ht, rfl⟩; exact (hseg t ht).2)
  have hmO : MapsTo p (Icc a b) (D ∩ O) := fun t ht => hsub ⟨t, ht, rfl⟩
  have hR2 : ContDiffOn ℝ 2 r D := hSol.2.2.2.1.of_le (by norm_num)
  have hr := hR2.continuousOn.comp hp hm
  have hv := (DoubleNull.contDiffOn_partialV (n := 1) hR2 hSol.2.1).continuousOn.comp hp hm
  have hu := (DoubleNull.contDiffOn_partialU (n := 1) hR2 hSol.2.1).continuousOn.comp hp hm
  have hΩ := hSol.2.2.1.continuousOn.comp hp hm
  obtain ⟨hΘ, _, hF⟩ := o2D2_transportRegularity_local hSol hO
    (fun q hq => (hpos q hq).1.ne') (fun q hq => (hpos q hq).2.ne')
  exact ⟨hr, hv,
    hu.div (hr.const_mul 2) (fun t ht => mul_ne_zero (by norm_num) (hseg t ht).2.1.ne'),
    hΩ.div hv (fun t ht => (hseg t ht).2.2.ne'),
    hΘ.continuousOn.comp hp hmO, hF.comp hp hmO⟩

/-- The three signed terms in the split Duhamel formula are continuous
on the integration interval in their original domains. -/
theorem rayForcingContinuous
    {a b v Λ ε : ℝ} {D De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSole : IsDoubleNullSolution 3 Λ De Ωe re φe)
    (hseg : ∀ t ∈ Icc a b, (t, v) ∈ D ∧ 0 < r (t, v) ∧ 0 < partialV D r (t, v))
    (hsege : ∀ t ∈ Icc a b, (t, v) ∈ De ∧ 0 < re (t, v) ∧ 0 < partialV De re (t, v)) :
    let p := fun t : ℝ => (t, v)
    let K := fun t => Real.sqrt (re (p t) / re (p a)) *
      (partialV De re (p t) / partialV De re (p a)) ^ 2
    let F := fun t => bondiSecondSource Λ De Ωe re φe (p t) -
      (1 - ε) * bondiSecondSource Λ D Ω r φ (p t)
    let Θ := bondiRadial D r (bondiRadial D r φ) ∘ p
    let γ := Model2.renormLapse D Ω r ∘ p
    let γe := Model2.renormLapse De Ωe re ∘ p
    let A := fun t => (1 - ε) * Λ * γ t * r (p t) * (γe t / γ t - 1) * Θ t
    let M := fun t => partialU De re (p t) / (2 * re (p t)) - partialU D r (p t) / (2 * r (p t))
    let J := fun t => (1 - ε) * Λ * γe t * (re (p t) - r (p t)) * Θ t
    ContinuousOn K (Icc a b) ∧ ContinuousOn F (Icc a b) ∧
    ContinuousOn A (Icc a b) ∧ ContinuousOn (fun t => M t * Θ t) (Icc a b) ∧
    ContinuousOn J (Icc a b) := by
  intro p K F Θ γ γe A M J
  obtain ⟨hr, _, hu, hg, hΘ, hf⟩ := rayContinuous hSol hseg
  obtain ⟨hre, hve, hue, hge, _, hfe⟩ := rayContinuous hSole hsege
  have hg₀ (t : ℝ) (ht : t ∈ Icc a b) : γ t ≠ 0 :=
    (div_pos (hSol.2.2.2.2.2.1 _ (hseg t ht).1) (hseg t ht).2.2).ne'
  exact ⟨(hre.div_const _).sqrt.mul ((hve.div_const _).pow 2),
    hfe.sub (hf.const_mul _),
    (((hg.const_mul _).mul hr).mul ((hge.div hg hg₀).sub continuousOn_const)).mul hΘ,
    (hue.sub hu).mul hΘ, ((hge.const_mul _).mul (hre.sub hr)).mul hΘ⟩

end CriticalCollapse.Cond.O2D2
