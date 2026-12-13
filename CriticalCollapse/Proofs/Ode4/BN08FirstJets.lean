module

public import CriticalCollapse.Proofs.Ode4.BN08JetTransport
public import CriticalCollapse.Proofs.Ode2.BN08Transport
public import CriticalCollapse.Proofs.Calc.Paste
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section

namespace CriticalCollapse.Ode4

open Set

/-- Minimal unfrozen one-side carrier for BN-08 (BRANCH-NEGATIVE L270-L275):
a C3 solution, with C4 radius, on a product of intervals with positive radius. -/
structure NullStrip (Λ : ℝ) (I J : Set ℝ) where
  Ω2 : ℝ × ℝ → ℝ
  r : ℝ × ℝ → ℝ
  φ : ℝ × ℝ → ℝ
  solution : IsDoubleNullSolution 3 Λ (I ×ˢ J) Ω2 r φ
  radius_pos : ∀ p ∈ I ×ˢ J, 0 < r p

/-- Graph node BN-08 (BRANCH-NEGATIVE L278-L281): scalar adapter for the landed
linear-system uniqueness theorem. -/
theorem bn08_scalar_linear_unique {a b τ : ℝ} {α β y z : ℝ → ℝ}
    (hα : ContinuousOn α (Icc a b)) (hτ : τ ∈ Icc a b)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (α t * y t + β t) (Icc a b) t)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (α t * z t + β t) (Icc a b) t)
    (hinit : y τ = z τ) : EqOn y z (Icc a b) := by
  have hA : ContinuousOn (fun t => α t • ContinuousLinearMap.id ℝ ℝ) (Icc a b) :=
    hα.smul continuousOn_const
  apply Ode2.bn08_transport_agreement hA hτ
  · intro t ht
    simpa using hy t ht
  · intro t ht
    simpa using hz t ht
  · exact hinit

/-- Graph node BN-08 (BRANCH-NEGATIVE L270-L280): a continuous field on a
closed side has a continuous trace on the interface. -/
theorem bn08_continuous_trace {I J : Set ℝ} {f : ℝ × ℝ → ℝ} {x : ℝ}
    (hf : ContinuousOn f (I ×ˢ J)) (hx : x ∈ J) :
    ContinuousOn (fun y => f (y, x)) I :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hy => ⟨hy, hx⟩)

/-- Graph node BN-08 (BRANCH-NEGATIVE L278-L281), first induction stage:
common fields and common first jets at one point force agreement of the first transverse
radius, scalar and log-lapse jets along the whole null segment. All transport equations
and their common coefficients/sources are derived from the frozen solution equations. -/
theorem bn08_firstJets
    {Λ a b τ x : ℝ} {J K : Set ℝ} (hab : a < b)
    (hxJ : x ∈ J) (hxK : x ∈ K) (hτ : τ ∈ Icc a b)
    (L : NullStrip Λ (Icc a b) J) (R : NullStrip Λ (Icc a b) K)
    (hΩ : ∀ y ∈ Icc a b, L.Ω2 (y, x) = R.Ω2 (y, x))
    (hr : ∀ y ∈ Icc a b, L.r (y, x) = R.r (y, x))
    (hφ : ∀ y ∈ Icc a b, L.φ (y, x) = R.φ (y, x))
    (hinitR : partialV (Icc a b ×ˢ J) L.r (τ, x) = partialV (Icc a b ×ˢ K) R.r (τ, x))
    (hinitφ : partialV (Icc a b ×ˢ J) L.φ (τ, x) = partialV (Icc a b ×ˢ K) R.φ (τ, x))
    (hinitΩ : partialV (Icc a b ×ˢ J) L.Ω2 (τ, x) = partialV (Icc a b ×ˢ K) R.Ω2 (τ, x)) :
    ∀ y ∈ Icc a b,
      partialV (Icc a b ×ˢ J) L.r (y, x) = partialV (Icc a b ×ˢ K) R.r (y, x) ∧
      partialV (Icc a b ×ˢ J) L.φ (y, x) = partialV (Icc a b ×ˢ K) R.φ (y, x) ∧
      partialV (Icc a b ×ˢ J) (fun q => Real.log (L.Ω2 q)) (y, x) =
        partialV (Icc a b ×ˢ K) (fun q => Real.log (R.Ω2 q)) (y, x) := by
  let DL := Icc a b ×ˢ J
  let DR := Icc a b ×ˢ K
  have hIn : (Icc a b).Nontrivial := ⟨a, left_mem_Icc.mpr hab.le, b, right_mem_Icc.mpr hab.le, hab.ne⟩
  have hDL := L.solution.2.1
  have hDR := R.solution.2.1
  rcases bn08_sources L.solution (by norm_num) L.radius_pos with
    ⟨hφL, hωL, hrL, _, _, _, heφL, heωL, herL⟩
  rcases bn08_sources R.solution (by norm_num) R.radius_pos with
    ⟨hφR, hωR, hrR, _, _, _, heφR, heωR, herR⟩
  have dφL := hφL.differentiableOn (by norm_num)
  have dφR := hφR.differentiableOn (by norm_num)
  have drL := hrL.differentiableOn (by norm_num)
  have drR := hrR.differentiableOn (by norm_num)
  have hUr : ∀ y ∈ Icc a b, partialU DL L.r (y, x) = partialU DR R.r (y, x) := by
    intro y hy
    exact Calc.partialU_edge_eq ordConnected_Icc hIn hy hxJ hxK (drL _ ⟨hy, hxJ⟩)
      (drR _ ⟨hy, hxK⟩) hr
  have hUφ : ∀ y ∈ Icc a b, partialU DL L.φ (y, x) = partialU DR R.φ (y, x) := by
    intro y hy
    exact Calc.partialU_edge_eq ordConnected_Icc hIn hy hxJ hxK (dφL _ ⟨hy, hxJ⟩)
      (dφR _ ⟨hy, hxK⟩) hφ
  have hrvL : ContDiffOn ℝ 2 (partialV DL L.r) DL :=
    DoubleNull.contDiffOn_partialV (n := 2) (hrL.of_le (by norm_num)) hDL
  have hrvR : ContDiffOn ℝ 2 (partialV DR R.r) DR :=
    DoubleNull.contDiffOn_partialV (n := 2) (hrR.of_le (by norm_num)) hDR
  have hqL : ContDiffOn ℝ 2 (partialV DL L.φ) DL :=
    DoubleNull.contDiffOn_partialV (n := 2) hφL hDL
  have hqR : ContDiffOn ℝ 2 (partialV DR R.φ) DR :=
    DoubleNull.contDiffOn_partialV (n := 2) hφR hDR
  have hwvL : ContDiffOn ℝ 2 (partialV DL (fun q => Real.log (L.Ω2 q))) DL :=
    DoubleNull.contDiffOn_partialV (n := 2) hωL hDL
  have hwvR : ContDiffOn ℝ 2 (partialV DR (fun q => Real.log (R.Ω2 q))) DR :=
    DoubleNull.contDiffOn_partialV (n := 2) hωR hDR
  have hRV : EqOn (fun y => partialV DL L.r (y, x))
      (fun y => partialV DR R.r (y, x)) (Icc a b) := by
    apply bn08_scalar_linear_unique (α := fun _ => 0)
      (β := fun y => bn08RadiusSource Λ L.Ω2 L.r (y, x)) continuousOn_const hτ
    · intro y hy
      have h := Calc.hasDerivWithinAt_slice_partialU hxJ
        (hrvL.differentiableOn (by norm_num) (y, x) ⟨hy, hxJ⟩)
      rw [herL (show (y, x) ∈ DL from ⟨hy, hxJ⟩)] at h
      simpa only [zero_mul, zero_add] using h
    · intro y hy
      have h := Calc.hasDerivWithinAt_slice_partialU hxK
        (hrvR.differentiableOn (by norm_num) (y, x) ⟨hy, hxK⟩)
      rw [herR (show (y, x) ∈ DR from ⟨hy, hxK⟩)] at h
      simpa only [bn08RadiusSource, ← hΩ y hy, ← hr y hy, zero_mul, zero_add] using h
    · exact hinitR
  dsimp only [DL, DR] at hUr hUφ hRV
  let α : ℝ → ℝ := fun y => -partialU DL L.r (y, x) / (2 * L.r (y, x))
  let β : ℝ → ℝ := fun y => -partialV DL L.r (y, x) * partialU DL L.φ (y, x) /
    (2 * L.r (y, x))
  have hα : ContinuousOn α (Icc a b) := by
    apply (bn08_continuous_trace
      (DoubleNull.contDiffOn_partialU (n := 2) (hrL.of_le (by norm_num)) hDL).continuousOn hxJ).neg.div
      (continuousOn_const.mul (bn08_continuous_trace hrL.continuousOn hxJ))
    intro y hy
    exact mul_ne_zero (by norm_num) (L.radius_pos (y, x) ⟨hy, hxJ⟩).ne'
  have hQV : EqOn (fun y => partialV DL L.φ (y, x))
      (fun y => partialV DR R.φ (y, x)) (Icc a b) := by
    apply bn08_scalar_linear_unique (β := β) hα hτ
    · intro y hy
      have h := Calc.hasDerivWithinAt_slice_partialU hxJ
        (hqL.differentiableOn (by norm_num) (y, x) ⟨hy, hxJ⟩)
      rw [heφL (show (y, x) ∈ DL from ⟨hy, hxJ⟩)] at h
      convert h using 1
      dsimp [α, β, bn08PhiSource, DL, DR]
      ring
    · intro y hy
      have h := Calc.hasDerivWithinAt_slice_partialU hxK
        (hqR.differentiableOn (by norm_num) (y, x) ⟨hy, hxK⟩)
      rw [heφR (show (y, x) ∈ DR from ⟨hy, hxK⟩)] at h
      convert h using 1
      dsimp [α, β, bn08PhiSource, DL, DR]
      have heR : partialV (Icc a b ×ˢ J) L.r (y, x) =
          partialV (Icc a b ×ˢ K) R.r (y, x) := hRV hy
      rw [← hUr y hy, ← heR, ← hUφ y hy, ← hr y hy]
      ring
    · exact hinitφ
  have hωinit : partialV DL (fun q => Real.log (L.Ω2 q)) (τ, x) =
      partialV DR (fun q => Real.log (R.Ω2 q)) (τ, x) := by
    have dΩL := L.solution.2.2.1.differentiableOn (by norm_num) (τ, x) ⟨hτ, hxJ⟩
    have dΩR := R.solution.2.2.1.differentiableOn (by norm_num) (τ, x) ⟨hτ, hxK⟩
    rw [GT03.partialV_log (hDL _ ⟨hτ, hxJ⟩) dΩL
      (L.solution.2.2.2.2.2.1 _ ⟨hτ, hxJ⟩).ne',
      GT03.partialV_log (hDR _ ⟨hτ, hxK⟩) dΩR
      (R.solution.2.2.2.2.2.1 _ ⟨hτ, hxK⟩).ne', hΩ τ hτ, hinitΩ]
  dsimp only [DL, DR] at hQV
  have hWV : EqOn (fun y => partialV DL (fun q => Real.log (L.Ω2 q)) (y, x))
      (fun y => partialV DR (fun q => Real.log (R.Ω2 q)) (y, x)) (Icc a b) := by
    apply bn08_scalar_linear_unique (α := fun _ => 0)
      (β := fun y => bn08LogSource Λ DL L.Ω2 L.φ (y, x)) continuousOn_const hτ
    · intro y hy
      have h := Calc.hasDerivWithinAt_slice_partialU hxJ
        (hwvL.differentiableOn (by norm_num) (y, x) ⟨hy, hxJ⟩)
      rw [heωL (show (y, x) ∈ DL from ⟨hy, hxJ⟩)] at h
      simpa only [zero_mul, zero_add] using h
    · intro y hy
      have h := Calc.hasDerivWithinAt_slice_partialU hxK
        (hwvR.differentiableOn (by norm_num) (y, x) ⟨hy, hxK⟩)
      rw [heωR (show (y, x) ∈ DR from ⟨hy, hxK⟩)] at h
      simpa only [bn08LogSource, DL, DR, ← hΩ y hy, ← hUφ y hy, ← hQV hy, zero_mul, zero_add] using h
    · exact hωinit
  intro y hy
  exact ⟨hRV hy, hQV hy, hWV hy⟩

end CriticalCollapse.Ode4
