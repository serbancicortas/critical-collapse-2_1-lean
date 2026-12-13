module

public import CriticalCollapse.Proofs.RiiOwnerB.WaveTransport

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory DoubleNull

/-- Graph nodes P:main-proposition-region-ii#lapse-first-derivative-u and #lapse-first-derivative-V
(arXiv v1 L.1762–1772): the fundamental theorem along a horizontal segment,
using only C¹ regularity within its actual containing domain. -/
theorem partialU_integral {u a V : ℝ} {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hF : ContDiffOn ℝ 1 F D)
    (hua : u ≤ a) (hseg : ∀ t ∈ Icc u a, (t, V) ∈ D) :
    F (u, V) = F (a, V) + ∫ t in a..u, partialU D F (t, V) := by
  have hc : ContinuousOn (fun t : ℝ => (t, V)) (Icc u a) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hFc := hF.continuousOn.comp hc hseg
  have hder : ContDiffOn ℝ 0 (partialU D F) D := contDiffOn_partialU hF hD
  have hd : ∀ t ∈ Ioo u a, HasDerivAt (fun s => F (s, V)) (partialU D F (t, V)) t := by
    intro t ht
    have hh := (hF.differentiableOn (by norm_num) (t, V) (hseg t ⟨ht.1.le, ht.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t V)).hasDerivWithinAt hseg
    have hh' : HasDerivWithinAt (fun s => F (s, V)) (partialU D F (t, V)) (Icc u a) t := by
      convert! hh using 1
    exact hh'.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hua hFc hd
    ((hder.continuousOn.comp hc hseg).intervalIntegrable_of_Icc hua)
  rw [intervalIntegral.integral_symm]
  dsimp only [Function.comp_def] at hFTC
  linarith

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-u
(arXiv v1 L.1762–1764): the fundamental theorem on a vertical segment,
including one-sided edges of the source domain. -/
theorem partialV_integral {u a V : ℝ} {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hF : ContDiffOn ℝ 1 F D)
    (haV : a ≤ V) (hseg : ∀ t ∈ Icc a V, (u, t) ∈ D) :
    F (u, V) = F (u, a) + ∫ t in a..V, partialV D F (u, t) := by
  have hc : ContinuousOn (fun t : ℝ => (u, t)) (Icc a V) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hFc := hF.continuousOn.comp hc hseg
  have hder : ContDiffOn ℝ 0 (partialV D F) D := contDiffOn_partialV hF hD
  have hd : ∀ t ∈ Ioo a V, HasDerivAt (fun s => F (u, s)) (partialV D F (u, t)) t := by
    intro t ht
    have hh := (hF.differentiableOn (by norm_num) (u, t) (hseg t ⟨ht.1.le, ht.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)).hasDerivWithinAt hseg
    have hh' : HasDerivWithinAt (fun s => F (u, s)) (partialV D F (u, t)) (Icc a V) t := by
      convert! hh using 1
    exact hh'.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le haV hFc hd
    ((hder.continuousOn.comp hc hseg).intervalIntegrable_of_Icc haV)
  dsimp only [Function.comp_def] at hFTC
  linarith

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-V
(arXiv v1 L.1769–1772): the complete literal horizontal lapse integral formula
for a source solution, proved directly from its logarithmic wave equation.
This helper's segment containment must be instantiated on Region II. -/
theorem lapse_partialV_integral {Λ u a V : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hua : u ≤ a) (hseg : ∀ t ∈ Icc u a, (t, V) ∈ D) :
    partialV D (fun p => Real.log (Ω2 p)) (u, V) =
      partialV D (fun p => Real.log (Ω2 p)) (a, V) +
        ∫ t in a..u, (Λ / 2) * Ω2 (t, V) -
          partialU D φ (t, V) * partialV D φ (t, V) := by
  have hlog : ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) D :=
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hfirst : ContDiffOn ℝ 1 (partialV D (fun p => Real.log (Ω2 p))) D :=
    contDiffOn_partialV hlog hsol.2.1
  rw [partialU_integral hsol.2.1 hfirst hua hseg]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_ge hua] at ht
  have hw := (hsol.2.2.2.2.2.2 (t, V) (hseg t ht)).2.2.1
  linarith

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-u
(arXiv v1 L.1762–1764): the literal vertical lapse integral formula from the
frozen wave equation, with mixed partials commuted within the source domain.
Source regularity supplies the closure-of-interior premise at one-sided edges. -/
theorem lapse_partialU_integral {Λ u a V : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (haV : a ≤ V) (hseg : ∀ t ∈ Icc a V, (u, t) ∈ D)
    (hpi : ∀ t ∈ Icc a V, (u, t) ∈ closure (interior D)) :
    partialU D (fun p => Real.log (Ω2 p)) (u, V) =
      partialU D (fun p => Real.log (Ω2 p)) (u, a) +
        ∫ t in a..V, (Λ / 2) * Ω2 (u, t) -
          partialU D φ (u, t) * partialV D φ (u, t) := by
  have hlog : ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) D :=
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hfirst : ContDiffOn ℝ 1 (partialU D (fun p => Real.log (Ω2 p))) D :=
    contDiffOn_partialU hlog hsol.2.1
  rw [partialV_integral hsol.2.1 hfirst haV hseg]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le haV] at ht
  dsimp only
  rw [← partialU_partialV_comm hlog hsol.2.1 (hseg t ht) (hpi t ht)]
  have hw := (hsol.2.2.2.2.2.2 (u, t) (hseg t ht)).2.2.1
  linarith

end CriticalCollapse.RiiOwnerB
