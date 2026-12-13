module

public import CriticalCollapse.Proofs.RiiOwnerB.LapseTransport

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory DoubleNull

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1794–1797):
differentiating a transport equation and integrating it horizontally gives the
literal differentiated integral identity. All derivatives are within D;
commutation at an edge uses accumulation by the interior of D. -/
theorem differentiatedTransport_integral {u a V : ℝ} {D : Set (ℝ × ℝ)}
    {F g : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hF : ContDiffOn ℝ 2 F D) (hg : ContDiffOn ℝ 1 g D)
    (htransport : EqOn (partialU D F) (fun p => -g p) D)
    (hua : u ≤ a) (hseg : ∀ t ∈ Icc u a, (t, V) ∈ D)
    (hpi : ∀ t ∈ Icc u a, (t, V) ∈ closure (interior D)) :
    partialV D F (u, V) = partialV D F (a, V) -
      ∫ t in a..u, partialV D g (t, V) := by
  have hv : ContDiffOn ℝ 1 (partialV D F) D := contDiffOn_partialV hF hD
  rw [partialU_integral hD hv hua hseg]
  have heq : (∫ t in a..u, partialU D (partialV D F) (t, V)) =
      ∫ t in a..u, -partialV D g (t, V) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_ge hua] at ht
    dsimp only
    rw [partialU_partialV_comm hF hD (hseg t ht) (hpi t ht),
      partialV_congr htransport (hseg t ht)]
    have hneg := (hg.differentiableOn (by norm_num) (t, V) (hseg t ht)).hasFDerivWithinAt.neg
    calc
      _ = (-fderivWithin ℝ g D (t, V)) (0, 1) := by
        convert! partialV_eq_of_hasFDerivWithinAt hneg (hD _ (hseg t ht)) using 1
      _ = _ := rfl
  rw [heq, intervalIntegral.integral_neg]
  ring

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1794–1797):
the exact differentiated scalar integral formula for a C³ source solution.
The radius condition is the source RII-C0B bound, left explicit in this analytic
helper rather than inserted as an extra hypothesis in a claimed graph root. -/
theorem scalarSecond_integral {Λ u a V : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hr : ∀ p ∈ D, 0 < r p) (hua : u ≤ a)
    (hseg : ∀ t ∈ Icc u a, (t, V) ∈ D)
    (hpi : ∀ t ∈ Icc u a, (t, V) ∈ closure (interior D)) :
    partialV D (fun p => Real.sqrt (r p) * partialV D φ p) (u, V) =
      partialV D (fun p => Real.sqrt (r p) * partialV D φ p) (a, V) -
        ∫ t in a..u, partialV D
          (fun p => (1 / (2 * Real.sqrt (r p))) * partialV D r p * partialU D φ p) (t, V) := by
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hsqrt : ContDiffOn ℝ 2 (fun p => Real.sqrt (r p)) D :=
    hr2.sqrt (fun p hp => (hr p hp).ne')
  have hφv : ContDiffOn ℝ 2 (partialV D φ) D :=
    contDiffOn_partialV hsol.2.2.2.2.1 hsol.2.1
  have hφu : ContDiffOn ℝ 2 (partialU D φ) D :=
    contDiffOn_partialU hsol.2.2.2.2.1 hsol.2.1
  have hrv : ContDiffOn ℝ 2 (partialV D r) D :=
    contDiffOn_partialV (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1
  have hquot : ContDiffOn ℝ 2 (fun p => 1 / (2 * Real.sqrt (r p))) D :=
    contDiffOn_const.div (contDiffOn_const.mul hsqrt)
      (fun p hp => mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hr p hp)).ne')
  have hsol2 : IsDoubleNullSolution 2 Λ D Ω2 r φ :=
    ⟨by norm_num, hsol.2.1, hsol.2.2.1.of_le (by norm_num),
      hsol.2.2.2.1.of_le (by norm_num), hsol.2.2.2.2.1.of_le (by norm_num),
      hsol.2.2.2.2.2⟩
  apply differentiatedTransport_integral hsol.2.1 (hsqrt.mul hφv)
    (((hquot.mul hrv).mul hφu).of_le (by norm_num)) _ hua hseg hpi
  intro p hp
  change partialU D (fun q => Real.sqrt (r q) * partialV D φ q) p = _
  rw [weightedWave_partialU hsol2 hp (hr p hp)]
  dsimp only
  ring

end CriticalCollapse.RiiOwnerB
