module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set DoubleNull

/-- Graph node RR-64-B-W (RR-64-B §3.6, clause (iii)): in the actual
solution the outgoing radius derivative is antitone along every fixed-v
segment with nonnegative radius, by the wave equation for r and Lambda<0. -/
theorem rr64bW_radiusDerivativeAntitone {D : Set (ℝ × ℝ)}
    {Omega r phi : ℝ × ℝ → ℝ} {Λ a b v : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Omega r phi) (hΛ : Λ < 0)
    (hsegment : ∀ u ∈ Icc a b, (u,v) ∈ D)
    (hr : ∀ u ∈ Icc a b, 0 ≤ r (u,v)) :
    AntitoneOn (fun u => partialV D r (u,v)) (Icc a b) := by
  have hrv : ContDiffOn ℝ 1 (partialV D r) D :=
    contDiffOn_partialV (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1
  have hd : ∀ u ∈ Icc a b,
      HasDerivWithinAt (fun x => partialV D r (x,v))
        (partialU D (partialV D r) (u,v)) (Icc a b) u := by
    intro u hu
    exact (hrv.differentiableOn (by norm_num) _ (hsegment u hu)).hasFDerivWithinAt.comp_hasDerivWithinAt u
      ((hasDerivWithinAt_id u (Icc a b)).prodMk (hasDerivWithinAt_const u (Icc a b) v)) hsegment
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).mono interior_subset)
  intro u hu
  have hup := hsegment u (interior_subset hu)
  have heq := (hsol.2.2.2.2.2.2 _ hup).2.1
  have hsign : Λ*Omega (u,v)*r (u,v) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hΛ.le (hsol.2.2.2.2.2.1 _ hup).le)
      (hr u (interior_subset hu))
  linarith

/-- Graph node RR-64-B-W (clause (iii), Corollary W(b)): the exact
source upper ratio one follows from the actual PDE, including at the curve
endpoint. A positive denominator is the only division premise. -/
theorem rr64bW_radiusRatioUpper {D : Set (ℝ × ℝ)}
    {Omega r phi : ℝ × ℝ → ℝ} {Λ a b v s : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Omega r phi) (hΛ : Λ < 0)
    (hab : a ≤ b) (hsegment : ∀ u ∈ Icc a b, (u,v) ∈ D)
    (hr : ∀ u ∈ Icc a b, 0 ≤ r (u,v))
    (hrv : 0 < partialV D r (a,v)) (hs : s ∈ Icc a b) :
    partialV D r (s,v)/partialV D r (a,v) ≤ 1 := by
  rw [div_le_one hrv]
  exact rr64bW_radiusDerivativeAntitone hsol hΛ hsegment hr ⟨le_rfl,hab⟩ hs hs.1

end CriticalCollapse.RrChainC
