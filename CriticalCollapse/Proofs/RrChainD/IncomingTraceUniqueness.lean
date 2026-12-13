module

public import CriticalCollapse.Proofs.RrChainD.GIncomingTrace

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe Rrx294

/-- STRIP2-G source identification (STRIP2-CLOSE §4.6 and source
L.791–795). On an incoming segment with negative radius derivative,
the u-Raychaudhuri equation determines the logarithmic quotient lapse.
All derivatives remain within the actual solution domain. -/
theorem strip2G_incomingLogQuotientDerivative {P : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ V a b x : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ P Ω r φ)
    (hCone : ∀ u ∈ Icc a b, (u,V) ∈ P)
    (hrU : ∀ u ∈ Icc a b, partialU P r (u,V) < 0)
    (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun u => Real.log (Ω (u,V)/(-partialU P r (u,V))))
      (r (x,V)*(partialU P φ (x,V))^2/partialU P r (x,V)) (Icc a b) x := by
  have hΩ1 : ContDiffOn ℝ 1 Ω P := hsol.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r P := hsol.2.2.2.1.of_le (by norm_num)
  have hru1 : ContDiffOn ℝ 1 (partialU P r) P :=
    DoubleNull.contDiffOn_partialU (n := 1) hr2 hsol.2.1
  let flux := fun p => (Ω p)⁻¹*partialU P r p
  have hflux : ContDiffOn ℝ 1 flux P :=
    (hΩ1.inv (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')).mul hru1
  have hp := hCone x hx
  have hline : HasDerivWithinAt (fun u : ℝ => (u,V)) (1,0) (Icc a b) x :=
    (hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ V)
  have htrace := (hflux.differentiableOn (by norm_num) (x,V) hp).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt x hline hCone
  have hRay := (hsol.2.2.2.2.2.2 (x,V) hp).2.2.2.1
  change partialU P flux (x,V) = -((Ω (x,V))⁻¹*r (x,V)*(partialU P φ (x,V))^2) at hRay
  change HasDerivWithinAt (fun u => flux (u,V)) (partialU P flux (x,V)) (Icc a b) x at htrace
  rw [hRay] at htrace
  have hO : Ω (x,V) ≠ 0 := (hsol.2.2.2.2.2.1 (x,V) hp).ne'
  have hR : partialU P r (x,V) ≠ 0 := (hrU x hx).ne
  have hF : flux (x,V) ≠ 0 := mul_ne_zero (inv_ne_zero hO) hR
  have hlog := (htrace.inv hF).neg.log (neg_ne_zero.mpr (inv_ne_zero hF))
  convert hlog using 1
  · funext u
    simp [flux,div_eq_mul_inv,mul_comm]
  · dsimp [flux]
    field_simp

/-- STRIP2-G source identification (Definition 6.2, source L.2372–2394;
STRIP2-CLOSE §4.6). Equal radius and scalar traces, a negative incoming
radius derivative and one lapse normalization at the right corner
determine the lapse on the entire incoming edge, including its endpoints. -/
theorem strip2G_incomingLapse_unique {P Q : Set (ℝ × ℝ)}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ} {Λ V a b : ℝ}
    (hab : a < b)
    (hP : IsDoubleNullSolution 3 Λ P Ω r φ)
    (hQ : IsDoubleNullSolution 3 Λ Q Ω' r' φ')
    (hConeP : ∀ u ∈ Icc a b, (u,V) ∈ P)
    (hConeQ : ∀ u ∈ Icc a b, (u,V) ∈ Q)
    (hr : ∀ u ∈ Icc a b, r (u,V) = r' (u,V))
    (hφ : ∀ u ∈ Icc a b, φ (u,V) = φ' (u,V))
    (hrU : ∀ u ∈ Icc a b, partialU Q r' (u,V) < 0)
    (hΩ : Ω (b,V) = Ω' (b,V)) :
    ∀ u ∈ Icc a b, Ω (u,V) = Ω' (u,V) := by
  have rEq (u : ℝ) (hu : u ∈ Icc a b) :
      partialU P r (u,V) = partialU Q r' (u,V) :=
    strip2G_horizontalTracePartialU (uniqueDiffOn_Icc hab) hu hConeP hConeQ
      (hP.2.2.2.1.differentiableOn (by norm_num) _ (hConeP u hu))
      (hQ.2.2.2.1.differentiableOn (by norm_num) _ (hConeQ u hu)) hr
  have φEq (u : ℝ) (hu : u ∈ Icc a b) :
      partialU P φ (u,V) = partialU Q φ' (u,V) :=
    strip2G_horizontalTracePartialU (uniqueDiffOn_Icc hab) hu hConeP hConeQ
      (hP.2.2.2.2.1.differentiableOn (by norm_num) _ (hConeP u hu))
      (hQ.2.2.2.2.1.differentiableOn (by norm_num) _ (hConeQ u hu)) hφ
  have rNeg (u : ℝ) (hu : u ∈ Icc a b) : partialU P r (u,V) < 0 := by
    rw [rEq u hu]
    exact hrU u hu
  let f := fun u => Real.log (Ω (u,V)/(-partialU P r (u,V)))
  let g := fun u => Real.log (Ω' (u,V)/(-partialU Q r' (u,V)))
  have df (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt f
      (r' (u,V)*(partialU Q φ' (u,V))^2/partialU Q r' (u,V)) (Icc a b) u := by
    have h := strip2G_incomingLogQuotientDerivative hP hConeP rNeg hu
    rw [hr u hu,rEq u hu,φEq u hu] at h
    exact h
  have dg (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt g
      (r' (u,V)*(partialU Q φ' (u,V))^2/partialU Q r' (u,V)) (Icc a b) u :=
    strip2G_incomingLogQuotientDerivative hQ hConeQ hrU hu
  have hDiff : ∀ u ∈ Icc a b, f u = g u + (f a-g a) :=
    eq_of_has_deriv_right_eq
      (fun u hu => (df u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu))
      (fun u hu => ((dg u (Ico_subset_Icc_self hu)).add_const (f a-g a)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu))
      (fun u hu => (df u hu).continuousWithinAt)
      (fun u hu => ((dg u hu).add_const _).continuousWithinAt) (by ring)
  have hRight : f b = g b := by
    dsimp [f,g]
    rw [hΩ,rEq b ⟨hab.le,le_rfl⟩]
  have hConstant : f a-g a = 0 := by linarith only [hDiff b ⟨hab.le,le_rfl⟩,hRight]
  intro u hu
  have hEq : f u = g u := by simpa only [hConstant,add_zero] using hDiff u hu
  have hquot := Real.log_injOn_pos
    (div_pos (hP.2.2.2.2.2.1 _ (hConeP u hu)) (neg_pos.mpr (rNeg u hu)))
    (div_pos (hQ.2.2.2.2.2.1 _ (hConeQ u hu)) (neg_pos.mpr (hrU u hu))) hEq
  rw [rEq u hu] at hquot
  exact (div_left_inj' (neg_ne_zero.mpr (hrU u hu).ne)).mp hquot

end CriticalCollapse.RrChainD
