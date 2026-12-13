module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set MeasureTheory DoubleNull

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1122–1124):
exact outgoing radius identity obtained by integrating the radius wave equation
backwards from the normalized centre. All derivatives are within D. -/
theorem improveA3_partialV_identity {D : Set (ℝ × ℝ)} {Λ u v : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hseg : ∀ t ∈ uIcc u v, (t,v) ∈ D)
    (hc : partialV D r (v,v) = 1/2) :
    partialV D r (u,v) - 1/2 = -(Λ/2) * ∫ t in u..v, Ω (t,v) * r (t,v) := by
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hi := Energy2.integral_partialU_segment hs.2.1
    (contDiffOn_partialV (n := 1) hr2 hs.2.1) hseg
  have he : (∫ t in u..v, partialU D (partialV D r) (t,v)) =
      (Λ/2) * ∫ t in u..v, Ω (t,v) * r (t,v) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have hw := (hs.2.2.2.2.2.2 (t,v) (hseg t ht)).2.1
    dsimp only
    linarith
  rw [he, hc] at hi
  linarith

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1130):
exact incoming radius identity; Schwarz is applied only at closure-interior
points of the solution domain, as required for within-domain derivatives. -/
theorem improveA3_partialU_identity {D : Set (ℝ × ℝ)} {Λ u v : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hseg : ∀ t ∈ uIcc u v, (u,t) ∈ D)
    (hcl : ∀ t ∈ uIcc u v, (u,t) ∈ closure (interior D))
    (hc : partialU D r (u,u) = -(1/2)) :
    partialU D r (u,v) + 1/2 = (Λ/2) * ∫ t in u..v, Ω (u,t) * r (u,t) := by
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hi := Energy2.integral_partialV_segment hs.2.1
    (contDiffOn_partialU (n := 1) hr2 hs.2.1) hseg
  have he : (∫ t in u..v, partialV D (partialU D r) (u,t)) =
      (Λ/2) * ∫ t in u..v, Ω (u,t) * r (u,t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have hw := (hs.2.2.2.2.2.2 (u,t) (hseg t ht)).2.1
    have hcomm := partialU_partialV_comm hr2 hs.2.1 (hseg t ht) (hcl t ht)
    rw [hcomm] at hw
    dsimp only
    linarith
  rw [he, hc] at hi
  linarith

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1122–1124):
the sign of the integrated wave equation gives partialV r >= 1/2 without
assuming that derivative positive as a separate premise. -/
theorem improveA3_partialV_lower {D : Set (ℝ × ℝ)} {Λ u v : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hΛ : Λ ≤ 0) (huv : u ≤ v) (hseg : ∀ t ∈ Icc u v, (t,v) ∈ D)
    (hr : ∀ t ∈ Icc u v, 0 ≤ r (t,v))
    (hc : partialV D r (v,v) = 1/2) : 1/2 ≤ partialV D r (u,v) := by
  have hi := improveA3_partialV_identity (u := u) hs (by simpa only [uIcc_of_le huv] using hseg) hc
  have hn : 0 ≤ ∫ t in u..v, Ω (t,v) * r (t,v) :=
    intervalIntegral.integral_nonneg huv (fun t ht =>
      mul_nonneg (hs.2.2.2.2.2.1 _ (hseg t ht)).le (hr t ht))
  have hm := mul_nonneg (show 0 ≤ -(Λ/2) by linarith) hn
  linarith

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1122–1124):
the exact logarithmic identity behind the first source estimate. Positivity
of the outgoing derivative is the preliminary A3 consequence on this domain. -/
theorem improveA3_log_partialV_identity {D : Set (ℝ × ℝ)} {Λ u v : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hpos : ∀ p ∈ D, 0 < partialV D r p)
    (hseg : ∀ t ∈ uIcc u v, (t,v) ∈ D)
    (hc : partialV D r (v,v) = 1/2) :
    Real.log (partialV D r (u,v)) - Real.log (1/2) =
      -(Λ/2) * ∫ t in u..v, r (t,v)*(Ω (t,v)/partialV D r (t,v)) := by
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hrv : ContDiffOn ℝ 1 (partialV D r) D := contDiffOn_partialV (n := 1) hr2 hs.2.1
  have hl : ContDiffOn ℝ 1 (fun q => Real.log (partialV D r q)) D :=
    hrv.log (fun p hp => (hpos p hp).ne')
  have hi := Energy2.integral_partialU_segment hs.2.1 hl hseg
  have he : (∫ t in u..v, partialU D (fun q => Real.log (partialV D r q)) (t,v)) =
      (Λ/2) * ∫ t in u..v, r (t,v)*(Ω (t,v)/partialV D r (t,v)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    have hd := hseg t ht
    rw [GT03.partialU_log (hs.2.1 _ hd)
      (hrv.differentiableOn (by norm_num) _ hd) (hpos _ hd).ne']
    have hw := (hs.2.2.2.2.2.2 (t,v) hd).2.1
    have heq : partialU D (partialV D r) (t,v) = (Λ/2)*Ω (t,v)*r (t,v) := by linarith
    rw [heq]
    ring
  rw [he,hc] at hi
  linarith

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1123):
the logarithmic difference is controlled by the absolute forcing integral,
with the exact factor |Lambda|/2. -/
theorem improveA3_log_integral_bound {D : Set (ℝ × ℝ)} {Λ u v : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hpos : ∀ p ∈ D, 0 < partialV D r p) (huv : u ≤ v)
    (hseg : ∀ t ∈ Icc u v, (t,v) ∈ D)
    (hc : partialV D r (v,v) = 1/2) :
    |Real.log (partialV D r (u,v)) - Real.log (1/2)| ≤
      (|Λ|/2) * ∫ t in u..v, |r (t,v)*(Ω (t,v)/partialV D r (t,v))| := by
  rw [improveA3_log_partialV_identity hs hpos (by simpa only [uIcc_of_le huv] using hseg) hc,
    abs_mul,abs_neg,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs huv) (by positivity)

end CriticalCollapse.LocRi191
