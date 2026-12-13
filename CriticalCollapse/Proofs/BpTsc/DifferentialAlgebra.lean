module

public import CriticalCollapse.Proofs.BpTsc.StepC

@[expose] public section

namespace CriticalCollapse.BpTsc

open Set Filter Model2
open scoped Topology

/-- The differentiated normalized mass difference from BRANCH-POSITIVE L.445;
all partials in this expression are the frozen within-D partials. -/
noncomputable def etaIncomingRate (Λ : ℝ) (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ)
    (v₁ v₂ u : ℝ) : ℝ :=
  (partialU D (hawkingMass Λ D Ω2 r) (u,v₂)-partialU D (hawkingMass Λ D Ω2 r) (u,v₁)) /
      (|Λ| * r (u,v₂)^2) -
    2 * massDifference Λ D Ω2 r v₁ v₂ u * partialU D r (u,v₂) / (|Λ| * r (u,v₂)^3)

/-- Graph node BP-TSC#stepC-differential-inequality, Step C.6
(BRANCH-POSITIVE L.445): the normalized mass difference has the asserted
within-interval derivative, including the two one-sided endpoints. -/
theorem eta_hasDerivative {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {I : Set ℝ} {u v₁ v₂ : ℝ} (hu : u ∈ I) (hΛ : Λ ≠ 0)
    (hseg₁ : ∀ t ∈ I, (t,v₁) ∈ D) (hseg₂ : ∀ t ∈ I, (t,v₂) ∈ D)
    (hr : r (u,v₂) ≠ 0) :
    HasDerivWithinAt (eta Λ D Ω2 r v₁ v₂)
      (etaIncomingRate Λ D Ω2 r v₁ v₂ u) I u := by
  have hm := (mass_regular hdev).differentiableOn one_ne_zero
  have hs := solution_two hdev
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hdnum := (traceU_derivative (hm _ (hseg₂ u hu)) hseg₂).sub
    (traceU_derivative (hm _ (hseg₁ u hu)) hseg₁)
  have hdr := traceU_derivative (hr1.differentiableOn one_ne_zero _ (hseg₂ u hu)) hseg₂
  have hdenne : |Λ| * r (u,v₂)^2 ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hΛ) (pow_ne_zero 2 hr)
  have hdiv := hdnum.div ((hdr.pow 2).const_mul |Λ|) hdenne
  change HasDerivWithinAt
    (fun t => (hawkingMass Λ D Ω2 r (t,v₂)-hawkingMass Λ D Ω2 r (t,v₁)) / (|Λ| * r (t,v₂)^2))
    (etaIncomingRate Λ D Ω2 r v₁ v₂ u) I u
  convert hdiv using 1
  dsimp [etaIncomingRate,massDifference]
  field_simp

/-- Graph node BP-TSC#stepC-differential-inequality, algebraic assembly
(BRANCH-POSITIVE L.433-445): completing the square and inserting the weighted
scalar bound gives the displayed normalized differential inequality. -/
theorem bpTsc_stepC_algebra {L R₁ R₂ G E M A Z K a q : ℝ}
    (hL : 0 < L) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hG : 0 < G) (hE : 0 < E)
    (hM : M = E*(L*R₂^2)) (hK : E ≤ K)
    (hq : q = -(4/G)*(Z^2+2*Z*a-K*a^2))
    (hz : Z^2 ≤ M*G*A*(1/R₁-1/R₂)/16) :
    E*(A/(4*R₂))*(8-(1+1/E)*(R₂/R₁-1)) ≤
      q/(L*R₂^2)+2*M*A/(L*R₂^3) := by
  have hsq := sq_nonneg (Z-E*a)
  have hk := mul_nonneg hE.le (mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg a))
  have hpoly : E*(Z^2+2*Z*a-K*a^2) ≤ (E+1)*Z^2 := by nlinarith only [hsq,hk]
  have hb : Z^2+2*Z*a-K*a^2 ≤ (1+1/E)*Z^2 := by
    calc
      _ ≤ ((E+1)*Z^2)/E := (le_div_iff₀ hE).mpr (by nlinarith only [hpoly])
      _ = _ := by field_simp
  have hcoef : -(4/G) ≤ 0 := neg_nonpos.mpr (div_nonneg (by norm_num) hG.le)
  have hqbound : -(4/G)*(1+1/E)*Z^2 ≤ q := by
    rw [hq]
    simpa only [mul_assoc] using mul_le_mul_of_nonpos_left hb hcoef
  have hcoef' : -(4/G)*(1+1/E) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoef (by positivity)
  have hqbound' : -(4/G)*(1+1/E)*(M*G*A*(1/R₁-1/R₂)/16) ≤ q :=
    (mul_le_mul_of_nonpos_left hz hcoef').trans hqbound
  have hsum := add_le_add_right
    (div_le_div_of_nonneg_right hqbound' (mul_nonneg hL.le (sq_nonneg R₂)))
    (2*M*A/(L*R₂^3))
  convert hsum using 1
  · rw [hM]
    field_simp
    ring
  · ring

end CriticalCollapse.BpTsc
