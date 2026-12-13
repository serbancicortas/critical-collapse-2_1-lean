module

public import CriticalCollapse.Proofs.GtCore148.HigherBase
public import CriticalCollapse.Proofs.GtMisc.Translation
public import CriticalCollapse.Proofs.GtCore148.LapseFirst
public import CriticalCollapse.Proofs.CtxHol.System

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set GtMisc DoubleNull CtxHol

/-- Graph node GT-22#higher-order-induction:
differentiating the two Raychaudhuri equations gives the pure third radius
jets using only the scalar/lapse second jets and the first/second radius jets. -/
theorem gt22_radiusThird_pure_equations {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (partialU D r)) p =
      partialU D (partialU D (fun q => Real.log (Ω q))) p*partialU D r p+
      partialU D (fun q => Real.log (Ω q)) p*partialU D (partialU D r) p-
      partialU D r p*(partialU D φ p)^2-2*r p*partialU D φ p*partialU D (partialU D φ) p ∧
    partialV D (partialV D (partialV D r)) p =
      partialV D (partialV D (fun q => Real.log (Ω q))) p*partialV D r p+
      partialV D (fun q => Real.log (Ω q)) p*partialV D (partialV D r) p-
      partialV D r p*(partialV D φ p)^2-2*r p*partialV D φ p*partialV D (partialV D φ) p := by
  have hk2 : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hs.1
  have hω2 : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    (hs.2.2.1.of_le hk2).log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by
    exact_mod_cast (show 2 ≤ k+1 by have hk := hs.1; omega))
  have hφ2 := hs.2.2.2.2.1.of_le hk2
  have dr := hr2.differentiableOn (by norm_num) p hp
  have dru := differentiableWithinAt_partialU hr2 hs.2.1 hp
  have drv := differentiableWithinAt_partialV hr2 hs.2.1 hp
  have dwu := differentiableWithinAt_partialU hω2 hs.2.1 hp
  have dwv := differentiableWithinAt_partialV hω2 hs.2.1 hp
  have dpu := differentiableWithinAt_partialU hφ2 hs.2.1 hp
  have dpv := differentiableWithinAt_partialV hφ2 hs.2.1 hp
  have hu : EqOn (partialU D (partialU D r))
      (fun q => partialU D (fun x => Real.log (Ω x)) q*partialU D r q-r q*(partialU D φ q)^2) D :=
    fun q hq => (gt22_pureRadius_equations hs hq).1
  have hv : EqOn (partialV D (partialV D r))
      (fun q => partialV D (fun x => Real.log (Ω x)) q*partialV D r q-r q*(partialV D φ q)^2) D :=
    fun q hq => (gt22_pureRadius_equations hs hq).2
  constructor
  · rw [partialU_congr hu hp,
      partialU_sub (f := fun q => partialU D (fun x => Real.log (Ω x)) q*partialU D r q) (g := fun q => r q*(partialU D φ q)^2) (hs.2.1 p hp) (dwu.mul dru) (dr.mul (dpu.pow 2)),
      partialU_mul (f := partialU D (fun x => Real.log (Ω x))) (g := partialU D r) (hs.2.1 p hp) dwu dru,
      partialU_mul (f := r) (g := fun q => (partialU D φ q)^2) (hs.2.1 p hp) dr (dpu.pow 2),partialU_sq (hs.2.1 p hp) dpu]
    ring
  · rw [partialV_congr hv hp,
      partialV_sub (f := fun q => partialV D (fun x => Real.log (Ω x)) q*partialV D r q) (g := fun q => r q*(partialV D φ q)^2) (hs.2.1 p hp) (dwv.mul drv) (dr.mul (dpv.pow 2)),
      partialV_mul (f := partialV D (fun x => Real.log (Ω x))) (g := partialV D r) (hs.2.1 p hp) dwv drv,
      partialV_mul (f := r) (g := fun q => (partialV D φ q)^2) (hs.2.1 p hp) dr (dpv.pow 2),partialV_sq (hs.2.1 p hp) dpv]
    ring

/-- Graph node GT-22#higher-order-induction:
the two mixed third radius jets follow from one derivative of the radius wave
forcing, with no scalar second jet in their right-hand sides. -/
theorem gt22_radiusThird_mixed_equations {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (partialV D r)) p = Λ/2*Ω p*
      (partialU D (fun q => Real.log (Ω q)) p*r p+partialU D r p) ∧
    partialV D (partialU D (partialV D r)) p = Λ/2*Ω p*
      (partialV D (fun q => Real.log (Ω q)) p*r p+partialV D r p) := by
  have he : EqOn (partialU D (partialV D r)) (radiusForcing Λ Ω r) D := by
    intro q hq
    dsimp [radiusForcing]
    linear_combination (hs.2.2.2.2.2.2 q hq).2.1/2
  have hs2 := GtMisc.gt19_solution_two hs
  have dΩ := hs2.2.2.1.differentiableOn (by norm_num) p hp
  have dr := hs2.2.2.2.1.differentiableOn (by norm_num) p hp
  have hdA := dΩ.const_mul (Λ/2)
  constructor
  · rw [partialU_congr he hp]
    unfold radiusForcing
    rw [partialU_mul (hs2.2.1 p hp) hdA dr,
      GT03.partialU_const_mul (Λ/2) (hs2.2.1 p hp) dΩ,(gt22_lapse_derivatives hs2 hp).1]
    ring
  · rw [partialV_congr he hp]
    unfold radiusForcing
    rw [partialV_mul (hs2.2.1 p hp) hdA dr,
      GT03.partialV_const_mul (Λ/2) (hs2.2.1 p hp) dΩ,(gt22_lapse_derivatives hs2 hp).2]
    ring

/-- Graph node GT-22#higher-order-induction:
the pure third radius bounds are explicit polynomials in H1 and the newly
controlled pure second scalar/lapse jets. -/
theorem gt22_radiusThird_pure_bounds {k : ℕ} {Λ rIn C T W : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hsub : S ⊆ D)
    (hC : 0 ≤ C) (hW : 0 ≤ W) (hb : FirstOrderBound D S C Ω r φ)
    (hphi : ∀ p ∈ S, |partialU D (partialU D φ) p| ≤ T ∧ |partialV D (partialV D φ) p| ≤ T)
    (homega : ∀ p ∈ S,
      |partialU D (partialU D (fun q => Real.log (Ω q))) p| ≤ W ∧
      |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ W) :
    ∀ p ∈ S, |partialU D (partialU D (partialU D r)) p| ≤ W*C+C^2+C^3+2*C^2*T ∧
      |partialV D (partialV D (partialV D r)) p| ≤ W*C+C^2+C^3+2*C^2*T := by
  intro p hp
  have he := gt22_radiusThird_pure_equations hdev.2.2.2.2.2.1 (hsub hp)
  have hrabs : |r p| ≤ C := by
    rw [abs_of_nonneg (hdev.2.2.2.2.2.2.1 p (hsub hp)).1]
    exact hb.radius p hp
  have hpu : |partialU D φ p| ≤ C := by linarith [hb.scalarGradient p hp,abs_nonneg (partialV D φ p)]
  have hpv : |partialV D φ p| ≤ C := by linarith [hb.scalarGradient p hp,abs_nonneg (partialU D φ p)]
  have halg : ∀ a b c d e f g h : ℝ, |a| ≤ W → |b| ≤ C → |c| ≤ C → |d| ≤ C →
      |e| ≤ C → |f| ≤ C → |g| ≤ C → |h| ≤ T →
      |a*b+c*d-e*f^2-2*g*f*h| ≤ W*C+C^2+C^3+2*C^2*T := by
    intro a b c d e f g h ha hb hc hd he hf hg hh
    calc _ ≤ |a| *|b|+|c| *|d|+|e| *|f|^2+2*|g| *|f| *|h| := by
          have h1 := abs_sub (a*b+c*d-e*f^2) (2*g*f*h)
          have h2 := abs_sub (a*b+c*d) (e*f^2)
          have h3 := abs_add_le (a*b) (c*d)
          simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)] at h1 h2 h3
          linarith only [h1,h2,h3]
         _ ≤ W*C+C*C+C*C^2+2*C*C*T := by gcongr
         _ = _ := by ring
  constructor
  · rw [he.1]
    exact halg _ _ _ _ _ _ _ _ (homega p hp).1
      (hb.incomingRadius p hp) (hb.incomingLogLapse p hp) (hb.pureIncomingRadius p hp)
      (hb.incomingRadius p hp) hpu hrabs (hphi p hp).1
  · rw [he.2]
    exact halg _ _ _ _ _ _ _ _ (homega p hp).2
      (hb.outgoingRadius p hp) (hb.outgoingLogLapse p hp) (hb.pureOutgoingRadius p hp)
      (hb.outgoingRadius p hp) hpv hrabs (hphi p hp).2

/-- Graph node GT-22#higher-order-induction:
the mixed radius third jets have a polynomial bound depending only on H1. -/
theorem gt22_radiusThird_mixed_bounds {k : ℕ} {Λ rIn C : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hsub : S ⊆ D)
    (hC : 0 ≤ C) (hb : FirstOrderBound D S C Ω r φ) :
    ∀ p ∈ S,
      |partialU D (partialU D (partialV D r)) p| ≤ |Λ|/2*C*(C^2+C) ∧
      |partialV D (partialU D (partialV D r)) p| ≤ |Λ|/2*C*(C^2+C) := by
  intro p hp
  have he := gt22_radiusThird_mixed_equations hdev.2.2.2.2.2.1 (hsub hp)
  have hrabs : |r p| ≤ C := by
    rw [abs_of_nonneg (hdev.2.2.2.2.2.2.1 p (hsub hp)).1]
    exact hb.radius p hp
  have hΩabs : |Ω p| ≤ C := by
    rw [abs_of_pos ((hdev.2.2.2.2.2.1).2.2.2.2.2.1 p (hsub hp))]
    exact hb.lapse p hp
  have ha : ∀ a b : ℝ, |a| ≤ C → |b| ≤ C →
      |Λ/2*Ω p*(a*r p+b)| ≤ |Λ|/2*C*(C^2+C) := by
    intro a b ha hb
    calc _ ≤ |Λ|/2*|Ω p| *(|a| *|r p|+|b|) := by
          rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [abs_mul] using abs_add_le (a*r p) b) (by positivity)
         _ ≤ |Λ|/2*C*(C*C+C) := by gcongr
         _ = _ := by ring
  exact ⟨by rw [he.1]; exact ha _ _ (hb.incomingLogLapse p hp) (hb.incomingRadius p hp),
    by rw [he.2]; exact ha _ _ (hb.outgoingLogLapse p hp) (hb.outgoingRadius p hp)⟩

end CriticalCollapse.GtCore148
