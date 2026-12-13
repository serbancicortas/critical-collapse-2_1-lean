module

public import CriticalCollapse.Proofs.GtMisc.Uniform
public import CriticalCollapse.Proofs.GGGou2.FormalRelations

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set GtMisc DoubleNull GGGou2

/-- Graph node GT-22#higher-order-induction:
the wave equation supplies both mixed radius second derivatives from the
first-order bound, on an arbitrary past subset of the development. -/
theorem gt22_radiusMixed_bound {k : ℕ} {Λ rIn C : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hsub : S ⊆ D)
    (hC : 0 ≤ C) (hb : FirstOrderBound D S C Ω r φ) :
    ∀ p ∈ S, |partialU D (partialV D r) p| ≤ |Λ|/2*C^2 ∧
      |partialV D (partialU D r) p| ≤ |Λ|/2*C^2 := by
  intro p hp
  have hs := hdev.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by
    exact_mod_cast (show 2 ≤ k+1 by have hk := hs.1; omega))
  have he : partialU D (partialV D r) p = Λ/2*Ω p*r p := by
    linear_combination (hs.2.2.2.2.2.2 p (hsub hp)).2.1 / 2
  have hrabs : |r p| ≤ C := by
    rw [abs_of_nonneg (hdev.2.2.2.2.2.2.1 p (hsub hp)).1]
    exact hb.radius p hp
  have hΩabs : |Ω p| ≤ C := by
    rw [abs_of_pos (hs.2.2.2.2.2.1 p (hsub hp))]
    exact hb.lapse p hp
  have hh : |partialU D (partialV D r) p| ≤ |Λ|/2*C^2 := by
    rw [he,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc |Λ| / 2 * |Ω p| * |r p| ≤ |Λ|/2*C*C := by gcongr
         _ = _ := by ring
  exact ⟨hh,by rw [← partialU_partialV_comm hr2 hs.2.1 (hsub hp)
    (mem_closure_interior_of_isDevelopment hdev (hsub hp))]; exact hh⟩

/-- Graph node GT-22#higher-order-induction:
the actual base H₁, including all radius derivative words through order two.
The bound is an explicit expression in the landed first-order constant. -/
theorem gt22_induction_base_of_firstOrder {k : ℕ} {Λ rIn C : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hsub : S ⊆ D)
    (hC : 0 ≤ C) (hb : FirstOrderBound D S C Ω r φ) :
    (∀ w : List Bool, w.length ≤ 1 → ∀ p ∈ S,
      |wordPartial D w φ p| ≤ C ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ C) ∧
    (∀ w : List Bool, w.length ≤ 2 → ∀ p ∈ S,
      |wordPartial D w r p| ≤ C+|Λ|/2*C^2) := by
  have hm := gt22_radiusMixed_bound hdev hsub hC hb
  have hCbig : C ≤ C+|Λ|/2*C^2 := le_add_of_nonneg_right (by positivity)
  constructor
  · intro w hw p hp
    cases w with
    | nil => exact ⟨hb.scalarValue p hp,hb.logLapse p hp⟩
    | cons d w =>
      have hw0 : w=[] := List.length_eq_zero_iff.mp (by simpa using hw)
      subst w
      cases d
      · exact ⟨by simpa [wordPartial] using
          (show |partialV D φ p| ≤ C by
            linarith [hb.scalarGradient p hp,abs_nonneg (partialU D φ p)]),
          by simpa [wordPartial] using hb.outgoingLogLapse p hp⟩
      · exact ⟨by simpa [wordPartial] using
          (show |partialU D φ p| ≤ C by
            linarith [hb.scalarGradient p hp,abs_nonneg (partialV D φ p)]),
          by simpa [wordPartial] using hb.incomingLogLapse p hp⟩
  · intro w hw p hp
    cases w with
    | nil =>
      change |r p| ≤ _
      rw [abs_of_nonneg (hdev.2.2.2.2.2.2.1 p (hsub hp)).1]
      exact (hb.radius p hp).trans hCbig
    | cons d w =>
      cases w with
      | nil => cases d
                    <;> simp only [wordPartial]
                    <;> first | exact (hb.outgoingRadius p hp).trans hCbig
                              | exact (hb.incomingRadius p hp).trans hCbig
      | cons e w =>
        have hw0 : w=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hw; omega)
        subst w
        cases d <;> cases e <;> simp only [wordPartial]
        · exact (hb.pureOutgoingRadius p hp).trans hCbig
        · exact (hm p hp).2.trans (by linarith)
        · exact (hm p hp).1.trans (by linarith)
        · exact (hb.pureIncomingRadius p hp).trans hCbig

/-- Graph node GT-22#higher-order-induction:
the base H₁ under exactly the node setting. Constants use only the boundary
controls E,c, |Lambda|, the lower radius and rectangle lengths; no interior
jet-size assumption is added. -/
theorem gt22_induction_base {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ r₀ : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hr₀ : 0 < r₀) (hr : ∀ p ∈ S, r₀ ≤ r p) :
    ∃ E > 0, ∃ c > 0, EdgeControl D u₁ u₂ v₁ v₂ E c Ω r φ ∧
      let C := firstOrderConstant Λ r₀ (u₂-u₁) (v₂-v₁) E c
      (∀ w : List Bool, w.length ≤ 1 → ∀ p ∈ S,
        |wordPartial D w φ p| ≤ C ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ C) ∧
      (∀ w : List Bool, w.length ≤ 2 → ∀ p ∈ S,
        |wordPartial D w r p| ≤ C+|Λ|/2*C^2) := by
  obtain ⟨E,hE,c,hc,HE,hC,hb⟩ := gt22_firstOrder_constantScope hdev hΛ H hu hv hr₀ hr
  exact ⟨E,hE,c,hc,HE,gt22_induction_base_of_firstOrder hdev
    (fun _ hp => (H.subset hp).2) hC.le hb⟩

/-- Graph node GT-22#higher-order-induction:
the mixed scalar and lapse second derivatives already have uniform bounds
from H₁ and the radius gap. These are the mixed part of the next induction step. -/
theorem gt22_mixedSecond_bounds {k : ℕ} {Λ rIn r₀ C : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hsub : S ⊆ D)
    (hr₀ : 0 < r₀) (hr : ∀ p ∈ S, r₀ ≤ r p)
    (hC : 0 ≤ C) (hb : FirstOrderBound D S C Ω r φ) :
    ∀ p ∈ S,
      |partialU D (partialV D φ) p| ≤ C/(2*r₀)*C ∧
      |partialV D (partialU D φ) p| ≤ C/(2*r₀)*C ∧
      |partialU D (partialV D (fun q => Real.log (Ω q))) p| ≤ C^2+|Λ|/2*C ∧
      |partialV D (partialU D (fun q => Real.log (Ω q))) p| ≤ C^2+|Λ|/2*C := by
  intro p hp
  have hs := hdev.2.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)
  have hω2 : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    (hs.2.2.1.of_le (by exact_mod_cast hs.1)).log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hφ := (gt22_scalarMixed_bound hdev hsub hr₀ hC hr
    hb.incomingRadius hb.outgoingRadius p hp).trans
      (mul_le_mul_of_nonneg_left (hb.scalarGradient p hp) (by positivity))
  have hω : |partialU D (partialV D (fun q => Real.log (Ω q))) p| ≤ C^2+|Λ|/2*C := by
    have he : partialU D (partialV D (fun q => Real.log (Ω q))) p =
        -(partialU D φ p*partialV D φ p)+Λ/2*Ω p := by
      linear_combination (hs.2.2.2.2.2.2 p (hsub hp)).2.2.1/2
    have hPU : |partialU D φ p| ≤ C := by linarith [hb.scalarGradient p hp,abs_nonneg (partialV D φ p)]
    have hPV : |partialV D φ p| ≤ C := by linarith [hb.scalarGradient p hp,abs_nonneg (partialU D φ p)]
    rw [he]
    calc _ ≤ |partialU D φ p| *|partialV D φ p|+|Λ|/2*Ω p := by
          simpa only [abs_neg,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
            abs_of_pos (hs.2.2.2.2.2.1 p (hsub hp))] using
            abs_add_le (-(partialU D φ p*partialV D φ p)) (Λ/2*Ω p)
         _ ≤ C*C+|Λ|/2*C := by gcongr; exact hb.lapse p hp
         _ = _ := by ring
  have hcl := mem_closure_interior_of_isDevelopment hdev (hsub hp)
  exact ⟨hφ,by rwa [← partialU_partialV_comm hφ2 hs.2.1 (hsub hp) hcl],hω,
    by rwa [← partialU_partialV_comm hω2 hs.2.1 (hsub hp) hcl]⟩

end CriticalCollapse.GtCore148
