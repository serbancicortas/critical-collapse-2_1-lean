module

public import CriticalCollapse.Proofs.GtCore148.HigherTransport
public import CriticalCollapse.Proofs.GtCore148.LapseFirst

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set GtMisc DoubleNull CtxHol

/-- Graph node GT-22#higher-order-induction:
one derivative of the lapse wave source is controlled by first-order fields
and the scalar second jet. No third scalar derivative is present. -/
theorem gt22_lapseSource_derivatives {k : ℕ} {Λ : ℝ} {D S : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hsub : S ⊆ D) {C P T : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hb : FirstOrderBound D S C Ω r φ)
    (hMixed : ∀ p ∈ S, |partialU D (partialV D φ) p| ≤ P ∧
      |partialV D (partialU D φ) p| ≤ P)
    (hPure : ∀ p ∈ S, |partialU D (partialU D φ) p| ≤ T ∧
      |partialV D (partialV D φ) p| ≤ T) :
    ∀ p ∈ S,
      |partialU D (omegaForcing Λ D Ω φ) p| ≤ T*C+C*P+|Λ|/2*C^2 ∧
      |partialV D (omegaForcing Λ D Ω φ) p| ≤ T*C+C*P+|Λ|/2*C^2 := by
  intro p hp
  have hk2 : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hs.1
  have hφ2 := hs.2.2.2.2.1.of_le hk2
  have dU := differentiableWithinAt_partialU hφ2 hs.2.1 (hsub hp)
  have dV := differentiableWithinAt_partialV hφ2 hs.2.1 (hsub hp)
  have dΩ := (hs.2.2.1.of_le hk2).differentiableOn (by norm_num) p (hsub hp)
  have hs2 := GtMisc.gt19_solution_two hs
  have hdu := (dU.hasFDerivWithinAt.mul dV.hasFDerivWithinAt).neg.add
    (dΩ.hasFDerivWithinAt.const_mul (Λ/2))
  have eu : partialU D (omegaForcing Λ D Ω φ) p =
      -(partialU D (partialU D φ) p*partialV D φ p+
        partialU D φ p*partialU D (partialV D φ) p)+Λ/2*partialU D Ω p := by
    have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) (hdu.fderivWithin (hs.2.1 p (hsub hp)))
    change partialU D (omegaForcing Λ D Ω φ) p =
      -(partialU D φ p*partialU D (partialV D φ) p+
        partialV D φ p*partialU D (partialU D φ) p)+Λ/2*partialU D Ω p at he
    linear_combination he
  have ev : partialV D (omegaForcing Λ D Ω φ) p =
      -(partialV D (partialU D φ) p*partialV D φ p+
        partialU D φ p*partialV D (partialV D φ) p)+Λ/2*partialV D Ω p := by
    have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (hdu.fderivWithin (hs.2.1 p (hsub hp)))
    change partialV D (omegaForcing Λ D Ω φ) p =
      -(partialU D φ p*partialV D (partialV D φ) p+
        partialV D φ p*partialV D (partialU D φ) p)+Λ/2*partialV D Ω p at he
    linear_combination he
  have hPU : |partialU D φ p| ≤ C := by linarith [hb.scalarGradient p hp,abs_nonneg (partialV D φ p)]
  have hPV : |partialV D φ p| ≤ C := by linarith [hb.scalarGradient p hp,abs_nonneg (partialU D φ p)]
  have hΩ : |Ω p| ≤ C := by rw [abs_of_pos (hs.2.2.2.2.2.1 p (hsub hp))]; exact hb.lapse p hp
  have hΩu : |partialU D Ω p| ≤ C^2 := by
    rw [(gt22_lapse_derivatives hs2 (hsub hp)).1,abs_mul]
    nlinarith [mul_le_mul hΩ (hb.incomingLogLapse p hp) (abs_nonneg _) hC]
  have hΩv : |partialV D Ω p| ≤ C^2 := by
    rw [(gt22_lapse_derivatives hs2 (hsub hp)).2,abs_mul]
    nlinarith [mul_le_mul hΩ (hb.outgoingLogLapse p hp) (abs_nonneg _) hC]
  have hUU := (hPure p hp).1
  have hVV := (hPure p hp).2
  have hUV := (hMixed p hp).1
  have hVU := (hMixed p hp).2
  have htri : ∀ a b c d e : ℝ,
      |-(a*b+c*d)+Λ/2*e| ≤ |a| *|b|+|c| *|d|+|Λ|/2*|e| := by
    intro a b c d e
    have h1 := abs_add_le (-(a*b+c*d)) (Λ/2*e)
    have h2 := abs_add_le (a*b) (c*d)
    simp only [abs_neg,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h1 h2
    linarith only [h1,h2]
  constructor
  · rw [eu]
    exact (htri _ _ _ _ _).trans (by gcongr)
  · rw [ev]
    calc _ ≤ |partialV D (partialU D φ) p| * |partialV D φ p|+
          |partialU D φ p| * |partialV D (partialV D φ) p|+|Λ|/2*|partialV D Ω p| := htri _ _ _ _ _
         _ ≤ P*C+C*T+|Λ|/2*C^2 := by gcongr
         _ = _ := by ring

/-- Graph node GT-22#higher-order-induction:
a C3-or-better development has pure second lapse bounds from its edge second
lapse jets and the proved scalar second-jet bounds, on the original past set.
The k=2 top-order case requires the Volterra identity instead of this C3 calculus. -/
theorem gt22_lapseSecond_past {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ C P T A : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hk : 3 ≤ k)
    (H : RectanglePast D S u₁ u₂ v₁ v₂)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hb : FirstOrderBound D S C Ω r φ)
    (hMixed : ∀ p ∈ S, |partialU D (partialV D φ) p| ≤ P ∧ |partialV D (partialU D φ) p| ≤ P)
    (hPure : ∀ p ∈ S, |partialU D (partialU D φ) p| ≤ T ∧ |partialV D (partialV D φ) p| ≤ T)
    (hEdge : ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
      |partialU D (partialU D (fun q => Real.log (Ω q))) p| ≤ A ∧
      |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ A) :
    ∀ p ∈ S,
      |partialU D (partialU D (fun q => Real.log (Ω q))) p| ≤ A+(v₂-v₁)*(T*C+C*P+|Λ|/2*C^2) ∧
      |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ A+(u₂-u₁)*(T*C+C*P+|Λ|/2*C^2) := by
  let ω := fun q => Real.log (Ω q)
  let B := T*C+C*P+|Λ|/2*C^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs := hdev.2.2.2.2.2.1
  have hω3 : ContDiffOn ℝ 3 ω D :=
    (hs.2.2.1.of_le (by exact_mod_cast hk)).log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hω2 := hω3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hωu2 : ContDiffOn ℝ 2 (partialU D ω) D := contDiffOn_partialU hω3 hs.2.1
  have hωv2 : ContDiffOn ℝ 2 (partialV D ω) D := contDiffOn_partialV hω3 hs.2.1
  have hcl : D ⊆ closure (interior D) := fun _ hp => mem_closure_interior_of_isDevelopment hdev hp
  have hforce : EqOn (partialU D (partialV D ω)) (omegaForcing Λ D Ω φ) D := by
    intro p hp
    dsimp [omegaForcing,ω]
    linear_combination (hs.2.2.2.2.2.2 p hp).2.2.1/2
  have hcomm : EqOn (partialV D (partialU D ω)) (partialU D (partialV D ω)) D :=
    fun p hp => (partialU_partialV_comm hω2 hs.2.1 hp (hcl hp)).symm
  have hdb := gt22_lapseSource_derivatives hs (fun _ hp => (H.subset hp).2) hC hP hT hb hMixed hPure
  have hbu : ∀ p ∈ S, |partialU D (partialV D (partialU D ω)) p| ≤ B := by
    intro p hp
    rw [partialU_congr hcomm (H.subset hp).2,partialU_congr hforce (H.subset hp).2]
    exact (hdb p hp).1
  have hbv : ∀ p ∈ S, |partialU D (partialV D (partialV D ω)) p| ≤ B := by
    intro p hp
    rw [partialU_partialV_comm hωv2 hs.2.1 (H.subset hp).2 (hcl (H.subset hp).2),
      partialV_congr hforce (H.subset hp).2]
    exact (hdb p hp).2
  intro p hp
  have hpR := (H.subset hp).1
  exact ⟨(gt22_partialU_bound hdev H hωu2 hB hbu hp).trans
      (add_le_add (hEdge (p.1,v₁) (Or.inr ⟨hpR.1,rfl⟩)).1 le_rfl),
    (gt22_partialV_bound hdev H hωv2 hB hbv hp).trans
      (add_le_add (hEdge (u₁,p.2) (Or.inl ⟨rfl,hpR.2⟩)).2 le_rfl)⟩

end CriticalCollapse.GtCore148
