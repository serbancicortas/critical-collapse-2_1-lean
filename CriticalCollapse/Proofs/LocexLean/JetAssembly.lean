module

public import CriticalCollapse.Proofs.LocexLean.Jets
public import CriticalCollapse.Proofs.LocexLean.JetTriangleScalar
public import CriticalCollapse.Proofs.LocexLean.JetTriangleLapse

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Finset Loc4 Loc4b
open scoped ContDiff

/-- Minimal equation/data carrier for LOCEX-JET on the source's closed triangle,
. Regularity is supplied separately for each jet order. -/
structure CentreJetEquations (a δ Λ : ℝ) (r W φ : ℝ × ℝ → ℝ) (F : ℝ → ℝ) : Prop where
  lapse_positive : ∀ q ∈ deltaJ a δ, 0 < W q
  radius_wave : ∀ p ∈ deltaJ a δ, 0 < p.1 →
    partialU (deltaJ a δ) (partialU (deltaJ a δ) r) p -
    partialV (deltaJ a δ) (partialV (deltaJ a δ) r) p = 2 * |Λ| * W p * r p
  scalar_wave : ∀ p ∈ deltaJ a δ, 0 < p.1 →
    r p*(partialU (deltaJ a δ) (partialU (deltaJ a δ) φ) p -
      partialV (deltaJ a δ) (partialV (deltaJ a δ) φ) p) +
    partialU (deltaJ a δ) r p*partialU (deltaJ a δ) φ p =
    partialV (deltaJ a δ) r p*partialV (deltaJ a δ) φ p
  lapse_wave : ∀ p ∈ deltaJ a δ, 0 < p.1 →
    partialU (deltaJ a δ) (partialU (deltaJ a δ) (fun q => Real.log (W q))) p -
    partialV (deltaJ a δ) (partialV (deltaJ a δ) (fun q => Real.log (W q))) p =
    partialV (deltaJ a δ) φ p^2-partialU (deltaJ a δ) φ p^2+2 * |Λ| * W p
  centre_data : ∀ t ∈ Icc a (a+δ), r (0,t) = 0 ∧ partialU (deltaJ a δ) r (0,t) = 1 ∧
    W (0,t) = 1 ∧ partialU (deltaJ a δ) W (0,t) = 0 ∧ φ (0,t) = F t ∧
    partialU (deltaJ a δ) φ (0,t) = 0

/-- Radius recurrence J-r, arXiv v1 L.911. -/
def RadiusJetRecursion (a δ Λ : ℝ) (r W : ℝ × ℝ → ℝ) (l : ℕ) : Prop :=
  let D := deltaJ a δ; let I := Icc a (a+δ)
  ∀ t ∈ I, centreJet D r (l+2) t =
    derivWithin (derivWithin (centreJet D r l) I) I t +
    2 * |Λ| * ∑ i ∈ range (l+1), (l.choose i : ℝ)*(centreJet D r i t*centreJet D W (l-i) t)

/-- Paper scalar recurrence J-φ, arXiv v1 L.910,
with r₂ removed using J-r at zero. The source indicator is the empty range when l=0. -/
def ScalarJetRecursion (a δ : ℝ) (r φ : ℝ × ℝ → ℝ) (l : ℕ) : Prop :=
  let D := deltaJ a δ; let I := Icc a (a+δ)
  ∀ t ∈ I, (l+2 : ℝ)*centreJet D φ (l+2) t =
    (l+1 : ℝ)*derivWithin (derivWithin (centreJet D φ l) I) I t -
    ∑ i ∈ range l, ((l+1).choose i : ℝ)*
      (centreJet D r (l+1-i) t*(centreJet D φ (i+2) t -
        derivWithin (derivWithin (centreJet D φ i) I) I t) +
      centreJet D r (l+2-i) t*centreJet D φ (i+1) t -
      derivWithin (centreJet D r (l+1-i)) I t*derivWithin (centreJet D φ i) I t)

/-- Graph node LOCEX-JET, J-r: the source equation/data
carrier supplies the radius recursion at exactly the finite regularities stated by the node. -/
theorem locexJet_radius_fromEquations {a δ Λ : ℝ} (hδ : 0 < δ)
    {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ} (h : CentreJetEquations a δ Λ r W φ F)
    (l : ℕ) (hr : ContDiffOn ℝ (l+2 : ℕ) r (deltaJ a δ))
    (hW : ContDiffOn ℝ l W (deltaJ a δ)) : RadiusJetRecursion a δ Λ r W l :=
  locexJet_radius hδ l hr hW h.radius_wave

/-- Graph node LOCEX-JET, J-φ with J-r at zero: r₂ is proved zero and removed from the exact scalar trace recursion.
The only lapse regularity used is the C⁰ premise of the separately invoked J-r at zero. -/
theorem locexJet_scalar_paper {a δ Λ : ℝ} (hδ : 0 < δ)
    {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ} (h : CentreJetEquations a δ Λ r W φ F)
    (l : ℕ) (hr : ContDiffOn ℝ (l+2 : ℕ) r (deltaJ a δ))
    (hφ : ContDiffOn ℝ (l+3 : ℕ) φ (deltaJ a δ))
    (hW : ContinuousOn W (deltaJ a δ)) : ScalarJetRecursion a δ r φ l := by
  have hc : ∀ t ∈ Icc a (a+δ), r (0,t) = 0 ∧ partialU (deltaJ a δ) r (0,t) = 1 :=
    fun t ht => ⟨(h.centre_data t ht).1,(h.centre_data t ht).2.1⟩
  have he := locexJet_scalar hδ l hr hφ h.scalar_wave hc
  have htwo := locexJet_radius_two hδ (hr.of_le (by exact_mod_cast (by omega : 2 ≤ l+2)))
    hW h.radius_wave (fun t ht => (h.centre_data t ht).1)
  intro t ht
  have ht' := he t ht
  rw [htwo t ht] at ht'
  simpa only [mul_zero,zero_mul,sub_zero] using ht'

/-- Graph node LOCEX-JET, smooth all-order specialization: one smooth source-triangle solution satisfies J-r and the paper's
J-φ for every l. No assertion about all orders is made for a merely finite C^k solution. -/
theorem locexJet_smooth_radius_scalar {a δ Λ : ℝ} (hδ : 0 < δ)
    {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ} (h : CentreJetEquations a δ Λ r W φ F)
    (hr : ContDiffOn ℝ ∞ r (deltaJ a δ)) (hW : ContDiffOn ℝ ∞ W (deltaJ a δ))
    (hφ : ContDiffOn ℝ ∞ φ (deltaJ a δ)) :
    ∀ l : ℕ, RadiusJetRecursion a δ Λ r W l ∧ ScalarJetRecursion a δ r φ l := by
  intro l
  exact ⟨locexJet_radius_fromEquations hδ h l (hr.of_le (by simp)) (hW.of_le (by simp)),
    locexJet_scalar_paper hδ h l (hr.of_le (by simp)) (hφ.of_le (by simp)) hW.continuousOn⟩


/-- J-W in within-domain field jets at Γ,.
The temporal field jets agree with derivatives of the centre traces by
locexJet_trace_derivWithin/locexJet_trace_second; jetProduct is the iterated
binomial expansion of the paper's multinomial sums. -/
def LapseJetFieldRecursion (a δ Λ : ℝ) (W φ : ℝ × ℝ → ℝ) (l : ℕ) : Prop :=
  let D := deltaJ a δ
  ∀ t ∈ Icc a (a+δ), (partialU D)^[l+2] W (0,t) =
    -(∑ i ∈ range l, (l.choose i : ℝ)*((partialU D)^[l-i] W (0,t)*(partialU D)^[i+2] W (0,t))) +
    (∑ i ∈ range (l+1), (l.choose i : ℝ)*
      ((partialU D)^[l-i] W (0,t)*partialV D (partialV D ((partialU D)^[i] W)) (0,t) +
      (partialU D)^[l-i+1] W (0,t)*(partialU D)^[i+1] W (0,t) -
      partialV D ((partialU D)^[l-i] W) (0,t)*partialV D ((partialU D)^[i] W) (0,t))) +
    jetProduct (jetProduct (radialSequence D W (0,t)) (radialSequence D W (0,t)))
      (jetProduct (radialSequence D (partialV D φ) (0,t)) (radialSequence D (partialV D φ) (0,t))) l -
    jetProduct (jetProduct (radialSequence D W (0,t)) (radialSequence D W (0,t)))
      (jetProduct (radialSequence D (partialU D φ) (0,t)) (radialSequence D (partialU D φ) (0,t))) l +
    2 * |Λ| * jetProduct (jetProduct (radialSequence D W (0,t)) (radialSequence D W (0,t)))
      (radialSequence D W (0,t)) l

/-- Graph node LOCEX-JET, J-W:
the source equations and the explicit finite regularities W C^(l+2), φ C^(l+1)
imply the full lapse field-jet recursion on the original triangle. -/
theorem locexJet_lapse_fromEquations {a δ Λ : ℝ} (hδ : 0 < δ)
    {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ} (h : CentreJetEquations a δ Λ r W φ F)
    (l : ℕ) (hW : ContDiffOn ℝ (l+2 : ℕ) W (deltaJ a δ))
    (hφ : ContDiffOn ℝ (l+1 : ℕ) φ (deltaJ a δ)) :
    LapseJetFieldRecursion a δ Λ W φ l := by
  intro t ht
  let D := deltaJ a δ
  have hp : ((0 : ℝ),t) ∈ D :=
    ⟨le_rfl,by linarith,by simpa using ht.1,by simpa using ht.2⟩
  have hpoly := locexJet_lapse_polynomial_triangle hδ
    (hW.of_le (by exact_mod_cast (by omega : 2 ≤ l+2)))
    (hφ.of_le (by exact_mod_cast (by omega : 1 ≤ l+1))) h.lapse_positive h.lapse_wave
  exact locexJet_lapse_field (uniqueDiffOn_deltaJ a hδ) (subset_closure_interior_deltaJ a hδ)
    l hW hφ hpoly hp (h.centre_data t ht).2.2.1

/-- Graph node LOCEX-JET, smooth specialization:
a smooth source-triangle solution satisfies all three recursions at every order.
Polynomial determination of the jets is a separate remaining induction. -/
theorem locexJet_smooth_recursions {a δ Λ : ℝ} (hδ : 0 < δ)
    {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ} (h : CentreJetEquations a δ Λ r W φ F)
    (hr : ContDiffOn ℝ ∞ r (deltaJ a δ)) (hW : ContDiffOn ℝ ∞ W (deltaJ a δ))
    (hφ : ContDiffOn ℝ ∞ φ (deltaJ a δ)) :
    ∀ l : ℕ, RadiusJetRecursion a δ Λ r W l ∧ ScalarJetRecursion a δ r φ l ∧
      LapseJetFieldRecursion a δ Λ W φ l := by
  intro l
  obtain ⟨hR,hP⟩ := locexJet_smooth_radius_scalar hδ h hr hW hφ l
  exact ⟨hR,hP,locexJet_lapse_fromEquations hδ h l (hW.of_le (by simp)) (hφ.of_le (by simp))⟩

end CriticalCollapse.LocexLean
