module

public import CriticalCollapse.Proofs.LocexJet2.EquationTransfer
public import CriticalCollapse.Proofs.LocexJet2.RecursionTransfer

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Finset Loc4 Loc4b LocexLean
open scoped ContDiff

/-- The exact finite scalar recursion, including the reviewed r₂ correction,
. Its finite premises do not include a lapse regularity. -/
def ScalarJetCorrectedRecursion (D : Set (ℝ × ℝ)) (I : Set ℝ)
    (r φ : ℝ × ℝ → ℝ) (l : ℕ) : Prop :=
  ∀ t ∈ I, (l+2 : ℝ)*centreJet D φ (l+2) t =
    (l+1 : ℝ)*derivWithin (derivWithin (centreJet D φ l) I) I t -
    (l+1 : ℝ)*centreJet D r 2 t*centreJet D φ (l+1) t -
    ∑ i ∈ range l, ((l+1).choose i : ℝ)*
      (centreJet D r (l+1-i) t*(centreJet D φ (i+2) t -
        derivWithin (derivWithin (centreJet D φ i) I) I t) +
      centreJet D r (l+2-i) t*centreJet D φ (i+1) t -
      derivWithin (centreJet D r (l+1-i)) I t*derivWithin (centreJet D φ i) I t)

/-- Graph node LOCEX-JET: the corrected scalar
recursion is unchanged on domains with identical centre jets. -/
theorem locexJet_scalar_corrected_transfer {D E : Set (ℝ × ℝ)} {I : Set ℝ}
    (he : ∀ f : ℝ × ℝ → ℝ, ∀ i : ℕ, EqOn (centreJet D f i) (centreJet E f i) I)
    {r φ : ℝ × ℝ → ℝ} {l : ℕ} (h : ScalarJetCorrectedRecursion D I r φ l) :
    ScalarJetCorrectedRecursion E I r φ l := by
  intro t ht
  have hJ := fun f i => he f i ht
  have hT := fun f i => locexJet_trace_congr he f i ht
  have hTT := fun f i => locexJet_trace_second_congr he f i ht
  simpa only [hJ,hT,hTT] using h t ht

/-- Graph node LOCEX-JET, J-r:
the general-K radius recursion holds at exactly r C^(l+2), W C^l, with physical
one-sided centre jets and actual within-I temporal derivatives. -/
theorem locexJet_radius_generalK {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hK : ContainsCentreStrip K I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations K I Λ r W φ F) (l : ℕ)
    (hr : ContDiffOn ℝ (l+2 : ℕ) r K) (hW : ContDiffOn ℝ l W K) :
    RadiusJetRecursion (radialDomain K) I Λ r W l := by
  have hs := locexJet_centreNeighbourhood_subset K I
  exact locexJet_radius_recursion_transfer (locexJet_centreDomain_jets hK)
    (locexJet_radius_domain (locexJet_centreDomain hK) l (hr.mono hs) (hW.mono hs)
      (locexJet_centreDomain_radius_wave h))

/-- Graph node LOCEX-JET, J-W:
the general-K lapse recursion holds at exactly W C^(l+2), φ C^(l+1),
without imposing any radius regularity. -/
theorem locexJet_lapse_generalK {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hK : ContainsCentreStrip K I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations K I Λ r W φ F) (l : ℕ)
    (hW : ContDiffOn ℝ (l+2 : ℕ) W K) (hφ : ContDiffOn ℝ (l+1 : ℕ) φ K) :
    LapseJetTraceRecursion (radialDomain K) I Λ W φ l := by
  have hs := locexJet_centreNeighbourhood_subset K I
  exact locexJet_lapse_recursion_transfer (locexJet_centreDomain_jets hK)
    (locexJet_lapse_domain_of_equations (locexJet_centreDomain hK)
      (fun p hp => h.lapse_positive p (hs hp)) (locexJet_centreDomain_lapse_wave h)
      (fun t ht => (h.centre_data t ht).2.2.1) l (hW.mono hs) (hφ.mono hs))

/-- Graph node LOCEX-JET, J-φ:
the reviewed general-K scalar recursion holds at exactly r C^(l+2), φ C^(l+3).
The r₂ term is retained until J-r at zero is separately invoked. -/
theorem locexJet_scalar_generalK {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hK : ContainsCentreStrip K I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations K I Λ r W φ F) (l : ℕ)
    (hr : ContDiffOn ℝ (l+2 : ℕ) r K) (hφ : ContDiffOn ℝ (l+3 : ℕ) φ K) :
    ScalarJetCorrectedRecursion (radialDomain K) I r φ l := by
  have hs := locexJet_centreNeighbourhood_subset K I
  have hd := locexJet_centreDomain hK
  apply locexJet_scalar_corrected_transfer (locexJet_centreDomain_jets hK)
  apply locexJet_scalar_domain hd l (hr.mono hs) (hφ.mono hs)
    (locexJet_centreDomain_scalar_wave h)
  intro t ht
  refine ⟨(h.centre_data t ht).1,?_⟩
  change dirD _ (1,0) r (0,t) = 1
  rw [locexJet_dirD_subset hs hd.unique_diff (1,0)
    (hr.differentiableOn (by exact_mod_cast (by omega : l+2 ≠ 0))) (hd.centre_mem t ht)]
  exact (h.centre_data t ht).2.1

/-- Graph node LOCEX-JET: r₂=0 follows
on the full general-K centre interval from the zero-order radius recursion. -/
theorem locexJet_radius_two_generalK {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hK : ContainsCentreStrip K I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations K I Λ r W φ F)
    (hr : ContDiffOn ℝ 2 r K) (hW : ContinuousOn W K) :
    ∀ t ∈ I, centreJet (radialDomain K) r 2 t = 0 := by
  intro t ht
  have he := locexJet_radius_generalK hK h 0 hr (contDiffOn_zero.mpr hW) t ht
  have hz : ∀ s ∈ I, centreJet (radialDomain K) r 0 s = 0 :=
    fun s hs => (h.centre_data s hs).1
  rw [locexJet_second_of_constant hz ht] at he
  simpa [centreJet,(h.centre_data t ht).1] using he

/-- Graph node LOCEX-JET: invoking
J-r at zero removes the r₂ correction and recovers the paper's scalar formula. -/
theorem locexJet_scalar_paper_generalK {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hK : ContainsCentreStrip K I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations K I Λ r W φ F) (l : ℕ)
    (hr : ContDiffOn ℝ (l+2 : ℕ) r K) (hφ : ContDiffOn ℝ (l+3 : ℕ) φ K)
    (hW : ContinuousOn W K) : ScalarJetRecursion (radialDomain K) I r φ l := by
  have he := locexJet_scalar_generalK hK h l hr hφ
  have htwo := locexJet_radius_two_generalK hK h
    (hr.of_le (by exact_mod_cast (by omega : 2 ≤ l+2))) hW
  intro t ht
  have he' := he t ht
  rw [htwo t ht] at he'
  simpa only [mul_zero,zero_mul,sub_zero] using he'

/-- Graph node LOCEX-JET: a smooth solution on
any source general K satisfies all three paper trace recursions at every order. -/
theorem locexJet_smooth_generalK {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hK : ContainsCentreStrip K I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations K I Λ r W φ F)
    (hr : ContDiffOn ℝ ∞ r K) (hW : ContDiffOn ℝ ∞ W K)
    (hφ : ContDiffOn ℝ ∞ φ K) (l : ℕ) :
    RadiusJetRecursion (radialDomain K) I Λ r W l ∧
      LapseJetTraceRecursion (radialDomain K) I Λ W φ l ∧
      ScalarJetRecursion (radialDomain K) I r φ l := by
  exact ⟨locexJet_radius_generalK hK h l (hr.of_le (by simp)) (hW.of_le (by simp)),
    locexJet_lapse_generalK hK h l (hW.of_le (by simp)) (hφ.of_le (by simp)),
    locexJet_scalar_paper_generalK hK h l (hr.of_le (by simp)) (hφ.of_le (by simp)) hW.continuousOn⟩

end CriticalCollapse.LocexJet2
