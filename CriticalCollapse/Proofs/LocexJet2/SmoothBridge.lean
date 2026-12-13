module

public import CriticalCollapse.Proofs.LocexJet2.GeneralK
public import CriticalCollapse.Proofs.LocexJet2.PolynomialExport

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Finset LocexLean
open scoped ContDiff

/-- Graph node LOCEX-JET: the datum of a
smooth general-K solution is smooth on the centre interval. This follows by trace
restriction and does not assume any globally smooth extension of the datum. -/
theorem locexJet_datum_smooth_generalK {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hK : ContainsCentreStrip K I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations K I Λ r W φ F) (hφ : ContDiffOn ℝ ∞ φ K) :
    ContDiffOn ℝ ∞ F I := by
  have hs := locexJet_centreNeighbourhood_subset K I
  have hd := locexJet_centreDomain hK
  have hline : ContDiffOn ℝ ∞ (fun t : ℝ => ((0 : ℝ),t)) I :=
    contDiffOn_const.prodMk contDiffOn_id
  exact ((hφ.mono hs).comp hline hd.centre_mem).congr
    (fun t ht => (h.centre_data t ht).2.2.2.2.1.symm)

/-- The actual smooth centre trace system of a source solution on general K,
. Every recurrence field is proved by the
finite general-K theorem; none is imposed as an additional solution premise. -/
noncomputable def jetSystemOfGeneralK {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hK : ContainsCentreStrip K I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations K I Λ r W φ F)
    (hr : ContDiffOn ℝ ∞ r K) (hW : ContDiffOn ℝ ∞ W K)
    (hφ : ContDiffOn ℝ ∞ φ K) : JetSystem := by
  have hl := locexJet_equations_on_centreDomain hK h
    (hr.differentiableOn (by simp)) (hW.differentiableOn (by simp))
    (hφ.differentiableOn (by simp))
  have hj := locexJet_centreDomain_jets hK
  refine {
    Λ := Λ, I := I, F := F
    unique_interval := hK.interval_open.uniqueDiffOn
    datum_smooth := locexJet_datum_smooth_generalK hK h hφ
    R := centreJet (radialDomain K) r
    W := centreJet (radialDomain K) W
    P := centreJet (radialDomain K) φ
    radius_zero := ?_
    radius_one := ?_
    lapse_zero := ?_
    lapse_one := ?_
    scalar_zero := ?_
    scalar_one := ?_
    radius_rec := fun l => (locexJet_smooth_generalK hK h hr hW hφ l).1
    lapse_rec := fun l => (locexJet_smooth_generalK hK h hr hW hφ l).2.1
    scalar_rec := fun l => (locexJet_smooth_generalK hK h hr hW hφ l).2.2 }
  · intro t ht
    exact (h.centre_data t ht).1
  · intro t ht
    rw [← hj r 1 ht]
    exact (hl.centre_data t ht).2.1
  · intro t ht
    exact (h.centre_data t ht).2.2.1
  · intro t ht
    rw [← hj W 1 ht]
    exact (hl.centre_data t ht).2.2.2.1
  · intro t ht
    exact (h.centre_data t ht).2.2.2.2.1
  · intro t ht
    rw [← hj φ 1 ht]
    exact (hl.centre_data t ht).2.2.2.2.2

/-- Evaluation of the universal rational jet polynomial,.
Variable 0 means |Λ|; positive variable k means the k-th within-I derivative of F. -/
noncomputable def evaluateCentrePolynomial (p : MvPolynomial ℕ ℚ) (Λ : ℝ)
    (I : Set ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  MvPolynomial.eval₂ (algebraMap ℚ ℝ)
    (fun k => if k = 0 then |Λ| else iteratedDerivWithin k F I t) p

/-- Graph node LOCEX-JET, J-det:
the same rational polynomials work for every smooth solution on every admissible
general K and open centre interval. Their variable indices are bounded by n,
and positive scalar jets do not use the undifferentiated datum F. -/
theorem locexJet_generalK_polynomial_determination (n : ℕ) :
    ∃ pR pW pP : MvPolynomial ℕ ℚ,
      (∀ k ∈ pR.vars, k ≤ n) ∧ (∀ k ∈ pW.vars, k ≤ n) ∧
      (∀ k ∈ pP.vars, k ≤ n) ∧
      ∀ {K : Set (ℝ × ℝ)} {I : Set ℝ} (_hK : ContainsCentreStrip K I)
        {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
        (_h : CentreJetEquations K I Λ r W φ F)
        (_hr : ContDiffOn ℝ ∞ r K) (_hW : ContDiffOn ℝ ∞ W K)
        (_hφ : ContDiffOn ℝ ∞ φ K),
        EqOn (centreJet (radialDomain K) r n) (evaluateCentrePolynomial pR Λ I F) I ∧
        EqOn (centreJet (radialDomain K) W n) (evaluateCentrePolynomial pW Λ I F) I ∧
        (0 < n → EqOn (centreJet (radialDomain K) φ n)
          (evaluateCentrePolynomial pP Λ I F) I) := by
  obtain ⟨pR,pW,pP,hR,hW,hP,he⟩ := locexJet_rational_polynomial_determination n
  refine ⟨pR,pW,pP,hR,hW,hP,?_⟩
  intro K I hK Λ r W φ F h hr hW hφ
  exact he (jetSystemOfGeneralK hK h hr hW hφ)

end CriticalCollapse.LocexJet2
