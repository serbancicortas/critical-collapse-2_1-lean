module

public import CriticalCollapse.Proofs.LocexJet3.Recursions

@[expose] public section

namespace CriticalCollapse.LocexJet3

open Set Finset Filter Topology LocexLean LocexJet2 Loc4 Loc4b
open scoped ContDiff

/-- Graph node LOCEX-JET: the centre
trace F is smooth on I by restriction of the local physical scalar, without any
global extension regularity for either F or φ. -/
theorem locexJet_datum_smooth_local {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (_hI : IsOpen I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations (radialDomain K) I Λ r W φ F)
    (hφ : CentreRegularity K I φ (⊤ : ℕ∞)) : ContDiffOn ℝ ∞ F I := by
  obtain ⟨U,hU,hc,hs,hφU⟩ := locexJet_regular_neighbourhood hφ
  have hline : ContDiffOn ℝ ∞ (fun t : ℝ => ((0 : ℝ),t)) I :=
    contDiffOn_const.prodMk contDiffOn_id
  exact (hφU.comp hline (fun t ht => ⟨⟨le_rfl,mem_univ _⟩,hc t ht⟩)).congr
    (fun t ht => (h.centre_data t ht).2.2.2.2.1.symm)

/-- The actual centre-jet functions of a locally smooth physical solution,
. This is an internal trace system for the
already proved recursions and supplies no additional hypotheses. -/
noncomputable def jetSystemOfLocal {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hI : IsOpen I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations (radialDomain K) I Λ r W φ F)
    (hr : CentreRegularity K I r (⊤ : ℕ∞)) (hW : CentreRegularity K I W (⊤ : ℕ∞))
    (hφ : CentreRegularity K I φ (⊤ : ℕ∞)) : JetSystem := by
  refine {
    Λ := Λ, I := I, F := F
    unique_interval := hI.uniqueDiffOn
    datum_smooth := locexJet_datum_smooth_local hI h hφ
    R := centreJet (radialDomain K) r
    W := centreJet (radialDomain K) W
    P := centreJet (radialDomain K) φ
    radius_zero := fun t ht => (h.centre_data t ht).1
    radius_one := fun t ht => ?_
    lapse_zero := fun t ht => (h.centre_data t ht).2.2.1
    lapse_one := fun t ht => ?_
    scalar_zero := fun t ht => (h.centre_data t ht).2.2.2.2.1
    scalar_one := fun t ht => ?_
    radius_rec := fun l => locexJet_radius_local hI h l
      (locexJet_regular_of_le hr le_top) (locexJet_regular_of_le hW le_top)
    lapse_rec := ?_
    scalar_rec := fun l => locexJet_scalar_paper_local hI h l
      (locexJet_regular_of_le hr le_top) (locexJet_regular_of_le hφ le_top)
      (locexJet_regular_of_le hW le_top) }
  · simpa only [centreJet,Function.iterate_one] using (h.centre_data t ht).2.1
  · simpa only [centreJet,Function.iterate_one] using (h.centre_data t ht).2.2.2.1
  · simpa only [centreJet,Function.iterate_one] using (h.centre_data t ht).2.2.2.2.2
  · intro l
    obtain ⟨U,hU,hc,hs,hWU,hφU⟩ := locexJet_regular_pair
      (locexJet_regular_of_le hW (show (l+2 : ℕ∞) ≤ ⊤ from le_top))
      (locexJet_regular_of_le hφ (show (l+1 : ℕ∞) ≤ ⊤ from le_top))
    exact locexJet_lapse_recursion_transfer (locexJet_physical_jets hU hc hs)
      (locexJet_lapse_domain (locexJet_halfDomain hU hI hc)
        (locexJet_physical_equations hU hc hs h) l hWU hφU)

/-- Graph node LOCEX-JET, smooth corollary:
a solution smooth only on centre half-boxes satisfies all three explicit source
recursions at every order on I. -/
theorem locexJet_smooth_local {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hI : IsOpen I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations (radialDomain K) I Λ r W φ F)
    (hr : CentreRegularity K I r (⊤ : ℕ∞)) (hW : CentreRegularity K I W (⊤ : ℕ∞))
    (hφ : CentreRegularity K I φ (⊤ : ℕ∞)) :
    ∀ l : ℕ,
    (∀ t ∈ I, centreJet (radialDomain K) r (l+2) t =
    derivWithin (derivWithin (centreJet (radialDomain K) r l) I) I t +
    2 * |Λ| * ∑ i ∈ range (l+1), (l.choose i : ℝ)*(centreJet (radialDomain K) r i t*centreJet (radialDomain K) W (l-i) t)) ∧
    (∀ t ∈ I, centreJet (radialDomain K) W (l+2) t =
    -(∑ i ∈ range l, (l.choose i : ℝ)*(centreJet (radialDomain K) W (l-i) t*centreJet (radialDomain K) W (i+2) t)) +
    (∑ i ∈ range (l+1), (l.choose i : ℝ)*
      (centreJet (radialDomain K) W (l-i) t*derivWithin (derivWithin (centreJet (radialDomain K) W i) I) I t +
      centreJet (radialDomain K) W (l-i+1) t*centreJet (radialDomain K) W (i+1) t -
      derivWithin (centreJet (radialDomain K) W (l-i)) I t*derivWithin (centreJet (radialDomain K) W i) I t)) +
    (∑ i ∈ range (l+1), ∑ j ∈ range (l-i+1), ∑ k ∈ range (i+1),
      ((({l-i-j,j} : Multiset ℕ)+{i-k,k}).multinomial : ℝ)*
        (centreJet (radialDomain K) W (l-i-j) t*centreJet (radialDomain K) W j t*
          (derivWithin (centreJet (radialDomain K) φ (i-k)) I t*derivWithin (centreJet (radialDomain K) φ k) I t -
            centreJet (radialDomain K) φ (i-k+1) t*centreJet (radialDomain K) φ (k+1) t))) +
    2 * |Λ| * (∑ i ∈ range (l+1), ∑ j ∈ range (l-i+1),
      ((({l-i-j,j} : Multiset ℕ)+{i}).multinomial : ℝ)*
        (centreJet (radialDomain K) W (l-i-j) t*centreJet (radialDomain K) W j t*centreJet (radialDomain K) W i t))) ∧
    (∀ t ∈ I, (l+2 : ℝ)*centreJet (radialDomain K) φ (l+2) t =
    (l+1 : ℝ)*derivWithin (derivWithin (centreJet (radialDomain K) φ l) I) I t -
    ∑ i ∈ range l, ((l+1).choose i : ℝ)*
      (centreJet (radialDomain K) r (l+1-i) t*(centreJet (radialDomain K) φ (i+2) t -
        derivWithin (derivWithin (centreJet (radialDomain K) φ i) I) I t) +
      centreJet (radialDomain K) r (l+2-i) t*centreJet (radialDomain K) φ (i+1) t -
      derivWithin (centreJet (radialDomain K) r (l+1-i)) I t*derivWithin (centreJet (radialDomain K) φ i) I t)) := by
  intro l
  exact ⟨locexJet_radius_local hI h l
      (locexJet_regular_of_le hr le_top) (locexJet_regular_of_le hW le_top),
    locexJet_lapse_local hI h l
      (locexJet_regular_of_le hW le_top) (locexJet_regular_of_le hφ le_top),
    locexJet_scalar_paper_local hI h l
      (locexJet_regular_of_le hr le_top) (locexJet_regular_of_le hφ le_top)
      (locexJet_regular_of_le hW le_top)⟩

/-- Graph node LOCEX-JET, low-jet table:
the displayed values, including φ₄, follow from local smoothness alone. -/
theorem locexJet_low_local {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hI : IsOpen I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations (radialDomain K) I Λ r W φ F)
    (hr : CentreRegularity K I r (⊤ : ℕ∞)) (hW : CentreRegularity K I W (⊤ : ℕ∞))
    (hφ : CentreRegularity K I φ (⊤ : ℕ∞)) :
    ∀ t ∈ I,
    (centreJet (radialDomain K) r 0 t = 0 ∧ centreJet (radialDomain K) r 1 t = 1 ∧
      centreJet (radialDomain K) r 2 t = 0 ∧ centreJet (radialDomain K) r 3 t = 2*|Λ| ∧
      centreJet (radialDomain K) r 4 t = 0) ∧
    (centreJet (radialDomain K) W 0 t = 1 ∧ centreJet (radialDomain K) W 1 t = 0 ∧
      centreJet (radialDomain K) W 2 t = derivWithin F I t ^ 2 + 2*|Λ|) ∧
    (centreJet (radialDomain K) φ 0 t = F t ∧ centreJet (radialDomain K) φ 1 t = 0 ∧
      centreJet (radialDomain K) φ 2 t = iteratedDerivWithin 2 F I t / 2 ∧
      centreJet (radialDomain K) φ 3 t = 0 ∧ centreJet (radialDomain K) φ 4 t =
        (3/8 : ℝ)*iteratedDerivWithin 4 F I t - (|Λ|/2)*iteratedDerivWithin 2 F I t) := by
  let s := jetSystemOfLocal hI h hr hW hφ
  obtain ⟨hR2,hR3,hR4⟩ := locexJet_system_radius_low s
  obtain ⟨hW2,hP2⟩ := locexJet_system_second s
  have hP3 := locexJet_system_scalar_three s
  have hP4 := locexJet_system_scalar_four s
  intro t ht
  exact ⟨⟨s.radius_zero ht,s.radius_one ht,hR2 ht,hR3 ht,hR4 ht⟩,
    ⟨s.lapse_zero ht,s.lapse_one ht,hW2 ht⟩,
    ⟨s.scalar_zero ht,s.scalar_one ht,hP2 ht,hP3 ht,hP4 ht⟩⟩

/-- Graph node LOCEX-JET, J-det:
universal rational polynomial witnesses are chosen before every locally smooth
solution and domain. Variable 0 denotes |Λ| and variable k>0 denotes F^(k).
No value F itself enters a positive-order scalar jet. -/
theorem locexJet_polynomial_local (n : ℕ) :
    ∃ pR pW pP : MvPolynomial ℕ ℚ,
      (∀ k ∈ pR.vars, k ≤ n) ∧ (∀ k ∈ pW.vars, k ≤ n) ∧
      (∀ k ∈ pP.vars, k ≤ n) ∧
      ∀ {K : Set (ℝ × ℝ)} {I : Set ℝ} (_hI : IsOpen I)
        {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
        (_h : CentreJetEquations (radialDomain K) I Λ r W φ F)
        (_hr : CentreRegularity K I r (⊤ : ℕ∞)) (_hW : CentreRegularity K I W (⊤ : ℕ∞))
        (_hφ : CentreRegularity K I φ (⊤ : ℕ∞)),
        (∀ t ∈ I, centreJet (radialDomain K) r n t =
          MvPolynomial.eval₂ (algebraMap ℚ ℝ)
            (fun k => if k = 0 then |Λ| else iteratedDerivWithin k F I t) pR) ∧
        (∀ t ∈ I, centreJet (radialDomain K) W n t =
          MvPolynomial.eval₂ (algebraMap ℚ ℝ)
            (fun k => if k = 0 then |Λ| else iteratedDerivWithin k F I t) pW) ∧
        (0 < n → ∀ t ∈ I, centreJet (radialDomain K) φ n t =
          MvPolynomial.eval₂ (algebraMap ℚ ℝ)
            (fun k => if k = 0 then |Λ| else iteratedDerivWithin k F I t) pP) := by
  obtain ⟨pR,pW,pP,hR,hW,hP,he⟩ := locexJet_rational_polynomial_determination n
  refine ⟨pR,pW,pP,hR,hW,hP,?_⟩
  intro K I hI Λ r W φ F h hr hW hφ
  exact he (jetSystemOfLocal hI h hr hW hφ)

end CriticalCollapse.LocexJet3
