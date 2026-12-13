module

public import CriticalCollapse.Proofs.B0ChainC.PositiveClosure

@[expose] public section

set_option autoImplicit false
namespace CriticalCollapse.B0ChainC
open Set Filter Topology Bpx292

/-- Graph node COV-ROOT#trapped-spacelike, data
identification helper: a development depends only on its datum on the actual
closed radial interval, including both endpoints. -/
theorem development_congr_radialDatum {k : ℕ} {Λ rIn : ℝ}
    {f g : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hfg : EqOn f g (Icc 0 rIn))
    (hd : IsDevelopment k Λ rIn f D Ω2 r φ) :
    IsDevelopment k Λ rIn g D Ω2 r φ := by
  obtain ⟨hr,hD,hopen,hpast,hcone,hsol,hrc,hm,hdata⟩ := hd
  refine ⟨hr,hD,hopen,hpast,hcone,hsol,hrc,hm,?_⟩
  intro p hp
  refine ⟨(hdata p hp).1,(hdata p hp).2.trans (hfg ?_)⟩
  exact ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩

/-- Graph node COV-ROOT#trapped-spacelike, data
identification helper: maximality also depends only on the datum on [0,r_in].
No equality of arbitrary extensions beyond the finite cone is needed. -/
theorem maximalDevelopment_congr_radialDatum {k : ℕ} {Λ rIn : ℝ}
    {f g : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hfg : EqOn f g (Icc 0 rIn))
    (hm : IsMaximalDevelopment k Λ rIn f D Ω2 r φ) :
    IsMaximalDevelopment k Λ rIn g D Ω2 r φ := by
  refine ⟨development_congr_radialDatum hfg hm.1,?_⟩
  intro D' Ω2' r' φ' hd hsub hΩ hr hφ
  exact hm.2 D' Ω2' r' φ' (development_congr_radialDatum hfg.symm hd)
    hsub hΩ hr hφ

/-- Graph node COV-ROOT#trapped-spacelike: retain
the entire selected-cone COV-EPS conclusion with the actual induced negative
and background data, and the complete signed-off BP-ROOT conclusion. Datum
identities are required only on [0,r_in], as in the source. The cutoff
inequality and the frozen spacelike predicate are derived internally. -/
theorem covRoot_trappedSpacelike_withinDatum_of_inputs {Λ rIn vStar eps : ℝ}
    (hΛ : Λ < 0) (family : ℝ → ℝ → ℝ)
    (uIn : ℝ) (scalar : ℝ → ℝ × ℝ → ℝ) (backgroundScalar : ℝ × ℝ → ℝ)
    (xi : ℝ → ℝ → ℝ) (inverseF : ℝ → ℝ)
    (hCOVEPS : 0 < eps ∧
      (∀ lam ∈ Ioo (-eps) 0, ∀ rho ∈ Icc 0 rIn,
        family lam rho = scalar (-lam) (uIn,xi (-lam) rho)) ∧
      (∀ rho ∈ Icc 0 rIn, family 0 rho = backgroundScalar (uIn,inverseF (2 * rho))) ∧
      ∀ lam : ℝ, 0 ≤ lam → ∀ rho ∈ Icc 0 rIn,
        family lam rho = phiLam (family 0) vStar lam rho)
    (hBPROOT :
    let T := domainOfDependence rIn
    let ρStar := vStar / 2
    let χ : ℝ → ℝ := fun r =>
      if ρStar ≤ r then
        (2 : ℝ) ^ 5 * ∫ s in ρStar..r, (s - ρStar) ^ 5 / Real.sqrt s
      else 0
    let φLam : ℝ → ℝ → ℝ := fun lam r => (family 0) r + lam * χ r
    let isFirstSingularPoint (D : Set (ℝ × ℝ)) (x : ℝ × ℝ) : Prop :=
      x ∈ T \ D ∧ {y ∈ T | y.1 ≤ x.1 ∧ y.2 ≤ x.2} \ {x} ⊆ D
    ∀ lam : ℝ, 0 < lam →
      (∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (φLam lam) D Ω2 r φ ∧
        ∀ (D' : Set (ℝ × ℝ)) (Ω2' r' φ' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φLam lam) D' Ω2' r' φ' →
          D' = D ∧ Set.EqOn Ω2' Ω2 D ∧ Set.EqOn r' r D ∧ Set.EqOn φ' φ D) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (φLam lam) D Ω2 r φ →
          HasTrappedCircle D r ∧
          (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0} ∧
          FormsSingularity rIn D ∧
          centerEndpoint D = {(vStar, vStar)} ∧
          isFirstSingularPoint D (vStar, vStar) ∧
          centralSingularBoundary D = ∅ ∧
          (singularBoundary rIn D).Nonempty)
    (lam : ℝ) (hlam : lam ∈ Ioo 0 eps) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ rIn (family lam) D Ω2 r φ) :
    HasTrappedCircle D r ∧ HasSpacelikeOnlySingularity rIn D r := by
  have hm' := maximalDevelopment_congr_radialDatum (hCOVEPS.2.2.2 lam hlam.1.le) hm
  have hroot := (hBPROOT lam hlam.1).2 D Ω2 r φ hm'
  have hvr := firstSingularCentre_lt_outer_of_singularBoundary hm.1.2.1
    hroot.2.2.2.2.1 hroot.2.2.2.2.2.2
  have hsp := spbPred_geometric_of_inputs hm hΛ hroot.2.2.2.1 hvr
    hroot.2.2.2.2.2.1
  exact ⟨hroot.1,hsp.1⟩

end CriticalCollapse.B0ChainC
