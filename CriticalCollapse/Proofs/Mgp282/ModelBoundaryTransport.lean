module

public import CriticalCollapse.Proofs.Mgp282.ModelInteriorTransport
public import CriticalCollapse.Proofs.Mgp282.NormalizedRectangle
public import CriticalCollapse.Proofs.Mgp282.BoundaryRectangle

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 BondiS210

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L636–641): the model
integrated transport identity holds on every source generator from the
initial cone through any positive-time off-centre endpoint, including the
outer label boundaries. -/
lemma mgPsiRegStepE_integrated {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let gam := bondiGam D Ω2 r (P \ centerLine)
    let g := partialV U (psi U w)
    let χ := flowMap (straighteningRadius D P r)
    ∀ p ∈ P \ centerLine, 0 < p.1 → ∀ s ∈ Icc (uB D r 0) (uB D r p.1),
      g (χ (s,p.2)) - g (χ (uB D r 0,p.2)) =
        ∫ t in (uB D r 0)..s, sourceH Λ U gb gam X w (χ (t,p.2)) / 2 := by
  dsimp only
  let V := timeLabelMap D r '' (P \ centerLine)
  let U := bondiImage D r (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  let gam := bondiGam D Ω2 r (P \ centerLine)
  let g := partialV U (psi U w)
  let χ := flowMap (straighteningRadius D P r)
  have hA := mgPsiRegStepA hΛ h hf hP hpast hv hSU
  obtain ⟨hb,-,-,hc,-⟩ := straightening_regular hΛ h hP hpast hv
  have hgc : ContinuousOn (fun p => g (χ p)) V := hA.1.2.2.comp hc.continuousOn hb.mapsTo
  have hhc : ContinuousOn (fun p => sourceH Λ U gb gam X w (χ p) / 2) V :=
    (hA.2.2.1.comp hc.continuousOn hb.mapsTo).div_const 2
  intro p hp hp0
  have hpT := h.2.1 (hP hp.1)
  have hpv : p.1 < p.2 := lt_of_le_of_ne hpT.2.1 (fun he => hp.2 he)
  let c := (p.1 + p.2) / 2
  have hc1 : p.1 < c := by dsimp [c]; linarith
  have hc2 : c < p.2 := by dsimp [c]; linarith
  obtain ⟨hrect,hrecti⟩ := normalized_generator_rectangle hΛ h hP hpast hv hSU hp hc1 hc2
  have hmono := (normalizedTime_regular h hP hpast hv).1
  have hdiag := diagonal_mem h hP hpast hp.1
  have h0 : ((0 : ℝ),0) ∈ P := hpast p hp.1 (0,0)
    ⟨le_rfl,le_rfl,(by linarith [hpT.1,hpT.2.1,hpT.2.2])⟩ hpT.1 (hpT.1.trans hpT.2.1)
  have htime : uB D r 0 < uB D r p.1 := hmono h0 hdiag hp0
  have he := transport_integrated_rectangle htime hc2 (hgc.mono hrect) (hhc.mono hrect)
    (fun x hx s hs => mgPsiRegStepE_interior hΛ h hf hP hpast hv hSU (s,x)
      (hrecti ⟨hs,hx⟩)) p.2 ⟨hc2.le,le_rfl⟩
  exact he

end CriticalCollapse.Mgp282
