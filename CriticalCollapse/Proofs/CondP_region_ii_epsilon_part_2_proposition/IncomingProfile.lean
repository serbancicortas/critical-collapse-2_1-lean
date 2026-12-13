module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.IncomingJets
public import CriticalCollapse.Proofs.RrChainB.FCompactProfile
public import CriticalCollapse.Proofs.Gt36P.Bondi

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 Gt36 BondiConv2

set_option autoImplicit false

/-- A fixed closed cone with positive radial slope has bounded Bondi scalar
jets. The identities use the derivatives on the original solution domain. -/
theorem regionIIEpsilonPart2_bondiProfile
    {D : Set (ℝ × ℝ)} {Λ u a b : ℝ} {Ω r φ : ℝ × ℝ → ℝ} (hab : a < b)
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hpos : ∀ p ∈ D, 0 < partialV D r p)
    (hseg : ∀ V ∈ Icc a b, (u,V) ∈ D)
    (hInj : InjOn (bondiMap r) D)
    (hInv : ContDiffOn ℝ 3 (Function.invFunOn (bondiMap r) D) (bondiMap r '' D)) :
    let J := Icc (r (u,a)) (r (u,b))
    let f := fun ρ => φ (Function.invFunOn (bondiMap r) D (u,ρ))
    StrictMonoOn (fun V => r (u,V)) (Icc a b) ∧
    (fun V => r (u,V)) '' Icc a b = J ∧
    ContDiffOn ℝ 3 f J ∧
    (∃ B ≥ (0 : ℝ), ∀ i ≤ 3, ∀ ρ ∈ J, |iteratedDerivWithin i f J ρ| ≤ B) ∧
    ∀ V ∈ Icc a b, f (r (u,V)) = φ (u,V) ∧
      iteratedDerivWithin 1 f J (r (u,V)) = bondiDr1 D r φ (u,V) ∧
      iteratedDerivWithin 2 f J (r (u,V)) = bondiDr2 D r φ (u,V) := by
  intro J f
  have hr := hsol.2.2.2.1
  have hφ := hsol.2.2.2.2.1
  obtain ⟨hm,hImage⟩ := RrChainB.rr63F_sourceRadialImage (hr.of_le (by norm_num)) hseg
    (fun V hV => hpos _ (hseg V hV))
  have hImage := hImage hab.le
  have hEnds := hm ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  obtain ⟨hf,_,hB⟩ := RrChainB.rr63F_compactRadialProfile
    hab hsol.2.1 (hr.of_le (by norm_num)) hφ hpos hInv hseg
  have hTrace (V : ℝ) (hV : V ∈ Icc a b) : f (r (u,V)) = φ (u,V) :=
    congrArg φ (hInj.leftInvOn_invFunOn (hseg V hV))
  have hMap : MapsTo (fun V => r (u,V)) (Icc a b) J :=
    fun V hV => by
      change r (u,V) ∈ Icc (r (u,a)) (r (u,b))
      rw [← hImage]
      exact mem_image_of_mem _ hV
  have hJets := regionIIEpsilonPart2_incomingRadialJets hab hsol.2.1 hseg
    (hr.of_le (by norm_num)) (hφ.of_le (by norm_num)) hpos (uniqueDiffOn_Icc hEnds)
    (hf.of_le (by norm_num)) hMap hTrace
  exact ⟨hm,hImage,hf,hB,fun V hV => ⟨hTrace V hV,hJets V hV⟩⟩

/-- The full background cone admits the Bondi chart through the zero seam,
including the positive exterior segment. -/
theorem regionIIEpsilonPart2_fullBackgroundInverse
    {n : ℕ} (hn : 1 ≤ n) {Λ uIn V₀ : ℝ}
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb)
    (hpos : ∀ p ∈ b0P n uIn V₀, 0 < partialV (b0P n uIn V₀) rb p) :
    InjOn (bondiMap rb) (b0P n uIn V₀) ∧
    ContDiffOn ℝ 3 (Function.invFunOn (bondiMap rb) (b0P n uIn V₀))
      (bondiMap rb '' b0P n uIn V₀) := by
  have hLower : Continuous (b0VGamma n) :=
    (continuous_abs.rpow_const (fun _ => Or.inr (chartExp_pos hn).le)).neg
  have hRel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ b0P n uIn V₀ =
      U ∩ {p | p.1 ∈ Ico uIn 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ V₀} := by
    refine ⟨univ,isOpen_univ,?_⟩
    simp [b0P, and_assoc]
  have hSlices (u : ℝ) :
      ({V : ℝ | (u,V) ∈ b0P n uIn V₀}).OrdConnected := by
    by_cases hu : u ∈ Ico uIn 0
    · convert (ordConnected_Icc : (Icc (b0VGamma n u) V₀).OrdConnected) using 1
      ext V
      simp [b0P,hu.1,hu.2]
    · convert (ordConnected_empty : (∅ : Set ℝ).OrdConnected) using 1
      ext V
      simp only [b0P, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hu ⟨h.1,h.2.1⟩
  obtain ⟨hBij,_,_,_,hInv⟩ := Gt36P.Chart.gt36_qualified_chart (k := 2)
    hsol.2.1 hLower hRel hSlices (hsol.2.2.2.1.of_le (by norm_num)) hpos
  exact ⟨hBij.injOn, hInv⟩

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_bondiProfile
#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_fullBackgroundInverse
