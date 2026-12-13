module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenCarriers
public import CriticalCollapse.Proofs.LocRi191.RadiusBounds
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.NonColl.IncomingEqualRadius
public import CriticalCollapse.Proofs.NonColl.Convergence

@[expose] public section

namespace CriticalCollapse.Cond

open Set CentreExt DoubleNull LocRi191

set_option autoImplicit false

/-- Every solution containing a closed near-centre triangle attains the
fixed incoming radius `|a|/16` before the triangle's upper endpoint. -/
theorem mainNoncollapsing_nearCentreRadius {D : Set (ℝ × ℝ)} {Λ a : ℝ}
    (hΛ : Λ ≤ 0) (ha : a < 0)
    {Ω r φ : ℝ × ℝ → ℝ} {datum : ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hCentre : HasCenterData D datum Ω r φ)
    (hCover : centreTriangle a (a / 2) ⊆ D) :
    |a| / 16 ≤ r (a, a / 2) := by
  have haHalf : a < a / 2 := by linarith
  have hDiag (u : ℝ) (hu : u ∈ Icc a (a / 2)) : (u, u) ∈ D :=
    hCover ⟨hu.1, le_rfl, hu.2⟩
  have h := (improveA3_radius_monotonicity (gtContU_solution_two hSol)
    hΛ haHalf hCover (fun p hp => (hCentre.1 _ (hCover hp)).1) (fun u hu => by
      have hp := hDiag u hu
      have hv := (hCentre.2 (u, u) hp rfl).1
      have hUnique : UniqueDiffWithinAt ℝ {v : ℝ | ((v, v) : ℝ × ℝ) ∈ D} u :=
        (uniqueDiffOn_Icc haHalf u hu).mono hDiag
      have hu' := CentreExt.partialU_eq_neg_half_of_centre
        (hSol.2.2.2.1.differentiableOn (by norm_num) _ hp)
        (fun v hv => (hCentre.1 _ hv).2.mpr rfl) hp hUnique hv
      exact ⟨(hCentre.1 _ hp).2.mpr rfl, hv, by simpa only [neg_div] using hu'⟩)).2.2
  rw [abs_of_neg ha]
  linarith only [ha, h]

/-- A realized radial datum inherits the native Bondi jets on any retained
radius interval covered by the chosen incoming ray. -/
theorem mainNoncollapsing_realizedDatumJets
    {D : Set (ℝ × ℝ)} {Λ a b ρ₀ : ℝ} (hab : a < b) (hρ₀ : 0 < ρ₀)
    {Ω r φ : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSlice : MapsTo (fun v => (a, v)) (Icc a b) D)
    (hSlope : ∀ p ∈ D, 0 < partialV D r p)
    (hStart : r (a, a) = 0) (hEnd : ρ₀ ≤ r (a, b))
    (hRealize : ∀ v ∈ Icc a b, r (a, v) ≤ ρ₀ → φ (a, v) = f (r (a, v))) :
    ∀ ρ ∈ Icc 0 ρ₀, ∃ v ∈ Icc a b, r (a, v) = ρ ∧
      f ρ = φ (a, v) ∧
      iteratedDerivWithin 1 f (Icc 0 ρ₀) ρ = bondiDr1 D r φ (a, v) ∧
      iteratedDerivWithin 2 f (Icc 0 ρ₀) ρ = bondiDr2 D r φ (a, v) := by
  let g := BnChainB.coneDatum a a b r φ
  obtain ⟨_, hBij, hSmooth, hJets⟩ := NonColl.incomingConeBondiJetIdentities
    hab hSol.2.1 hSlice (hSol.2.2.2.1.of_le (by norm_num))
    (hSol.2.2.2.2.1.of_le (by norm_num)) (fun v hv => hSlope _ (hSlice hv))
  change ContDiffOn ℝ 2 g (Icc (r (a, a)) (r (a, b))) at hSmooth
  rw [hStart] at hSmooth
  have hSub : Icc 0 ρ₀ ⊆ Icc (r (a, a)) (r (a, b)) := by
    rw [hStart]
    exact Icc_subset_Icc le_rfl hEnd
  have hMatch (ρ : ℝ) (hρ : ρ ∈ Icc 0 ρ₀) :
      ∃ v ∈ Icc a b, r (a, v) = ρ ∧ f ρ = g ρ := by
    obtain ⟨v, hv, hvEq⟩ := hBij.surjOn (hSub hρ)
    change r (a, v) = ρ at hvEq
    obtain ⟨hg, _, _⟩ := hJets v hv
    change g (r (a, v)) = φ (a, v) at hg
    exact ⟨v, hv, hvEq, by rw [← hvEq, hg, hRealize v hv (hvEq.symm ▸ hρ.2)]⟩
  have hEq : EqOn f g (Icc 0 ρ₀) := fun ρ hρ => (hMatch ρ hρ).choose_spec.2.2
  intro ρ hρ
  obtain ⟨v, hv, hvEq, hfg⟩ := hMatch ρ hρ
  obtain ⟨hg, hOne, hTwo⟩ := hJets v hv
  change g (r (a, v)) = φ (a, v) at hg
  change iteratedDerivWithin 1 g (Icc (r (a, a)) (r (a, b))) (r (a, v)) =
    bondiDr1 D r φ (a, v) at hOne
  change iteratedDerivWithin 2 g (Icc (r (a, a)) (r (a, b))) (r (a, v)) =
    bondiDr2 D r φ (a, v) at hTwo
  rw [hvEq] at hg hOne hTwo
  rw [hStart] at hOne hTwo
  refine ⟨v, hv, hvEq, hfg.trans hg, ?_, ?_⟩
  · rw [iteratedDerivWithin_congr hEq hρ,
      NonColl.mainNoncollapsing_convergenceOnCIn_derivativeRestrict hρ₀ hEnd hSmooth (by norm_num) hρ]
    exact hOne
  · rw [iteratedDerivWithin_congr hEq hρ,
      NonColl.mainNoncollapsing_convergenceOnCIn_derivativeRestrict hρ₀ hEnd hSmooth le_rfl hρ]
    exact hTwo

end CriticalCollapse.Cond
