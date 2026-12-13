module

public import CriticalCollapse.Proofs.MgEndB.LateBounds
public import CriticalCollapse.Proofs.MgEndB.EndgameFromLip

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282
open scoped NNReal

/-- Graph node MG-THM (MASS-GAP L749–757, L781–795): the full theorem,
including the endpoint, both signs and both mass bounds, conditional only
on the complete MG-PSIp predecessor for each missing centre point. The
late cone, initial H1 constant, Holder, centre transport, LIP, geometry and
K bounds are all constructed internally. -/
theorem mgThm_of_psiPrime {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (hMGPsiPrime : ∀ a : ℝ, 0 < a → a ≤ 2 * ρ₀ → (a,a) ∉ D →
      deltaP a ⊆ D ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀} →
      ∃ CG C4 : ℝ≥0,
        let σ : ℝ := 1/100
        let I := psiSlice D r φ a σ 0 0
        let Kψ := Real.sqrt (13 * (I + 25 * CG) * Real.exp (C4 * a))
        (∀ u ∈ Ico 0 a, psiSlice D r φ a σ 0 u + psiBulk D r φ a σ u ≤
          13 * (I + 25 * CG) * Real.exp (C4 * a)) ∧
        (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
          |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ Kψ * q.2 ^ (-1 + σ / 2))) :
    {p ∈ domainOfDependence R | p.2 ≤ 2 * ρ₀} ⊆ D ∧
      ∀ p ∈ {p ∈ domainOfDependence R | p.2 ≤ 2 * ρ₀},
        0 < partialV D r p ∧ partialU D r p < 0 ∧
        0 ≤ hawkingMass Λ D Ω r p ∧ hawkingMass Λ D Ω r p ≤ Elem.dataMass Λ R d ρ₀ := by
  apply mgThm_of_lip hΛ hf hρ hm hmax
  intro a ha haρ ho hfill
  obtain ⟨CG,C4,hPsi⟩ := hMGPsiPrime a ha haρ ho hfill
  let δ := 1 - Elem.dataMass Λ R d ρ₀
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hmax.1 hρ hm).1
  let θ := δ ^ 3 / (2000 * (1 + |Λ|))
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  let u₀ := max 0 (a - θ)
  have hu : u₀ ∈ Ico 0 a := ⟨le_max_left _ _,max_lt ha (by linarith only [hθ])⟩
  have hDp : deltaP a ⊆ D := fun _ hp => (hfill hp).1
  have hp : (u₀,a) ∈ deltaP a := mem_deltaP_iff.mpr ⟨hu.1,hu.2.le,le_rfl,hu.2⟩
  have hflat := BpMon4.gt08_radiusFlatBound hmax.1 hΛ (hDp hp)
  have hS1 : r (u₀,a) ≤ θ := by
    have hu' : a - θ ≤ u₀ := le_max_right _ _
    linarith only [hflat.2,hu',hθ]
  let I₀ := sSup ((fun y => bondiX D r φ a (uB D r u₀,y) ^ 2) '' Icc 0 (r (u₀,a))) +
    ∫ y in (0 : ℝ)..r (u₀,a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2
  let A := Real.sqrt (max 0 (1000 * I₀)) + 1
  have hA : 0 < A := by dsimp only [A]; linarith only [Real.sqrt_nonneg (max 0 (1000*I₀))]
  have hinit : I₀ ≤ A ^ 2 / 1000 := by
    have hs := Real.sq_sqrt (le_max_left 0 (1000*I₀))
    have hm' := le_max_right 0 (1000*I₀)
    have hn := Real.sqrt_nonneg (max 0 (1000*I₀))
    dsimp only [A]
    nlinarith only [hs,hm',hn]
  let Kψ := Real.sqrt (13 * (psiSlice D r φ a (1/100) 0 0 + 25 * CG) * Real.exp (C4 * a))
  exact ⟨u₀,hu,Kψ,A,mgLip_of_psiPrime hΛ hmax.1 hf hρ hm hu haρ hDp hS1 hA hinit CG C4 hPsi⟩

end CriticalCollapse.MgEndB
