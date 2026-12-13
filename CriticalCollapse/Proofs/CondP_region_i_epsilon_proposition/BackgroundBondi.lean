module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenCarriers
public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter DoubleNull
open scoped Topology

/-- The first two frozen radial quotients can be computed on a smaller
domain with unique derivatives, using any representatives of the fields there. -/
theorem frozenBondiDr12_eq_of_restriction
    {D E : Set (ℝ × ℝ)} (hDE : D ⊆ E)
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E)
    {r f rD fD : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r E) (hf : ContDiffOn ℝ 2 f E)
    (hSlope : ∀ p ∈ E, partialV E r p ≠ 0)
    (hrD : EqOn rD r D) (hfD : EqOn fD f D) :
    EqOn (bondiDr1 D rD fD) (bondiDr1 E r f) D ∧
      EqOn (bondiDr2 D rD fD) (bondiDr2 E r f) D := by
  have eqPartialV {g gD : ℝ × ℝ → ℝ} (hg : DifferentiableOn ℝ g E)
      (hgD : EqOn gD g D) : EqOn (partialV D gD) (partialV E g) D :=
    fun p hp => (partialV_congr hgD hp).trans (Model2.partialV_subset hDE hD hp (hg p (hDE hp)))
  have er := eqPartialV (hr.differentiableOn (by norm_num)) hrD
  have ef := eqPartialV (hf.differentiableOn (by norm_num)) hfD
  have e₁ : EqOn (bondiDr1 D rD fD) (bondiDr1 E r f) D := by
    intro p hp
    simp only [bondiDr1, er hp, ef hp]
  have h₁ : ContDiffOn ℝ 1 (bondiDr1 E r f) E :=
    (contDiffOn_partialV (n := 1) hf hE).div (contDiffOn_partialV (n := 1) hr hE) hSlope
  have ed := eqPartialV (h₁.differentiableOn (by norm_num)) e₁
  refine ⟨e₁, ?_⟩
  intro p hp
  change partialV D (bondiDr1 D rD fD) p / partialV D rD p =
    partialV E (bondiDr1 E r f) p / partialV E r p
  rw [ed hp, er hp]

/-- For a frozen background at small incoming times, each radius on the
incoming ray has at most one preimage in the full frozen background domain. -/
theorem frozenBackground_incomingRadius_strictMono
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ {V₀ Cbg : ℝ} {Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ},
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      StrictMonoOn (fun v => r (uIn, v))
        (BondiConv2.fixedUSlice (regionI c Λ uIn ∪ regionII c Λ uIn) uIn) := by
  obtain ⟨U, hU, hDomain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  refine ⟨U, hU, ?_⟩
  intro uIn hu V₀ Cbg Ω2 r φ Ω2V rV φV hBg
  let E := regionI c Λ uIn ∪ regionII c Λ uIn
  let J := BondiConv2.fixedUSlice E uIn
  have hJ : J = Ico uIn 0 := by
    change BondiConv2.fixedUSlice (regionI c Λ uIn ∪ regionII c Λ uIn) uIn = _
    rw [hDomain c hcn uIn hu]
    ext v
    simp [BondiConv2.fixedUSlice]
  have hSol : IsDoubleNullSolution 2 Λ E Ω2 r φ := hBg.1 2 le_rfl
  have hr := hSol.2.2.2.1.differentiableOn (by norm_num)
  have hSlope : ∀ p ∈ E, 0 < partialV E r p := hBg.2.2.2.2.2.1
  have hPath : MapsTo (fun v : ℝ => (uIn, v)) J E := fun _ hv => hv
  change StrictMonoOn (fun v => r (uIn, v)) J
  apply strictMonoOn_of_deriv_pos (hJ ▸ convex_Ico uIn 0)
    (hr.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hPath)
  intro v hv
  have hvJ : v ∈ J := interior_subset hv
  have hJnhds : J ∈ 𝓝 v := mem_of_superset (isOpen_interior.mem_nhds hv) interior_subset
  have hp : (uIn, v) ∈ E := hPath hvJ
  have hd := BondiConv2.derivWithin_fixedUSlice_eq_partialV
    (uniqueDiffWithinAt_of_mem_nhds hJnhds) (hr _ hp)
  change 0 < deriv (fun w => r (uIn, w)) v
  rw [← derivWithin_of_mem_nhds hJnhds, hd]
  exact hSlope _ hp

end CriticalCollapse.Cond
