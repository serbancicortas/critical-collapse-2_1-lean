module

public import CriticalCollapse.Proofs.RiiEps.RadialOperatorJets
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set NCData RrChainC BdBondi BondiConv2 RiiEps

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RIIE1-CLOSE §1.2 (qualitative E4). On each nondegenerate closed physical
first-strip fibre, the canonical scalar in the radius variable is C3.
The three radial jets are the derivatives of the original physical
solution on its full strip domain. -/
theorem firstStrip_canonicalBondiCone {c Λ eps uIn u : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hu : u ∈ Icc uIn (Elem.uEps eps))
    (hEnds : vCurveEps c Λ eps u < Rrx294.epsilonSeam c Λ eps)
    (hEnd : Rrx294.epsilonSeam c Λ eps ≤ 0)
    (hSol : IsDoubleNullSolution 3 Λ (firstStrip c Λ uIn eps) Ω r φ)
    (hv : ∀ p ∈ firstStrip c Λ uIn eps, 0 < partialV (firstStrip c Λ uIn eps) r p) :
    let S := firstStrip c Λ uIn eps
    let I := Icc (vCurveEps c Λ eps u) (Rrx294.epsilonSeam c Λ eps)
    let R := fun v => r (u,v)
    let J := R '' I
    let f := (fun v => φ (u,v)) ∘ Function.invFunOn R I
    StrictMonoOn R I ∧ ContDiffOn ℝ 3 f J ∧
    ∀ j : ℕ, j ≤ 3 → ∀ v ∈ I,
      iteratedDerivWithin j f J (R v) = ((radial S r)^[j] φ) (u,v) := by
  intro S I R J f
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hEnds
  have hmap : MapsTo (fun v => ((u,v) : ℝ × ℝ)) I S :=
    fun _ hv' => ⟨⟨hu.1,hu.2,hv'.1,hv'.2.trans hEnd⟩,hv'.2⟩
  have hTrace : ContDiffOn ℝ 3 R I :=
    (hSol.2.2.2.1.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hScalar : ContDiffOn ℝ 3 (fun v => φ (u,v)) I :=
    hSol.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hpos (v : ℝ) (hv' : v ∈ I) : 0 < derivWithin R I v := by
    have h : HasDerivWithinAt R (partialV S r (u,v)) I v :=
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hmap hv')).hasFDerivWithinAt.comp_hasDerivWithinAt v
        (((hasDerivAt_const v u).prodMk (hasDerivAt_id v)).hasDerivWithinAt) hmap
    rw [h.derivWithin (hI v hv')]
    exact hv _ (hmap hv')
  have hNontrivial : I.Nontrivial :=
    ⟨_,⟨le_rfl,hEnds.le⟩,_,⟨hEnds.le,le_rfl⟩,hEnds.ne⟩
  have hR := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc hNontrivial hTrace (by norm_num) hpos
  have hf : ContDiffOn ℝ 3 f J := hScalar.comp hR.contDiffOn_inv hR.mapsTo_inv
  have hslice : fixedUSlice S u = I := by
    ext v
    constructor
    · intro h
      have hv' : (u,v) ∈ S := h
      exact ⟨hv'.1.2.2.1,hv'.2⟩
    · exact fun h => hmap h
  exact ⟨hR.strictMonoOn,hf,
    radialSliceData_iterated_radial hEnds hslice hSol.2.1
      hSol.2.2.2.1 hSol.2.2.2.2.1 hv⟩

end CriticalCollapse.EpsChainB
