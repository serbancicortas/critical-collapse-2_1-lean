module

public import CriticalCollapse.Proofs.RrChainD.GSourceChart
public import CriticalCollapse.Proofs.RrChainD.RaychaudhuriJets
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Rrx294.StripPointwise
public import CriticalCollapse.Proofs.Rrx294.ApproximateWithin
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe RrChainB RrChainC Rrx294 DoubleNull

/-- Graph nodes STRIP2-G and STRIP2-J, actual closed-strip chart
realization (STRIP2J-CLOSE section 2.1(1)--(5), source L.2686): re-express
a closed-strip source solution in the literal zero-normalized chart of
its outgoing data. The transformed solution and joint C3/C4 regularity
follow from the landed null covariance theorem. Existence of the source
strip is an outstanding obligation, not supplied by this chart lemma. -/
theorem strip2G_sourceChartSolution {uIn uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hu : uIn < uEnd) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd VC) Ω r φ) :
    let w := tildeV eps a |uEnd|
      (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x))
    let fi := Function.invFunOn w (Icc VC 0)
    let Ωw := fun p : ℝ × ℝ => Ω (p.1,fi p.2)*Real.exp (-coneLogJacobian E a (fi p.2))
    let rw := fun p : ℝ × ℝ => r (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => φ (p.1,fi p.2)
    IsDoubleNullSolution 3 Λ (strip2 uIn uEnd (w VC)) Ωw rw φw ∧
      ContDiffOn ℝ 3 φw (strip2 uIn uEnd (w VC)) ∧
      ContDiffOn ℝ 3 (fun p => Real.log (Ωw p)) (strip2 uIn uEnd (w VC)) ∧
      ContDiffOn ℝ 4 rw (strip2 uIn uEnd (w VC)) := by
  intro w fi Ωw rw φw
  have hd : IsIncrDiffeoOn 4 w fi (Icc VC 0) (Icc (w VC) 0) :=
    strip2G_actualChartC4 (a := a) E hVC hV0
  have hid : IsIncrDiffeoOn 4 id id (Icc uIn uEnd) (Icc uIn uEnd) :=
    { ordConnected := ordConnected_Icc
      ordConnected' := ordConnected_Icc
      nontrivial := ⟨uIn,⟨le_rfl,hu.le⟩,uEnd,⟨hu.le,le_rfl⟩,hu.ne⟩
      mapsTo := fun _ hx => hx
      mapsTo_inv := fun _ hx => hx
      leftInvOn := fun _ _ => rfl
      rightInvOn := fun _ _ => rfl
      contDiffOn := contDiffOn_id
      contDiffOn_inv := contDiffOn_id
      strictMonoOn := fun _ _ _ _ hxy => hxy }
  have hrep : IsNullReparam 4 id id w fi (Icc uIn uEnd) (Icc uIn uEnd)
      (Icc VC 0) (Icc (w VC) 0) (strip2 uIn uEnd VC) (strip2 uIn uEnd (w VC)) :=
    { hf := hid
      hg := hd
      sub := fun _ hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩
      image := by
        ext p
        constructor
        · intro hp
          exact ⟨(p.1,fi p.2),⟨hp.1,hp.2.1,hd.mapsTo_inv hp.2.2⟩,
            Prod.ext rfl (hd.rightInvOn hp.2.2)⟩
        · rintro ⟨q,hq,rfl⟩
          exact ⟨hq.1,hq.2.1,hd.mapsTo hq.2.2⟩ }
  have hH := (strip2G_actualLogJacobianC3 (a := a) E).continuousOn.mono
    (Icc_subset_Icc le_rfl hV0)
  have heq := strip2G_actualChart_eq_integral (a := a) E hV0
  have hJ (x : ℝ) (hx : x ∈ Icc VC 0) :
      derivWithin w (Icc VC 0) x = Real.exp (coneLogJacobian E a x) := by
    rw [derivWithin_congr heq (heq hx)]
    exact (rrF1ChDef_hasDerivWithinAt hH hx).derivWithin (uniqueDiffOn_Icc hVC x hx)
  have hr (q : ℝ × ℝ) (hq : q ∈ strip2 uIn uEnd VC) :
      rw (id q.1,w q.2) = r q := by
    dsimp [rw]
    rw [hd.leftInvOn hq.2.2]
  have hφ (q : ℝ × ℝ) (hq : q ∈ strip2 uIn uEnd VC) :
      φw (id q.1,w q.2) = φ q := by
    dsimp [φw]
    rw [hd.leftInvOn hq.2.2]
  have hΩ (q : ℝ × ℝ) (hq : q ∈ strip2 uIn uEnd VC) :
      Ωw (id q.1,w q.2) = Ω q/
        (derivWithin id (Icc uIn uEnd) q.1*derivWithin w (Icc VC 0) q.2) := by
    dsimp [Ωw]
    have hId : derivWithin id (Icc uIn uEnd) q.1 = 1 :=
      (hasDerivWithinAt_id _ _).derivWithin (uniqueDiffOn_Icc hu _ ⟨hq.1,hq.2.1⟩)
    rw [hd.leftInvOn hq.2.2,hId,
      one_mul,hJ q.2 hq.2.2,Real.exp_neg,div_eq_mul_inv]
  have hs : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd (w VC)) Ωw rw φw :=
    (isDoubleNullSolution_reparam_iff hrep hr hφ hΩ).mpr hsol
  exact ⟨hs,strip2G_regularity hs⟩

/-- Graph nodes STRIP2-G and STRIP2-J, actual-source specialization
of the closed-strip chart (source L.2686 and STRIP2J-CLOSE section 2.1).
When the actual exterior development covers the source strip, restriction
and null covariance produce its transformed solution and all joint
regularity clauses. No source solution or transformed field is separately
postulated. Establishing this development coverage remains open. -/
theorem strip2G_actualChartSolution {uIn uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hu : uIn < uEnd) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    (hcover : strip2 uIn uEnd VC ⊆ E.domainEps) :
    let w := tildeV eps a |uEnd|
      (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x))
    let fi := Function.invFunOn w (Icc VC 0)
    let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
      Real.exp (-coneLogJacobian E a (fi p.2))
    let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
    IsDoubleNullSolution 3 Λ (strip2 uIn uEnd (w VC)) Ωw rw φw ∧
      ContDiffOn ℝ 3 φw (strip2 uIn uEnd (w VC)) ∧
      ContDiffOn ℝ 3 (fun p => Real.log (Ωw p)) (strip2 uIn uEnd (w VC)) ∧
      ContDiffOn ℝ 4 rw (strip2 uIn uEnd (w VC)) := by
  exact strip2G_sourceChartSolution E hu hVC hV0
    (Model2.isDoubleNullSolution_mono E.solutionEps hcover (strip2_uniqueDiffOn hu hVC))

end CriticalCollapse.RrChainD
