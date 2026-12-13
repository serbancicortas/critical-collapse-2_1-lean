module

public import CriticalCollapse.Proofs.RrChainD.MixedChartCoordinate
public import CriticalCollapse.Proofs.RrChainD.GChartSolution

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set DoubleNull Rrx294 RrChainC GammaCe

/-- Section 6 mixed chart (GT-CONT §2.9, GT-32). The same outgoing
diffeomorphism acts on a closed rectangle and its two characteristic
edges, with the incoming coordinate kept fixed. -/
theorem strip2G_mixedRectangleReparam {ξ ξi : ℝ → ℝ} {uIn t a b : ℝ} (hu : uIn < t)
    (hξ : IsIncrDiffeoOn 4 ξ ξi (Icc a b) (Icc (ξ a) (ξ b))) :
    IsNullReparam 4 id id ξ ξi (Icc uIn t) (Icc uIn t)
      (Icc a b) (Icc (ξ a) (ξ b)) (Icc uIn t ×ˢ Icc a b) (Icc uIn t ×ˢ Icc (ξ a) (ξ b)) := by
  refine ⟨?_, hξ, Subset.rfl, ?_⟩
  · exact
      { ordConnected := ordConnected_Icc
        ordConnected' := ordConnected_Icc
        nontrivial := ⟨uIn,⟨le_rfl,hu.le⟩,t,⟨hu.le,le_rfl⟩,hu.ne⟩
        mapsTo := fun _ hx => hx
        mapsTo_inv := fun _ hx => hx
        leftInvOn := fun _ _ => rfl
        rightInvOn := fun _ _ => rfl
        contDiffOn := contDiffOn_id
        contDiffOn_inv := contDiffOn_id
        strictMonoOn := fun _ _ _ _ hxy => hxy }
  · ext p
    constructor
    · intro hp
      exact ⟨(p.1, ξi p.2), ⟨hp.1, hξ.mapsTo_inv hp.2⟩, Prod.ext rfl (hξ.rightInvOn hp.2)⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hq.1,hξ.mapsTo hq.2⟩

/-- Section 6 mixed chart (GT-CONT §2.9, GT-32). Coverage of the
mixed-coordinate rectangle gives a physical V solution, using the lapse
Jacobian and preserving the scalar and radius values on the entire
closed strip. The statement uses within-interval derivatives at both
endpoints. -/
theorem strip2G_physicalSolution_fromMixed {ξ ξi : ℝ → ℝ} {uIn t VC Λ : ℝ}
    {Q : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hu : uIn < t) (hV : VC < 0)
    (hξ : IsIncrDiffeoOn 4 ξ ξi (Icc VC 0) (Icc (ξ VC) (ξ 0)))
    (hsol : IsDoubleNullSolution 3 Λ Q Ω r φ)
    (hcover : Icc uIn t ×ˢ Icc (ξ VC) (ξ 0) ⊆ Q) :
    IsDoubleNullSolution 3 Λ (strip2 uIn t VC)
      (fun p => Ω (p.1,ξ p.2)*derivWithin ξ (Icc VC 0) p.2)
      (fun p => r (p.1,ξ p.2)) (fun p => φ (p.1,ξ p.2)) := by
  let D := Icc uIn t ×ˢ Icc VC 0
  let D' := Icc uIn t ×ˢ Icc (ξ VC) (ξ 0)
  have hΞ := strip2G_mixedRectangleReparam hu hξ
  have hs : IsDoubleNullSolution 3 Λ D' Ω r φ := Model2.isDoubleNullSolution_mono hsol hcover
    ((uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc
      (hξ.strictMonoOn ⟨le_rfl,hV.le⟩ ⟨hV.le,le_rfl⟩ hV)))
  have hId (x : ℝ) (hx : x ∈ Icc uIn t) : derivWithin id (Icc uIn t) x = 1 :=
    (hasDerivWithinAt_id x _).derivWithin (uniqueDiffOn_Icc hu x hx)
  have hΩ (p : ℝ × ℝ) (hp : p ∈ D) :
      Ω (id p.1,ξ p.2) =
        Ω (p.1,ξ p.2)*derivWithin ξ (Icc VC 0) p.2 /
          (derivWithin id (Icc uIn t) p.1 * derivWithin ξ (Icc VC 0) p.2) := by
    rw [hId _ hp.1, one_mul, mul_div_cancel_right₀ _ (hξ.derivWithin_pos (by norm_num) hp.2).ne']
    rfl
  have hsV := (isDoubleNullSolution_reparam_iff hΞ (fun _ _ => rfl) (fun _ _ => rfl) hΩ).mp hs
  have heq : D = strip2 uIn t VC := by
    ext p
    exact ⟨fun hp => ⟨hp.1.1,hp.1.2,hp.2⟩, fun hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩⟩
  exact heq ▸ hsV

/-- STRIP2-G/J closed-strip regularity (source L.2686 and GT-CONT
§2.9). Transfer a covered mixed development first to physical V, then
to the prescribed zero-normalized w chart. The lapse contains both
successive Jacobians. -/
theorem strip2G_renormalizedSolution_fromMixed {ξ ξi : ℝ → ℝ}
    {uIn uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    {Q : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    (hξ : IsIncrDiffeoOn 4 ξ ξi (Icc VC 0) (Icc (ξ VC) (ξ 0)))
    (hsol : IsDoubleNullSolution 3 Λ Q Ω r φ)
    (hcover : Icc uIn uEnd ×ˢ Icc (ξ VC) (ξ 0) ⊆ Q) :
    let w := tildeV eps a |uEnd|
      (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x))
    let fi := Function.invFunOn w (Icc VC 0)
    let Ωw := fun p : ℝ × ℝ => Ω (p.1,ξ (fi p.2))*
      derivWithin ξ (Icc VC 0) (fi p.2)*Real.exp (-coneLogJacobian E a (fi p.2))
    let rw := fun p : ℝ × ℝ => r (p.1,ξ (fi p.2))
    let φw := fun p : ℝ × ℝ => φ (p.1,ξ (fi p.2))
    IsDoubleNullSolution 3 Λ (strip2 uIn uEnd (w VC)) Ωw rw φw ∧
      ContDiffOn ℝ 3 φw (strip2 uIn uEnd (w VC)) ∧
      ContDiffOn ℝ 3 (fun p => Real.log (Ωw p)) (strip2 uIn uEnd (w VC)) ∧
      ContDiffOn ℝ 4 rw (strip2 uIn uEnd (w VC)) :=
  strip2G_sourceChartSolution E hu hVC hV0
    (strip2G_physicalSolution_fromMixed hu hVC hξ hsol hcover)

end CriticalCollapse.RrChainD
