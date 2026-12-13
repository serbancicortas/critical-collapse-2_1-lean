module

public import CriticalCollapse.Proofs.RrChainD.GChartEdge
public import CriticalCollapse.Proofs.RrChainD.GJetRestriction
public import CriticalCollapse.Proofs.RrChainD.JConeData

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe RrChainB RrChainC Rrx294 DoubleNull

/-- Graph nodes STRIP2-G and STRIP2-J, actual lapse-edge identification
(source L.2686--2690 and STRIP2J-CLOSE section 2.1): every frozen lapse
jet through order three equals the exact normalized whole-cone datum.
The whole-cone and negative-interval derivatives agree by classical
restriction, including the zero endpoint. Only source development coverage
remains as a geometric input; no chart or derivative-matching premise is used. -/
theorem strip2G_actualLapseEdgeJets {uIn uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hu : uIn < uEnd) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    (hcover : strip2 uIn uEnd VC ⊆ E.domainEps) :
    let w := tildeV eps a |uEnd|
      (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x))
    let fi := Function.invFunOn w (Icc VC 0)
    let Dw := strip2 uIn uEnd (w VC)
    let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
      Real.exp (-coneLogJacobian E a (fi p.2))
    let LE := fun x => Real.log (E.OmegaEpsSq (uEnd,x)/
      (2*|uEnd|^a/(E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)))
    ∀ k : ℕ, k ≤ 3 → ∀ V ∈ Icc VC 0,
      ((partialV Dw)^[k] (fun p => Real.log (Ωw p))) (uEnd,w V) =
        ((hatDerivative (coneLogJacobian E a) (Icc VC V0))^[k] LE) V := by
  intro w fi Dw Ωw LE k hk
  have hsub : Icc VC 0 ⊆ Icc VC V0 := Icc_subset_Icc le_rfl hV0
  have hH := strip2G_actualLogJacobianC3 (a := a) E
  have hd4 : IsIncrDiffeoOn 4 w fi (Icc VC 0) (Icc (w VC) 0) :=
    strip2G_actualChartC4 (a := a) E hVC hV0
  have hd : IsIncrDiffeoOn 3 w fi (Icc VC 0) (Icc (w VC) 0) :=
    { hd4 with contDiffOn := hd4.contDiffOn.of_le (by norm_num)
               contDiffOn_inv := hd4.contDiffOn_inv.of_le (by norm_num) }
  have hw0 : w 0 = 0 := by simp [w,tildeV]
  have hwC : w VC < 0 := by
    have h := hd.strictMonoOn ⟨le_rfl,hVC.le⟩ ⟨hVC.le,le_rfl⟩ hVC
    rwa [hw0] at h
  have heq := strip2G_actualChart_eq_integral (a := a) E hV0
  have hJ (x : ℝ) (hx : x ∈ Icc VC 0) :
      derivWithin w (Icc VC 0) x = Real.exp (coneLogJacobian E a x) := by
    rw [derivWithin_congr heq (heq hx)]
    exact (rrF1ChDef_hasDerivWithinAt (hH.continuousOn.mono hsub) hx).derivWithin
      (uniqueDiffOn_Icc hVC x hx)
  have hmap : ContDiffOn ℝ 3 (fun x : ℝ => (uEnd,x)) (Icc VC V0) := by fun_prop
  have hL : ContDiffOn ℝ 3 (fun x => Real.log (E.OmegaSq (uEnd,x))) (Icc VC V0) :=
    (E.solution.2.2.1.comp hmap E.cone).log
      (fun x hx => (E.solution.2.2.2.2.2.1 _ (E.cone x hx)).ne')
  have hT : 0 < |uEnd| := abs_pos.mpr D.ha.ne
  have hLE : ContDiffOn ℝ 3 LE (Icc VC V0) := by
    apply (contDiffOn_const.add hL).congr
    intro x hx
    dsimp [LE]
    rw [rrP_actualLapseNormalization E hx hT,
      Real.log_mul (Real.rpow_pos_of_pos hT _).ne'
        (E.solution.2.2.2.2.2.1 _ (E.cone x hx)).ne']
  have hsol := strip2G_actualChartSolution (a := a) E hu hVC hV0 hcover
  have hcone : ∀ y ∈ Icc (w VC) 0, (uEnd,y) ∈ Dw :=
    fun y hy => ⟨hu.le,le_rfl,hy⟩
  have hdata (x : ℝ) (hx : x ∈ Icc VC 0) : Real.log (Ωw (uEnd,w x)) = LE x := by
    change Real.log (E.OmegaEpsSq (uEnd,fi (w x))*
      Real.exp (-coneLogJacobian E a (fi (w x)))) = _
    rw [hd.leftInvOn hx]
    have hp : 0 < (2*|uEnd|^a/
        (E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)) :=
      Real.rpow_pos_of_pos
        (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hT _))
          (div_pos (E.solution.2.2.2.2.2.1 _ (E.cone x (hsub hx)))
            (E.dRadius_pos x (hsub hx)))) _
    dsimp [coneLogJacobian,LE]
    rw [Real.exp_neg,Real.exp_log hp]
    simp only [div_eq_mul_inv]
  have H := strip2G_chartEdgeJets (by norm_num) hwC hd hJ hsol.1.2.1
    (hLE.mono hsub) hsol.2.2.1 hcone hdata hk
  intro V hV
  exact (H V hV).trans (strip2G_hatJets_restrict hsub (uniqueDiffOn_Icc hVC)
    (uniqueDiffOn_Icc E.hVCV0) hH hLE hk hV)

end CriticalCollapse.RrChainD
