module

public import CriticalCollapse.Proofs.RrChainC.DTActual

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe RrChainB Rrx294

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.2, §4.4; source L.2690):
the actual normalized epsilon lapse has the exact first and second data
jets in the renormalized coordinate. The second jet retains the quotient
product L times the background first lapse jet, which is bounded by the
eleventh checked product rather than by an isolated bound for L. -/
theorem strip2Dt_actualLapseJets {uEnd eps Λ vC VC V0 V a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ} (E : NonCollapsingExteriorData D vC VC V0)
    (hV : V ∈ Icc VC V0) :
    let S := Icc VC V0
    let H := coneLogJacobian E a
    let L := fun x => Real.log (E.OmegaSq (uEnd,x))
    let LE := fun x => Real.log (E.OmegaEpsSq (uEnd,x)/
      (2*|uEnd|^a/(E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)))
    hatDerivative H S LE V = Real.exp (-H V)*derivWithin L S V ∧
    hatDerivative H S (hatDerivative H S LE) V = Real.exp (-2*H V)*
      (derivWithin (derivWithin L S) S V+
        eps*(2-eps)*coneRayQuotient E V*derivWithin L S V) := by
  let S := Icc VC V0
  let H := coneLogJacobian E a
  let L := fun x => Real.log (E.OmegaSq (uEnd,x))
  let LE := fun x => Real.log (E.OmegaEpsSq (uEnd,x)/
    (2*|uEnd|^a/(E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)))
  have hT : 0 < |uEnd| := abs_pos.mpr D.ha.ne
  have heq : EqOn LE
      (fun x => Real.log (|uEnd|^(-a*eps*(2-eps)))+L x) S := by
    intro x hx
    dsimp [LE,L]
    rw [rrP_actualLapseNormalization E hx hT,
      Real.log_mul (Real.rpow_pos_of_pos hT _).ne'
        (E.solution.2.2.2.2.2.1 _ (E.cone x hx)).ne']
  have hfirst : EqOn (hatDerivative H S LE) (hatDerivative H S L) S := by
    intro x hx
    change Real.exp (-H x)*derivWithin LE S x = Real.exp (-H x)*derivWithin L S x
    rw [derivWithin_congr heq (heq hx),derivWithin_const_add]
  have hsecond : EqOn (hatDerivative H S (hatDerivative H S LE))
      (hatDerivative H S (hatDerivative H S L)) S := by
    intro x hx
    change Real.exp (-H x)*derivWithin (hatDerivative H S LE) S x =
      Real.exp (-H x)*derivWithin (hatDerivative H S L) S x
    rw [derivWithin_congr hfirst (hfirst hx)]
  have hmap : ContDiffOn ℝ 2 (fun x : ℝ => (uEnd,x)) S := by fun_prop
  have hL : ContDiffOn ℝ 2 L S :=
    ((E.solution.2.2.1.of_le (by norm_num)).comp hmap E.cone).log
      (fun x hx => (E.solution.2.2.2.2.2.1 _ (E.cone x hx)).ne')
  obtain ⟨hH,hjets⟩ := strip2Dt_actualLogJacobianJets (a := a) E
  dsimp only
  constructor
  · exact hfirst hV
  · change hatDerivative H S (hatDerivative H S LE) V = _
    rw [hsecond hV,rrF1ChDef_second (uniqueDiffOn_Icc E.hVCV0)
      (hH.of_le (by norm_num)) hL hV,(hjets V hV).1]
    ring

end CriticalCollapse.RrChainC
