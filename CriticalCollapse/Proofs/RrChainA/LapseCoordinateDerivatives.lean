module

public import CriticalCollapse.Proofs.RrChainA.InverseCoordinate

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set GammaCe Rrx294

/-- Graph node RR-P, P6-prime (P63-65-RERUNS L154–159;
arXiv v1 L.2742): the literal source lapse-log relation differentiates on the
closed outgoing interval. The derivatives are computed within that interval,
with source regularity derived from the actual fields. -/
theorem rrP_actualOutgoingLapseLogDerivative {u eps Λ vC VC V0 : ℝ}
    {D : NonCollapsingInteriorData u eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0) (hVC : VC < 0) (hV0 : 0 ≤ V0) :
    ∀ V ∈ Icc VC 0,
      derivWithin (fun V => Real.log (E.OmegaEpsSq (u,V))) (Icc VC 0) V =
        derivWithin (fun V => Real.log (E.OmegaSq (u,V))) (Icc VC 0) V -
          eps*(2-eps)*derivWithin (fun V => Real.log
            (E.OmegaSq (u,V)/partialV E.domain E.radius (u,V))) (Icc VC 0) V := by
  have hcone : MapsTo (fun V : ℝ => (u,V)) (Icc VC 0) E.domain :=
    fun V hV => E.cone V ⟨hV.1,hV.2.trans hV0⟩
  have hpath : ContDiffOn ℝ 1 (fun V : ℝ => (u,V)) (Icc VC 0) := by fun_prop
  have hO : ContDiffOn ℝ 1 (fun V => Real.log (E.OmegaSq (u,V))) (Icc VC 0) :=
    ((E.solution.2.2.1.of_le (by norm_num)).comp hpath hcone).log
      (fun V hV => (E.solution.2.2.2.2.2.1 _ (hcone hV)).ne')
  have hg (V : ℝ) (hV : V ∈ Icc VC 0) :=
    (solution_logGamma_derivative E.solution E.cone E.dRadius_pos
      ⟨hV.1,hV.2.trans hV0⟩).mono (Icc_subset_Icc le_rfl hV0)
  intro V hV
  have hgd := (hg V hV).differentiableWithinAt.hasDerivWithinAt
  have hOd := (hO.differentiableOn (by norm_num) V hV).hasDerivWithinAt
  have hd := ((hOd.sub (hgd.const_mul (eps*(2-eps)))).add_const
    (eps*(2-eps)*Real.log 2))
  have heq : EqOn (fun V => Real.log (E.OmegaEpsSq (u,V)))
      (fun V => Real.log (E.OmegaSq (u,V))-
        eps*(2-eps)*Real.log (E.OmegaSq (u,V)/partialV E.domain E.radius (u,V))+
          eps*(2-eps)*Real.log 2) (Icc VC 0) :=
    fun V hV => rrP_actualLapseLogRelation E ⟨hV.1,hV.2.trans hV0⟩
  exact (hd.congr_of_mem heq hV).derivWithin (uniqueDiffOn_Icc hVC V hV)

/-- Graph node RR-P, P6-prime (P63-65-RERUNS L154–159): after the
actual integral coordinate normalization, the outgoing logarithmic lapse
derivative is exactly the inverse Jacobian times the actual background
logarithmic lapse derivative. The closed image endpoints are included. -/
theorem rrP_actualNormalizedLapseLogDerivative {eps c Λ vC VC V0 : ℝ}
    (D : NonCollapsingInteriorData (Elem.uEps eps) eps Λ)
    (E : NonCollapsingExteriorData D vC VC V0)
    (heps : 0 < eps) (hVC : VC < 0) (hV0 : 0 ≤ V0) :
    let a := Elem.uEps eps
    let T := |a|
    let g := fun V => E.OmegaSq (a,V)/partialV E.domain E.radius (a,V)
    let w := tildeV eps (c^2) T g
    let inv := inverseV w VC
    let I := Icc (w VC) 0
    let normal := fun x => E.OmegaEpsSq (a,inv x)/derivWithin w (Icc VC 0) (inv x)
    ∀ x ∈ I,
      derivWithin (fun x => Real.log (normal x)) I x =
        derivWithin inv I x *
          partialV E.domain (fun q => Real.log (E.OmegaSq q)) (a,inv x) := by
  intro a T g w inv I normal
  have HI := rrP_actualInverseCoordinate (c := c) D E heps hVC hV0
  have HN := rrP_actualCoordinateNormalization (c := c) D E heps hVC hV0
  have hmap : MapsTo inv I (Icc VC 0) := HI.2.2.2.1
  have hO : ContDiffOn ℝ 1 (fun q => Real.log (E.OmegaSq q)) E.domain :=
    (E.solution.2.2.1.of_le (by norm_num)).log
      (fun q hq => (E.solution.2.2.2.2.2.1 q hq).ne')
  have hT : 0 < T := abs_pos.mpr (Elem.uEps_neg heps).ne
  have hscale : 0 < T^(-(c^2)*eps*(2-eps)) := Real.rpow_pos_of_pos hT _
  intro x hx
  have hV := hmap hx
  have hp := E.cone _ ⟨hV.1,hV.2.trans hV0⟩
  have htrace := (trace_hasDerivWithinAt E.cone
    (hO.differentiableOn (by norm_num) (a,inv x) hp)).mono (Icc_subset_Icc le_rfl hV0)
  have hder := htrace.comp x (HI.2.2.2.2.2.2.2 x hx).1 hmap
  have heq : EqOn (fun y => Real.log (normal y))
      (fun y => Real.log (E.OmegaSq (a,inv y))+
        Real.log (T^(-(c^2)*eps*(2-eps)))) I := by
    intro y hy
    have hVy := hmap hy
    dsimp only [normal]
    rw [(HN (inv y) hVy).2.2.2,
      Real.log_mul hscale.ne' (E.solution.2.2.2.2.2.1 _ (E.cone _ ⟨hVy.1,hVy.2.trans hV0⟩)).ne']
    ring
  have hd := (hder.add_const (Real.log (T^(-(c^2)*eps*(2-eps))))).congr_of_mem heq hx
  rw [hd.derivWithin (uniqueDiffOn_Icc HI.2.1 x hx),(HI.2.2.2.2.2.2.2 x hx).2.1]
  ring

end CriticalCollapse.RrChainA
