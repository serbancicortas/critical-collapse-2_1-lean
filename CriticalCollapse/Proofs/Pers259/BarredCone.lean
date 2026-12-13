module

public import CriticalCollapse.Proofs.Pers259.ConeTrace
public import CriticalCollapse.Proofs.Pers251.CnCompetitor

@[expose] public section
namespace CriticalCollapse.Pers259
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 DoubleNull ZClass Loc4 Loc4b ReadyD179
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-open, O3:
finite Z₂ in the centre-normalised gauge supplies the third barred cone-radius Hölder jet,
without any model top₂ or gauge-third-jet premise. -/
theorem gtCtPersL_jOpen_barred_cone_third_holder {Λ R a α u ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u (u+ℓ) ⊆ BdBondi.lowerRegion a D)
    (hz : zTwoCn α Ω r φ u ℓ < ⊤) :
    holderSemi1 (α-1/2) (Icc u (u+cnConeLength r u ℓ))
      (iteratedDerivWithin 3 (fun v => cnField r u ℓ r (u,v))
        (Icc u (u+cnConeLength r u ℓ))) < ⊤ := by
  obtain ⟨hδ,htri,_,_⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  have hQD : centreTriangle u (u+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  obtain ⟨_,hs,_,_,_⟩ := Pers251.gtCtPersL_jOpen_cnSolution hdev hℓ hQD
  let Q := centreTriangle u (u+cnConeLength r u ℓ)
  let E := rhoTDomain Q
  have hZ : zTwo α E (cnTriple Ω r φ u ℓ) < ⊤ := by
    unfold zTwoCn at hz
    rw [htri,Znorm186.levelTwoSize_eq_zTwo] at hz
    exact hz
  have hbound : c3xWeightedDerivativeSize 3 α E (cnTriple Ω r φ u ℓ).1 ≤
      zTwo α E (cnTriple Ω r φ u ℓ) := by
    rw [Znorm186.weightedSize_eq_zTop]
    exact le_self_add.trans le_self_add
  have hcomp (i : Fin 4) :
      holderSemi (α-1/2) E (thirdPartials E (pullbackRhoT (cnField r u ℓ r)) i) ≤
        zTwo α E (cnTriple Ω r φ u ℓ) := by
    obtain ⟨w,hw⟩ := thirdPartial_is_word E (pullbackRhoT (cnField r u ℓ r)) i
    rw [hw]
    exact le_self_add.trans ((le_iSup (fun w : Fin 3 → Bool =>
      zSemi α E ((List.ofFn w).foldr (fun b g => pd E b g)
        (pullbackRhoT (cnField r u ℓ r)))) w).trans hbound)
  have hU := uniqueDiffOn_centreTriangle (show u < u+cnConeLength r u ℓ by linarith)
  have hacc : Q ⊆ closure (interior Q) :=
    fun p hp => mem_closure_interior_centreTriangle (by linarith : u < u+cnConeLength r u ℓ) hp
  apply (vertical_third_holder_of_canonical (D := Q) (A := E) (C := (zTwo α E (cnTriple Ω r φ u ℓ)).toReal) hU hacc
    (uniqueDiffOn_Icc (by linarith : u < u+cnConeLength r u ℓ)) hs.2.2.2.1
    (fun v hv => ⟨le_rfl,hv.1,hv.2⟩)
    (fun v hv => by change rhoTInv (rhoTMap (u,v)) ∈ Q; rw [rhoTInv_rhoTMap]; exact ⟨le_rfl,hv.1,hv.2⟩)
    (by linarith : 0 ≤ α-1/2) ENNReal.toReal_nonneg ?_).trans_lt ENNReal.ofReal_lt_top
  intro i
  exact (hcomp i).trans (le_of_eq (ENNReal.ofReal_toReal hZ.ne).symm)

end CriticalCollapse.Pers259
