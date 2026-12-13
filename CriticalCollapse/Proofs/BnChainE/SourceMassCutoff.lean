module

public import CriticalCollapse.Proofs.BnChainE.SourceMassRoute
public import CriticalCollapse.Proofs.BnChainA.LandedBackgroundContinuity

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set CextO B0 B0x287 Elem BnChainA

/-- Graph node BN-04/route-mgapp.
The inverse integral cutoff lies on the actual background exterior
cone. Positive outgoing radius slope gives the sub-cone inclusion.
The full MG-APP output remains as the named predecessor. -/
theorem bn04_routeMgapp_integral_cutoff_of_inputs
    {n : ℕ} {Λ uIn V0 Vcut εStar : ℝ} {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (huIn : uIn < 0) (huIn1 : -1 < uIn) (hV0 : 0 < V0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωbg rbg φbg)
    (hpos : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) rbg p)
    (hStar : 0 < εStar) (hStar1 : εStar ≤ eps1 uIn)
    (hVcut : 0 ≤ Vcut)
    (hfit : ∀ ε ∈ Ioo 0 εStar, Vcut ≤ bnTildeV n uIn V0 Ωbg rbg ε V0)
    (hMGApp : ∃ εMG > 0, ∀ ε ∈ Ioo (0:ℝ) εMG,
      ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε)
        (Icc 0 (rbg (Elem.uEps ε,V0))) ∧
      Elem.dataMass Λ (rbg (Elem.uEps ε,V0)) (forwardDatum n rbg φbg V0 ε)
        (rbg (Elem.uEps ε,V0)) ≤
        1-(7/4:ℝ)/Elem.dataGamma (rbg (Elem.uEps ε,V0))
          (forwardDatum n rbg φbg V0 ε) (rbg (Elem.uEps ε,V0)) ∧
      1-(7/4:ℝ)/Elem.dataGamma (rbg (Elem.uEps ε,V0))
        (forwardDatum n rbg φbg V0 ε) (rbg (Elem.uEps ε,V0)) < 1 ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ (rbg (Elem.uEps ε,V0))
          (forwardDatum n rbg φbg V0 ε) D Ω r φ →
          D=domainOfDependence (rbg (Elem.uEps ε,V0))) :
    let Vsharp := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ωbg rbg ε) (Icc 0 V0) Vcut
    ∃ εMG > 0, ∀ ε ∈ Ioo (0:ℝ) εMG,
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ (rbg (Elem.uEps ε,V0))
          (forwardDatum n rbg φbg V0 ε) D Ω r φ →
          D=domainOfDependence (rbg (Elem.uEps ε,V0)) ∧
            domainOfDependence (rbg (Elem.uEps ε,Vsharp ε)) ⊆ D := by
  intro Vsharp
  obtain ⟨εMG,hεMG,hroute⟩ := bn04_routeMgapp_source_of_inputs (Vsharp := Vsharp) hMGApp
  refine ⟨min εMG εStar,lt_min hεMG hStar,?_⟩
  intro ε hε D Ω r φ hD
  have hεStar : ε ∈ Ioo 0 εStar := ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  have hu := (bn01_between_iff huIn huIn1 hε.1).mpr (hεStar.2.trans_le hStar1)
  have hExt : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hm : MapsTo (fun V => (uEps ε,V)) (Icc 0 V0) (regionExt uIn V0) :=
    fun _ hV => ⟨hu.1.le,hu.2,hV.1,hV.2⟩
  have hchart := (bnc02_tildeV_C4_diffeomorphism (n := n) hV0 hε.1 ⟨hu.1.le,hu.2⟩
    (hs.2.2.1.mono hExt) (hs.2.2.2.1.mono hExt)
    (fun V hV => hs.2.2.2.2.2.1 _ (hExt (hm hV)))
    (fun V hV => hpos _ (hm hV))).2
  have hcut : Vsharp ε ∈ Icc 0 V0 :=
    hchart.mapsTo_inv (show Vcut ∈ Icc 0 (bnTildeV n uIn V0 Ωbg rbg ε V0) from
      ⟨hVcut,hfit ε hεStar⟩)
  have hreg : ContDiffOn ℝ 4 (fun V => rbg (uEps ε,V)) (Icc 0 V0) :=
    (hs.2.2.2.1.mono hExt).comp (contDiffOn_const.prodMk contDiffOn_id) hm
  have hderiv (V : ℝ) (hV : V ∈ Icc 0 V0) :
      0 < derivWithin (fun W => rbg (uEps ε,W)) (Icc 0 V0) V := by
    have hline : HasDerivWithinAt (fun W : ℝ => (uEps ε,W)) (0,1) (Icc 0 V0) V :=
      (hasDerivWithinAt_const V _ (uEps ε)).prodMk (hasDerivWithinAt_id V _)
    have hd := ((hs.2.2.2.1.mono hExt).differentiableOn (by norm_num) _ (hm hV)).hasFDerivWithinAt
    have he := (hd.comp_hasDerivWithinAt V hline hm).derivWithin (uniqueDiffOn_Icc hV0 V hV)
    simp only [Function.comp_def] at he
    rw [he]
    exact hpos _ (hm hV)
  have hmono := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hreg.continuousOn hderiv
  exact hroute ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
    (hmono.monotoneOn hcut ⟨hV0.le,le_rfl⟩ hcut.2) D Ω r φ hD

end CriticalCollapse.BnChainE
