module

public import CriticalCollapse.Proofs.Prio12.MixedConeRay
public import CriticalCollapse.Proofs.BnChainA.ActualCommonCone
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.Rm267.RootM

@[expose] public section

namespace CriticalCollapse.Prio12

open Set B0 B0x287 Elem GammaCe BnChainA Geom Gcc258 LocRi191
open scoped ContDiff

/-- A source application of the mixed continuation datum at the perturbed
cone. The same physical radius, scalar and lapse witnesses supply the
mixed datum and determine the maximal mixed backward development. The
negative cutoff may be chosen above any admissible first-strip edge. -/
theorem gtContDm6_sourceCommonMixedDevelopment
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∃ epsCap > 0, ∀ (κ : ℝ) (Ω2 radius scalar : ℝ × ℝ → ℝ),
    ∀ (_hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 radius scalar ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => radius (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => scalar (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        radius (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 radius (u,b0VGamma n u) = 0 ∧
        scalar (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) radius (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2)
    (_hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) radius p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)),
    HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
      (paperLapse n Ω2) (fun p => radius (toUV n p)) (fun p => scalar (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) epsCap,
    ∀ vEnd ∈ Ioo (uEps eps) (0 : ℝ),
      let a := uEps eps
      let L := b0VGamma n a
      ∃ vStar ∈ Ioo vEnd (0 : ℝ), ∃ O R P G : ℝ → ℝ,
        O a = 1 ∧
        (∀ V ∈ Icc L V0, R V = radius (a,V) ∧ P V = (1-eps)*scalar (a,V)) ∧
        (∀ V ∈ Ico L 0,
          G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
        let H := bnc01CommonCoordinate n vStar
        let X₂ := H V0
        let F := Function.invFunOn H (Icc L V0)
        let XL := fun ξ => (R (F ξ),Real.log (derivWithin F (Icc a X₂) ξ*G (F ξ)),P (F ξ))
        let a₀ := fun u => -((1-eps)*b0c n)*Real.log (-u)
        ∃ δ > 0, ∃ Ωc rc φc : ℝ × ℝ → ℝ,
          MixedData 3 Λ uIn a X₂ δ a₀ XL Ωc rc φc ∧
          ∃ d : BackwardDevelopment 3 Λ (kM uIn a X₂) (dataM uIn a X₂)
            centerLine a₀ (fun p => Real.exp (mixedDatum a a₀ XL p).2.1)
            (fun p => (mixedDatum a a₀ XL p).1) (fun p => (mixedDatum a a₀ XL p).2.2),
          IsMaximalBackwardDevelopment d := by
  obtain ⟨U,hU,H⟩ := gtContDm6_sourceConeRay n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro uIn huIn V0 hV0
  obtain ⟨epsCap,hepsCap,Hcap⟩ := H uIn huIn V0 hV0
  refine ⟨epsCap,hepsCap,?_⟩
  intro κ Ω2 radius scalar hB0SOL hB0EXTPOS hc eps heps vEnd hvEnd a L
  obtain ⟨haIn,_,O,R,P,G,hdata,hO,hGneg,hR,hP,hG,hGp,hRv,hRay⟩ :=
    Hcap κ Ω2 radius scalar hB0SOL hB0EXTPOS eps heps
  obtain ⟨vStar,hvI⟩ := exists_between hvEnd.2
  refine ⟨vStar,hvI,O,R,P,G,hO,hdata,hGneg,?_⟩
  have ha : a < vStar := hvEnd.1.trans hvI.1
  have hs := (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV0.1 hB0SOL.1).1
  obtain ⟨δ,hδ,Ωc,rc,φc,hM,_⟩ := bndO1_mixed_data_from_source_cone
    hn hΛ haIn ha hvI.2 ⟨hV0.1.le,le_rfl⟩ hs hc hdata hO hGneg hR hP hG hGp hRv hRay
  obtain ⟨d,hmax,_,_⟩ := Rm267.gtContM_of_data hΛ hM
  exact ⟨δ,hδ,Ωc,rc,φc,hM,d,hmax⟩

end CriticalCollapse.Prio12
