module

public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.BdBondi.Identities

@[expose] public section
namespace CriticalCollapse.EpsChainB
open Set BdBondi Gt36

/-- Source L.2561: the first epsilon strip in the physical (u,v) chart. -/
noncomputable def firstStripUV (c Λ uIn ε : ℝ) : Set (ℝ × ℝ) :=
  NCData.regionIIEps uIn (Elem.uEps ε) c Λ ε ∩
    {p | p.2 ≤ NCData.vCurveEps c Λ ε (Elem.uEps ε)}

/-- Source L.2561 and RIIE1-CLOSE E1: the original physical solution
carrier containing Region I and the first Region II strip. -/
noncomputable def firstStripDomain (c Λ uIn ε : ℝ) : Set (ℝ × ℝ) :=
  NCData.regionIEps uIn (Elem.uEps ε) c Λ ε ∪ firstStripUV c Λ uIn ε

/-- Graph node P:region-ii-epsilon-part-1-proposition#bondi-c2-differences,
source L.2616–2621: the COMPLETE six-family RIIE1-BD conclusion gives
all ten explicit printed rows. The radius and scalar fields retain their
original physical derivative domains and the two points use the same
(u,v) label. In particular both one-n rows and gamma order two retain
the printed |V| |u|^(-10) remainder. -/
theorem regionIIEpsilonPart1Proposition_bondiC2Differences_of_inputs
    (n : ℕ) (c Λ η U E : ℝ) (ε₁ : ℝ → ℝ)
    (Ωε rε φε : ℝ → ℝ → ℝ × ℝ → ℝ)
    (Ω r φ : ℝ → ℝ × ℝ → ℝ)
    (hRIIE1BD : ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ ε ∈ Ioo 0 (min E (ε₁ uIn)),
      let D := firstStripDomain c Λ uIn ε
      let DB := regionI c Λ uIn ∪ regionII c Λ uIn
      let γε := bondiGamma D (Ωε uIn ε) (rε uIn ε)
      let γ := bondiGamma DB (Ω uIn) (r uIn)
      let bε := bondiGammabar D (rε uIn ε)
      let b := bondiGammabar DB (r uIn)
      ∀ p ∈ firstStripUV c Λ uIn ε,
        let V := B0.b0Vchart n p.2
        (∀ i : ℕ, i ≤ 2 →
          |((radial D (rε uIn ε))^[i] γε) p-((radial DB (r uIn))^[i] γ) p| ≤
            C*(ε*|p.1|^(-2-(i : ℝ)-η)+ε*|V| *|p.1|^(-10 : ℝ))) ∧
        |bε p-b p| ≤ C*ε*|p.1|^(2-η) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |((radial D (rε uIn ε))^[j] bε) p-((radial DB (r uIn))^[j] b) p| ≤
            C*(ε*|p.1|^(-(j : ℝ)-η)+ε*|V| *|p.1|^(-10 : ℝ))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |((radial D (rε uIn ε))^[j] (φε uIn ε)) p-
            (1-ε)*((radial DB (r uIn))^[j] (φ uIn)) p| ≤
            C*(ε*|p.1|^(-(j : ℝ)-η)+ε*|V| *|p.1|^(-10 : ℝ))) ∧
        |partialU D (φε uIn ε) p-(1-ε)*partialU DB (φ uIn) p| ≤
          C*ε*|p.1|^(1-alphaC c-η) ∧
        |radial D (rε uIn ε) (partialU D (φε uIn ε)) p-
          (1-ε)*radial DB (r uIn) (partialU DB (φ uIn)) p| ≤
          C*(ε*|p.1|^(-2-η)+ε*|V| *|p.1|^(-10 : ℝ))) :
    ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ ε ∈ Ioo 0 (min E (ε₁ uIn)),
      let D := firstStripDomain c Λ uIn ε
      let DB := regionI c Λ uIn ∪ regionII c Λ uIn
      let γε := bondiGamma D (Ωε uIn ε) (rε uIn ε)
      let γ := bondiGamma DB (Ω uIn) (r uIn)
      let bε := bondiGammabar D (rε uIn ε)
      let b := bondiGammabar DB (r uIn)
      ∀ p ∈ firstStripUV c Λ uIn ε,
        let V := B0.b0Vchart n p.2
        |γε p-γ p| ≤ C*(ε*|p.1|^(-2-η)+ε*|V| *|p.1|^(-10 : ℝ)) ∧
        |radial D (rε uIn ε) γε p-radial DB (r uIn) γ p| ≤ C*(ε*|p.1|^(-3-η)+ε*|V| *|p.1|^(-10 : ℝ)) ∧
        |radial D (rε uIn ε) (radial D (rε uIn ε) γε) p-radial DB (r uIn) (radial DB (r uIn) γ) p| ≤ C*(ε*|p.1|^(-4-η)+ε*|V| *|p.1|^(-10 : ℝ)) ∧
        |bε p-b p| ≤ C*ε*|p.1|^(2-η) ∧
        |radial D (rε uIn ε) bε p-radial DB (r uIn) b p| ≤
          C*(ε*|p.1|^(-1-η)+ε*|V| *|p.1|^(-10 : ℝ)) ∧
        |radial D (rε uIn ε) (radial D (rε uIn ε) bε) p-radial DB (r uIn) (radial DB (r uIn) b) p| ≤
          C*(ε*|p.1|^(-2-η)+ε*|V| *|p.1|^(-10 : ℝ)) ∧
        |radial D (rε uIn ε) (φε uIn ε) p-(1-ε)*radial DB (r uIn) (φ uIn) p| ≤
          C*(ε*|p.1|^(-1-η)+ε*|V| *|p.1|^(-10 : ℝ)) ∧
        |radial D (rε uIn ε) (radial D (rε uIn ε) (φε uIn ε)) p-(1-ε)*radial DB (r uIn) (radial DB (r uIn) (φ uIn)) p| ≤
          C*(ε*|p.1|^(-2-η)+ε*|V| *|p.1|^(-10 : ℝ)) ∧
        |partialU D (φε uIn ε) p-(1-ε)*partialU DB (φ uIn) p| ≤
          C*ε*|p.1|^(1-alphaC c-η) ∧
        |radial D (rε uIn ε) (partialU D (φε uIn ε)) p-
          (1-ε)*radial DB (r uIn) (partialU DB (φ uIn)) p| ≤
          C*(ε*|p.1|^(-2-η)+ε*|V| *|p.1|^(-10 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := hRIIE1BD
  refine ⟨C, hC, ?_⟩
  intro uIn huIn ε hε D DB γε γ bε b p hp V
  obtain ⟨hg,hb,hbd,hφd,hN,hNr⟩ := h uIn huIn ε hε p hp
  refine ⟨?_,?_,?_,hb,?_,?_,?_,?_,hN,hNr⟩
  · simpa using hg 0 (by omega)
  · simpa [show (-2 : ℝ)-1 = -3 by norm_num] using hg 1 (by omega)
  · simpa [Function.iterate_succ_apply, show (-2 : ℝ)-2 = -4 by norm_num] using hg 2 (by omega)
  · simpa using hbd 1 (by omega) (by omega)
  · simpa [Function.iterate_succ_apply] using hbd 2 (by omega) (by omega)
  · simpa using hφd 1 (by omega) (by omega)
  · simpa [Function.iterate_succ_apply] using hφd 2 (by omega) (by omega)

end CriticalCollapse.EpsChainB
