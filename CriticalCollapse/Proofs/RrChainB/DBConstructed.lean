module

public import CriticalCollapse.Proofs.RrChainB.DBContract
public import CriticalCollapse.Proofs.RrChainB.I2ConstructedData

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- RR-63-DB: all source rows hold on the constructed, canonically
identified development. The source realization follows from the
covered mixed development before applying the uniform difference estimates. -/
theorem rr63Db_constructedSourceContract {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ C > 0, ∃ uRR > 0, ∃ epsRR > 0, ∀ c : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∃ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
        S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn ∧
        S.domainEps = regionIEps uIn (uEps eps) c L eps ∧
        EqOn S.OmegaSq (MiscBGB.bgSourceLapse hn hL uIn) S.domain ∧
        EqOn S.radius (MiscBGB.bgSourceRadius hn hL uIn) S.domain ∧
        EqOn S.phi (fun p => (c/b0c n)*MiscBGB.bgSourceScalar hn hL uIn p) S.domain ∧
        HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi ∧
        HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps ∧
      let D := S.domainEps
      let f := scalarDifference S.phi S.phiEps eps
      let dr := radiusDifference S.radius S.radiusEps
      let g := fun q => S.OmegaSq q/partialV D S.radius q
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      let dl := logarithmicGammaDifference g ge eps
      let a := relativeGamma g ge
      let b := relativeRadiusV D S.radius S.radiusEps
      let k := relativeRadius S.radius S.radiusEps
      let P := radiusDifferenceProduct D S.radius S.radiusEps g ge
      let alpha := c^2*(c^2+1)
      let δ := 1+alpha/(2*c^2)-alpha
      ∀ p ∈ D,
        |f p| ≤ C*eps*S.radius p*|p.1|^(δ-2*theta) ∧
        |partialU D f p| ≤ C*eps*|p.1|^(δ-4*theta) ∧
        |partialV D f p| ≤ C*eps*(|p.1|^(c^2+1)*|p.2|^(-c^2)*|p.1/p.2|^theta +
          |p.1|^(δ-4*theta)) ∧
        |partialU D (partialV D dr) p| ≤ C*eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+theta) ∧
        |partialV D (partialV D dr) p| ≤ C*eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+1+theta) ∧
        |partialV D dl p| ≤ C*eps/|p.2| ∧
        (partialU D (partialV D (partialV D dr)) p -
          (L/2)*g p*S.radius p*(1+a p)*(1+k p)*partialV D (partialV D dr) p =
          (L/2)*(partialV D (fun q => S.OmegaSq q*S.radius q) p*P p+
            S.OmegaSq p*S.radius p*((1+b p)*(1+k p)*partialV D a p-
              (1+a p)*(1+k p)*b p*partialV D (partialV D S.radius) p/partialV D S.radius p+
              (1+a p)*(1+b p)*partialV D k p))) ∧
        |scalarDifferenceForcing D S.radius S.radiusEps S.phi eps p| ≤
          C*eps*theta⁻¹*(S.radius p)^2*(|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)) := by
  obtain ⟨C,hC,UC,hUC,eC,heC,HC⟩ := rr63Db_sourceContract hn hL ht
  obtain ⟨UD,hUD,_,eD,heD,_,HD⟩ := rr63Dc2I2_constructedSourceData hn hL ht
  let U := min UC UD
  let e := min eC eD
  refine ⟨C,hC,U,lt_min hUC hUD,e,lt_min heC heD,?_⟩
  intro c hc uIn hu eps he
  have liftU {T : ℝ} (h : U ≤ T) : uIn ∈ Ico (-T) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {T : ℝ} (h : e ≤ T) : eps ∈ Ioo 0 (min T (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  obtain ⟨S,hB,hD,hO,hr,hφ,hdB,hdD⟩ :=
    HD c hc uIn (liftU (min_le_right _ _)) eps (liftE (min_le_right _ _))
  exact ⟨S,hB,hD,hO,hr,hφ,hdB,hdD,
    HC c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _)) S hB hD hdB hdD⟩

end CriticalCollapse.RrChainB
