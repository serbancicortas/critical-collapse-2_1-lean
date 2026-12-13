module

public import CriticalCollapse.Proofs.RrChainB.I2ConstructedData
public import CriticalCollapse.Proofs.RrChainB.DBSourceLogJet

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- Graph node RR-63-C (P63-65-RERUNS §3.3): the entire five-clause
I-c/I-d/I-e conclusion for the constructed family. The selected
background, mixed development, full Region I coverage and centre data are
supplied internally. One constant precedes every cone, epsilon and field. -/
theorem rr63C_constructedSourceContract {n : ℕ} {L theta : ℝ}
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
      let g := fun q => S.OmegaSq q/partialV S.domain S.radius q
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      let df := scalarDifference S.phi S.phiEps eps
      let dr := radiusDifference S.radius S.radiusEps
      let dl := logarithmicGammaDifference g ge eps
      let alpha := c^2*(c^2+1)
      ∀ p ∈ D,
        deltaEnergy D df (uEps eps) p ≤ C*eps^2*S.radius p*|p.1|^(2-alpha+alpha*(1-c^2)/c^2-4*theta) ∧
        |dl p| ≤ C*eps*|p.1|^(2-alpha-4*theta) ∧
        |partialV D dr p| ≤ C*eps*(S.radius p)^2*|p.1/p.2|^(c^2+theta) ∧
        |partialU D dr p| ≤ C*eps*S.radius p*|p.1| ∧
        |dr p| ≤ C*eps*(S.radius p)^2*|p.1| := by
  obtain ⟨C,hC,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨UD,hUD,_,eD,heD,_,HD⟩ := rr63Dc2I2_constructedSourceData hn hL ht
  let U := min UC UD
  let e := min eC eD
  refine ⟨C,hC,U,lt_min hUC hUD,e,lt_min heC heD,?_⟩
  intro c hc uIn hu eps he
  have huC : uIn ∈ Ico (-UC) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have heC' : eps ∈ Ioo 0 (min eC (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (he.2.trans_le (min_le_right _ _))⟩
  have heD' : eps ∈ Ioo 0 (min eD (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (he.2.trans_le (min_le_right _ _))⟩
  obtain ⟨S,hB,hE,hO,hr,hphi,hdB,hdE⟩ := HD c hc uIn huD eps heD'
  exact ⟨S,hB,hE,hO,hr,hphi,hdB,hdE,HC c hc uIn huC eps heC' S hB hE hdB hdE⟩

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §§2.3–2.6): the full
I2-prime, I3 and I4 chain for the constructed source family.
The exact absorption threshold is retained, all constants precede c and
the source indices, and no named predecessor or realization premise remains. -/
theorem rr63Dc2I2_constructedSourceContract {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ uRR > 0, ∃ epsRR > 0, ∃ C > 0, ∃ C2 > 0, ∀ c : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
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
        let Z := fun q : ℝ × ℝ => |q.1|^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta)
        ∀ p ∈ D,
          deltaEnergy D f (uEps eps) p ≤ C*theta⁻¹^2*eps^2*(S.radius p)^5*(Z p)^2 ∧
          |f p| ≤ C*eps*theta⁻¹*min ((S.radius p)^3*Z p) ((S.radius p)^2*Z p*|p.2|) ∧
          |partialV D f p| ≤ C*eps*theta⁻¹*(S.radius p)^2*Z p ∧
          |partialU D f p| ≤ C*eps*theta⁻¹*(S.radius p)^2*Z p ∧
          |partialU D (partialV D f) p| ≤ C*eps*theta⁻¹*S.radius p*Z p := by
  obtain ⟨UI,hUI,eI,heI,C,hC,C2,hC2,HI⟩ := rr63Dc2I2_uniformSourceContract hn hL ht
  obtain ⟨UD,hUD,_,eD,heD,_,HD⟩ := rr63Dc2I2_constructedSourceData hn hL ht
  let U := min UI UD
  let e := min eI eD
  refine ⟨U,lt_min hUI hUD,e,lt_min heI heD,C,hC,C2,hC2,?_⟩
  intro c hc uIn hu hsmall eps he
  have huI : uIn ∈ Ico (-UI) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have heI' : eps ∈ Ioo 0 (min eI (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (he.2.trans_le (min_le_right _ _))⟩
  have heD' : eps ∈ Ioo 0 (min eD (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (he.2.trans_le (min_le_right _ _))⟩
  obtain ⟨S,hB,hE,hO,hr,hphi,hdB,hdE⟩ := HD c hc uIn huD eps heD'
  exact ⟨S,hB,hE,hO,hr,hphi,hdB,hdE,HI c hc uIn huI hsmall eps heI' S hB hE hdB hdE⟩

end CriticalCollapse.RrChainB
