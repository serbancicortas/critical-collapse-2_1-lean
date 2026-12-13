module

public import CriticalCollapse.Proofs.RrChainB.ConsContract
public import CriticalCollapse.Proofs.RrChainB.I2ConstructedData

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- RR-63-DC2-CONS on the canonical Region I epsilon development. -/
theorem rr63Dc2Cons_constructedSourceContract {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ U > 0, ∃ e > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∃ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
        S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn ∧
        S.domainEps = regionIEps uIn (uEps eps) c L eps ∧
        EqOn S.OmegaSq (MiscBGB.bgSourceLapse hn hL uIn) S.domain ∧
        EqOn S.radius (MiscBGB.bgSourceRadius hn hL uIn) S.domain ∧
        EqOn S.phi (fun p => (c/b0c n)*MiscBGB.bgSourceScalar hn hL uIn p) S.domain ∧
        HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi ∧
        HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps ∧
        let D := S.domainEps
        let chart := Gt36.bondiMap S.radius
        let chartE := Gt36.bondiMap S.radiusEps
        let B := chart '' S.domain
        let BE := chartE '' D
        let inv := Function.invFunOn chart S.domain
        let invE := Function.invFunOn chartE D
        let ph := fun q => S.phi (inv q)
        let phe := fun q => S.phiEps (invE q)
        let gb := fun q => -2*partialU S.domain S.radius (inv q)
        let gbe := fun q => -2*partialU D S.radiusEps (invE q)
        let g := fun q => S.OmegaSq (inv q)/partialV S.domain S.radius (inv q)
        let ge := fun q => S.OmegaEpsSq (invE q)/partialV D S.radiusEps (invE q)
        let N := fun q => BondiConv2.bondiN B (gb q) ph q
        let NE := fun q => BondiConv2.bondiN BE (gbe q) phe q
        ∀ p ∈ D,
          |partialV BE (partialV BE phe) (chartE p)-(1-eps)*partialV B (partialV B ph) (chart p)| ≤
            C*eps*S.radius p/|p.2| *|p.1/p.2|^(c^2+1/2+4*theta) ∧
          |partialV BE NE (chartE p)-(1-eps)*partialV B N (chart p)| ≤
            C*eps*|p.1/p.2|^(c^2+1/2+4*theta) ∧
          |partialV BE (partialV BE gbe) (chartE p)-partialV B (partialV B gb) (chart p)| ≤
            C*eps*|p.1/p.2|^(c^2+1+4*theta) ∧
          |partialV BE (partialV BE ge) (chartE p)-partialV B (partialV B g) (chart p)| ≤
            C*eps*theta⁻¹^3/|p.2|^2*|p.1/p.2|^(c^2+4*theta) := by
  intro theta
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  obtain ⟨C,hC,UC,hUC,eC,heC,HC⟩ := rr63Dc2Cons_sourceContract hn hL heta
  obtain ⟨UD,hUD,_,eD,heD,_,HD⟩ := rr63Dc2I2_constructedSourceData hn hL ht
  let U := min UC UD
  let e := min eC eD
  refine ⟨C,hC,U,lt_min hUC hUD,e,lt_min heC heD,?_⟩
  intro c hc uIn hu eps he
  have liftU {T : ℝ} (h : U ≤ T) : uIn ∈ Ico (-T) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {T : ℝ} (h : e ≤ T) : eps ∈ Ioo 0 (min T (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  obtain ⟨S,hB,hD,hO,hr,hφ,hdB,hdD⟩ :=
    HD c hc uIn (liftU (min_le_right _ _)) eps (liftE (min_le_right _ _))
  exact ⟨S,hB,hD,hO,hr,hφ,hdB,hdD,
    HC c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _)) S hB hD hdB hdD⟩

end CriticalCollapse.RrChainB
