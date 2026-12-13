module

public import CriticalCollapse.Proofs.RrChainB.ConstructedContracts
public import CriticalCollapse.Proofs.RrChainB.CentreFullRange

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- Graph node RR-63-E (P63-65-RERUNS §3.5): both outgoing gamma
difference estimates on the constructed family. Source realization
and the complete uniform analytic estimates are supplied internally. -/
theorem rr63E_constructedSourceContract {n : ℕ} {L theta : ℝ}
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
      ∀ p ∈ D,
        |ge p-g p| ≤ C*eps*|p.1/p.2|^(c^2+4*theta) ∧
        |partialV D (fun q => ge q-g q) p| ≤
          C*eps*|p.2|⁻¹*|p.1/p.2|^(c^2+4*theta) := by
  obtain ⟨C,hC,UC,hUC,eC,heC,HC⟩ := rr63E_sourceContract hn hL ht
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

/-- Graph node RR-63-DC2-J (RR-63D-C2 §§2.1–2.2): all centre
radius/scalar jets and J2 cancellation on the full constructed Region I
family. The source solution and its complete centre data are constructed,
not postulated. -/
theorem rr63Dc2J_constructedSourceContract {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ uRR > 0, ∃ epsRR > 0, ∀ c : ℝ,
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
      ContDiffOn ℝ 3 (scalarDifference S.phi S.phiEps eps) D ∧
      ∀ s ∈ Icc uIn (uEps eps),
        let g := fun t => S.phiEps (t,t)
        let g2 := derivWithin (derivWithin g (Icc uIn (uEps eps)))
          (Icc uIn (uEps eps)) s
        partialU D S.radiusEps (s,s) = -1/2 ∧
        partialU D (partialV D S.radiusEps) (s,s) = 0 ∧
        partialV D (partialV D S.radiusEps) (s,s) = 0 ∧
        partialU D (partialU D S.radiusEps) (s,s) = 0 ∧
        partialU D S.phiEps (s,s) = partialV D S.phiEps (s,s) ∧
        partialU D (partialV D S.phiEps) (s,s) = g2/8 ∧
        partialV D (partialV D S.phiEps) (s,s) = 3*g2/8 ∧
        partialU D (partialU D S.phiEps) (s,s) = 3*g2/8 ∧
        ∀ i j : ℕ, i+j ≤ 3 →
          (partialU D)^[i] ((partialV D)^[j] (scalarDifference S.phi S.phiEps eps)) (s,s) = 0 := by
  obtain ⟨UC,hUC,eC,heC,HC⟩ := rr63Dc2J_actualRegion hn hL
  obtain ⟨UD,hUD,_,eD,heD,_,HD⟩ := rr63Dc2I2_constructedSourceData hn hL ht
  let U := min UC UD
  let e := min eC eD
  refine ⟨U,lt_min hUC hUD,e,lt_min heC heD,?_⟩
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
  exact ⟨S,hB,hE,hO,hr,hphi,hdB,hdE,by
    have hsB := S.solution
    have hsE := S.solutionEps
    have hdB' := hdB
    have hdE' := hdE
    rw [hB] at hsB hdB'
    rw [hE] at hsE hdE'
    have H := HC c uIn eps hc huC heC' S.OmegaSq S.radius S.phi
      S.OmegaEpsSq S.radiusEps S.phiEps hsB hdB' hsE hdE'
    simpa only [hE] using H⟩

end CriticalCollapse.RrChainB
