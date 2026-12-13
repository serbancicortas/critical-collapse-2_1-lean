module

public import CriticalCollapse.Proofs.Prio7.SourceThirdScalar
public import CriticalCollapse.Proofs.Prio7.SourceIncomingRadius
public import CriticalCollapse.Proofs.RrChainB.I2ConstructedData

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Ri211 RiEps Elem GammaCe

/-- Graph node RR-63-DC2 (RR-63D-C2 §§3.5–3.8 and 5.1–5.2).
The six C² difference estimates on the same prescribed fields, with
one uniform constant and the I2 absorption condition. -/
theorem rr63Dc2_sourceContract {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ C2 > 0, ∃ uRR > 0, ∃ epsRR > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let f := scalarDifference S.phi S.phiEps eps
      let dr := radiusDifference S.radius S.radiusEps
      ∀ p ∈ D,
        |partialV D (scalarDifferenceForcing D S.radius S.radiusEps S.phi eps) p| ≤
          C*eps*theta⁻¹*S.radius p/|p.2| *|p.1/p.2|^(c^2+theta) ∧
        |partialV D (partialV D f) p| ≤
          C*eps*theta⁻¹^2*S.radius p*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) ∧
        |partialU D (partialV D (partialV D f)) p| ≤
          C*eps*theta⁻¹^2*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) ∧
        |partialU D (partialV D f) p| ≤ C*eps*theta⁻¹*S.radius p*
          |p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta) ∧
        |partialU D (partialV D (partialV D dr)) p| ≤ C*eps*theta⁻¹*|p.1/p.2|^(c^2+1+theta) ∧
        |partialU D (partialU D dr) p| ≤ C*eps*theta⁻¹*|p.1| := by
  intro theta
  obtain ⟨A,hA,TA,hTA,UA,hUA,eA,heA,HA⟩ := rr63Dc2_sourceForcingMixedAndRadius hn hL heta
  obtain ⟨B,hB,TB,hTB,UB,hUB,eB,heB,HB⟩ := rr63Dc2_sourceSecondScalar hn hL heta
  obtain ⟨G,hG,TG,hTG,UG,hUG,eG,heG,HG⟩ := rr63Dc2_sourceThirdScalar hn hL heta
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rr63Dc2_sourceIncomingRadius hn hL heta
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨_,_,_,_,UM,hUM,_,eM,heM,_,_,HM⟩ := rr63Dc2_sourceOutgoingPotential hn hL ht
  let C := A+B+G+R
  let T := max TA (max TB TG)
  let U := min UA (min UB (min UG (min UR UM)))
  let e := min eA (min eB (min eG (min eR eM)))
  have hTA' : TA ≤ T := le_max_left _ _
  have hTB' : TB ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTG' : TG ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,by dsimp [C]; positivity,T,hTA.trans_le hTA',U,
    lt_min hUA (lt_min hUB (lt_min hUG (lt_min hUR hUM))),e,
    lt_min heA (lt_min heB (lt_min heG (lt_min heR heM))),?_⟩
  intro c hc uIn hu hsmall eps he S hdomB hdomE hdB hdE D f dr p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) (0:ℝ) :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo (0:ℝ) (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have reduceT {t : ℝ} (htp : 0 < t) (htT : t ≤ T) : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*t) :=
    hsmall.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have huB : U ≤ UB := (min_le_right _ _).trans (min_le_left _ _)
  have huG : U ≤ UG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have huR : U ≤ UR := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heB' : e ≤ eB := (min_le_right _ _).trans (min_le_left _ _)
  have heG' : e ≤ eG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heR' : e ≤ eR := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨hF1v,hD2uv,hD3r⟩ := HA c hc uIn (liftU (min_le_left _ _)) (reduceT hTA hTA')
    eps (liftE (min_le_left _ _)) S hdomB hdomE hdB hdE p hp
  have hD2v := HB c hc uIn (liftU huB) (reduceT hTB hTB') eps (liftE heB')
    S hdomB hdomE hdB hdE p hp
  have hD3uvv := HG c hc uIn (liftU huG) (reduceT hTG hTG') eps (liftE heG')
    S hdomB hdomE hdB hdE p hp
  have hD2uu := HR c hc uIn (liftU huR) eps (liftE heR') S hdomB hdomE hdB hdE p hp
  have hA' : A ≤ C := by dsimp [C]; linarith only [hB,hG,hR]
  have hB' : B ≤ C := by dsimp [C]; linarith only [hA,hG,hR]
  have hG' : G ≤ C := by dsimp [C]; linarith only [hA,hB,hR]
  have hR' : R ≤ C := by dsimp [C]; linarith only [hA,hB,hG]
  have he0 := he.1.le
  have ht0 : 0 ≤ theta⁻¹ := inv_nonneg.mpr (div_nonneg heta.1.le (by positivity))
  have huM : U ≤ UM := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have heM' : e ≤ eM := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsub := (HM c hc uIn (liftU huM) eps (liftE heM') S hdomB hdomE hdB hdE).1
  have hr := (hdB.1 p (hsub hp)).1
  refine ⟨hF1v.trans ?_,hD2v.trans ?_,hD3uvv.trans ?_,hD2uv.trans ?_,hD3r.trans ?_,hD2uu.trans ?_⟩
  all_goals gcongr

/-- Graph node RR-63-DC2 (RR-63D-C2 §§3.5–3.8 and 5.1–5.2).
Apply the full difference estimate to the constructed source family.
The background identifications and the non-collapsing development
come from the completed Region I construction. -/
theorem rr63Dc2_constructedSourceContract {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ C2 > 0, ∃ uRR > 0, ∃ epsRR > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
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
        let dr := radiusDifference S.radius S.radiusEps
        ∀ p ∈ D,
          |partialV D (scalarDifferenceForcing D S.radius S.radiusEps S.phi eps) p| ≤
            C*eps*theta⁻¹*S.radius p/|p.2| *|p.1/p.2|^(c^2+theta) ∧
          |partialV D (partialV D f) p| ≤
            C*eps*theta⁻¹^2*S.radius p*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) ∧
          |partialU D (partialV D (partialV D f)) p| ≤
            C*eps*theta⁻¹^2*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) ∧
          |partialU D (partialV D f) p| ≤ C*eps*theta⁻¹*S.radius p*
            |p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta) ∧
          |partialU D (partialV D (partialV D dr)) p| ≤ C*eps*theta⁻¹*|p.1/p.2|^(c^2+1+theta) ∧
          |partialU D (partialU D dr) p| ≤ C*eps*theta⁻¹*|p.1| := by
  intro theta
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  obtain ⟨C,hC,T,hT,U,hU,e,he,H⟩ := rr63Dc2_sourceContract hn hL heta
  obtain ⟨UD,hUD,_,eD,heD,_,HD⟩ := RrChainB.rr63Dc2I2_constructedSourceData hn hL ht
  refine ⟨C,hC,T,hT,min U UD,lt_min hU hUD,min e eD,lt_min he heD,?_⟩
  intro c hc uIn hu hsmall eps heps
  have huC : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U UD)).trans hu.1,hu.2⟩
  have huD : uIn ∈ Ico (-UD) 0 :=
    ⟨(neg_le_neg (min_le_right U UD)).trans hu.1,hu.2⟩
  have heC' : eps ∈ Ioo 0 (min e (eps1 uIn)) :=
    ⟨heps.1,lt_min (heps.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (heps.2.trans_le (min_le_right _ _))⟩
  have heD' : eps ∈ Ioo 0 (min eD (eps1 uIn)) :=
    ⟨heps.1,lt_min (heps.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (heps.2.trans_le (min_le_right _ _))⟩
  obtain ⟨S,hDom,hDomE,hO,hr,hf,hdB,hdE⟩ := HD c hc uIn huD eps heD'
  exact ⟨S,hDom,hDomE,hO,hr,hf,hdB,hdE,H c hc uIn huC hsmall eps heC' S hDom hDomE hdB hdE⟩

end CriticalCollapse.Prio7
