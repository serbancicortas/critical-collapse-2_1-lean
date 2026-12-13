module

public import CriticalCollapse.Proofs.RrChainB.CurveDifference
public import CriticalCollapse.Proofs.RrChainB.FConstructed

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem Rrx294

/-- Graph node RR-64-A (D), RR-64A-CLOSE §2.5.
The canonical source development satisfies the full curve restriction
and the equal-radius initial comparison on the same pair of fields. -/
theorem rr64A_constructedCurveDifferences {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let K₀ := curveCoeffEps (Real.sqrt d) L 0
    let uA := ((2:ℝ)^(33/20:ℝ)*K₀)^(-4/7:ℝ)
    ∃ CC > 0, ∃ CB > 0, ∃ CD > 0, ∃ CE > 0, ∃ CE2 > 0, ∃ CF > 0, ∃ CG > 0,
    ∃ U > 0, ∃ e > 0,
      ∀ uIn ∈ Ico (-(min U uA)) (0:ℝ), ∃ M > 0,
      ∀ c : ℝ, c^2 = d →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∃ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn ∧
      S.domainEps = regionIEps uIn (uEps eps) c L eps ∧
      EqOn S.OmegaSq (MiscBGB.bgSourceLapse hn hL uIn) S.domain ∧
      EqOn S.radius (MiscBGB.bgSourceRadius hn hL uIn) S.domain ∧
      EqOn S.phi (fun p => (c/b0c n)*MiscBGB.bgSourceScalar hn hL uIn p) S.domain ∧
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi ∧
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps ∧
      (∀ u ∈ Icc uIn (uEps eps),
      let p := (u,vCurveEps c L eps u)
      p ∈ S.domainEps ∧
      (let D := S.domainEps
       let g := fun q => S.OmegaSq q/partialV S.domain S.radius q
       let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
       let df := scalarDifference S.phi S.phiEps eps
       let dr := radiusDifference S.radius S.radiusEps
       let dl := logarithmicGammaDifference g ge eps
       let alpha := c^2*(c^2+1)
       (deltaEnergy D df (uEps eps) p ≤ CC*eps^2*S.radius p*|p.1|^(2-alpha+alpha*(1-c^2)/c^2-4*theta) ∧
         |dl p| ≤ CC*eps*|p.1|^(2-alpha-4*theta) ∧
         |partialV D dr p| ≤ CC*eps*(S.radius p)^2*|p.1/p.2|^(c^2+theta) ∧
         |partialU D dr p| ≤ CC*eps*S.radius p*|p.1| ∧
         |dr p| ≤ CC*eps*(S.radius p)^2*|p.1|)) ∧
      (let D := S.domainEps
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
       (|f p| ≤ CB*eps*S.radius p*|p.1|^(δ-2*theta) ∧
         |partialU D f p| ≤ CB*eps*|p.1|^(δ-4*theta) ∧
         |partialV D f p| ≤ CB*eps*(|p.1|^(c^2+1)*|p.2|^(-c^2)*|p.1/p.2|^theta +
           |p.1|^(δ-4*theta)) ∧
         |partialU D (partialV D dr) p| ≤ CB*eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+theta) ∧
         |partialV D (partialV D dr) p| ≤ CB*eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+1+theta) ∧
         |partialV D dl p| ≤ CB*eps/|p.2| ∧
         (partialU D (partialV D (partialV D dr)) p -
           (L/2)*g p*S.radius p*(1+a p)*(1+k p)*partialV D (partialV D dr) p =
           (L/2)*(partialV D (fun q => S.OmegaSq q*S.radius q) p*P p+
             S.OmegaSq p*S.radius p*((1+b p)*(1+k p)*partialV D a p-
               (1+a p)*(1+k p)*b p*partialV D (partialV D S.radius) p/partialV D S.radius p+
               (1+a p)*(1+b p)*partialV D k p))) ∧
         |scalarDifferenceForcing D S.radius S.radiusEps S.phi eps p| ≤
           CB*eps*theta⁻¹*(S.radius p)^2*(|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)))) ∧
      (let D := S.domainEps
       let f := scalarDifference S.phi S.phiEps eps
       let dr := radiusDifference S.radius S.radiusEps
       (|partialV D (scalarDifferenceForcing D S.radius S.radiusEps S.phi eps) p| ≤
           CD*eps*theta⁻¹*S.radius p/|p.2| *|p.1/p.2|^(c^2+theta) ∧
         |partialV D (partialV D f) p| ≤
           CD*eps*theta⁻¹^2*S.radius p*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) ∧
         |partialU D (partialV D (partialV D f)) p| ≤
           CD*eps*theta⁻¹^2*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) ∧
         |partialU D (partialV D f) p| ≤
           CD*eps*theta⁻¹*S.radius p*|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta) ∧
         |partialU D (partialV D (partialV D dr)) p| ≤ CD*eps*theta⁻¹*|p.1/p.2|^(c^2+1+theta) ∧
         |partialU D (partialU D dr) p| ≤ CD*eps*theta⁻¹*|p.1|)) ∧
      (let D := S.domainEps
       let g := fun q => S.OmegaSq q/partialV S.domain S.radius q
       let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
       (|ge p-g p| ≤ CE*eps*|p.1/p.2|^(c^2+4*theta) ∧
         |partialV D (fun q => ge q-g q) p| ≤
           CE*eps*|p.2|⁻¹*|p.1/p.2|^(c^2+4*theta))) ∧
      (let D := S.domainEps
       let g := fun q => S.OmegaSq q/partialV D S.radius q
       let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
       (|partialV D (partialV D (fun q => ge q-g q)) p| ≤
           CE2*eps*theta⁻¹^3/|p.2|^2*|p.1/p.2|^(c^2+4*theta))) ∧
      (let D := S.domainEps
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
       ((∀ i : ℕ, i ≤ 2 →
           |((partialV BE)^[i] ge) (chartE p)-((partialV B)^[i] g) (chart p)| ≤
             CF*(eps*|p.2|^(-(i : ℝ))*|p.1/p.2|^(c^2+4*theta))) ∧
         |gbe (chartE p)-gb (chart p)| ≤ CF*(eps*S.radius p*|p.1|^(1-4*theta)) ∧
         (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
           |((partialV BE)^[j] gbe) (chartE p)-((partialV B)^[j] gb) (chart p)| ≤
             CF*(eps*(S.radius p)^(2-j)*|p.1/p.2|^(c^2+(j : ℝ)-1+4*theta))) ∧
         (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
           |((partialV BE)^[j] phe) (chartE p)-(1-eps)*((partialV B)^[j] ph) (chart p)| ≤
             CF*(eps*S.radius p*|p.2|^(1-(j : ℝ))*|p.1/p.2|^(c^2+1/2+4*theta))) ∧
         |NE (chartE p)-(1-eps)*N (chart p)| ≤
           CF*(eps*|p.1|^(1+c^2*(c^2+1)/(2*c^2)-c^2*(c^2+1)-4*theta)) ∧
         |partialV BE NE (chartE p)-(1-eps)*partialV B N (chart p)| ≤
           CF*(eps*|p.1/p.2|^(c^2+1/2+4*theta)))) ∧
      (let D := S.domainEps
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
       (|partialV BE (partialV BE phe) (chartE p)-(1-eps)*partialV B (partialV B ph) (chart p)| ≤
           CG*eps*S.radius p/|p.2| *|p.1/p.2|^(c^2+1/2+4*theta) ∧
         |partialV BE NE (chartE p)-(1-eps)*partialV B N (chart p)| ≤
           CG*eps*|p.1/p.2|^(c^2+1/2+4*theta) ∧
         |partialV BE (partialV BE gbe) (chartE p)-partialV B (partialV B gb) (chart p)| ≤
           CG*eps*|p.1/p.2|^(c^2+1+4*theta) ∧
         |partialV BE (partialV BE ge) (chartE p)-partialV B (partialV B g) (chart p)| ≤
           CG*eps*theta⁻¹^3/|p.2|^2*|p.1/p.2|^(c^2+4*theta))) ) ∧
      let chart := Gt36.bondiMap S.radius
      let chartE := Gt36.bondiMap S.radiusEps
      let B := chart '' S.domain
      let BE := chartE '' S.domainEps
      let ph := fun q => S.phi (Function.invFunOn chart S.domain q)
      let phe := fun q => S.phiEps (Function.invFunOn chartE S.domainEps q)
      ∀ ρ : ℝ, (uIn,ρ) ∈ BE → (uIn,ρ) ∈ B ∧
        ∀ i : ℕ, i ≤ 2 →
          |((partialV BE)^[i] phe) (uIn,ρ)-((partialV B)^[i] ph) (uIn,ρ)| ≤ M*eps := by
  intro theta d K₀ uA
  obtain ⟨CC,hCC,CB,hCB,CD,hCD,CE,hCE,CE2,hCE2,CF,hCF,CG,hCG,UD,hUD,eD,heD,HD⟩ :=
    rr64A_sourceCurveDifferences hn hL heta
  obtain ⟨_,_,UF,hUF,eF,heF,HF⟩ := rr63F_constructedSourceContract hn hL heta
  let U := min UD UF
  let e := min eD eF
  refine ⟨CC,hCC,CB,hCB,CD,hCD,CE,hCE,CE2,hCE2,CF,hCF,CG,hCG,
    U,lt_min hUD hUF,e,lt_min heD heF,?_⟩
  intro uIn hu
  have hUF' : uIn ∈ Ico (-UF) (0:ℝ) :=
    ⟨(neg_le_neg ((min_le_left _ _).trans (min_le_right UD UF))).trans hu.1,hu.2⟩
  have hUD' : uIn ∈ Ico (-(min UD uA)) (0:ℝ) :=
    ⟨(neg_le_neg (min_le_min_right _ (min_le_left UD UF))).trans hu.1,hu.2⟩
  obtain ⟨M,hM,H⟩ := HF uIn hUF'
  refine ⟨M,hM,?_⟩
  intro c hc eps he
  have hEps {r : ℝ} (hr : e ≤ r) : eps ∈ Ioo 0 (min r (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans hr))
      (he.2.trans_le (min_le_right _ _))⟩
  obtain ⟨S,hB,hD,hO,hr,hφ,hdB,hdD,_,hIeq⟩ :=
    H c hc eps (hEps (min_le_right _ _))
  exact ⟨S,hB,hD,hO,hr,hφ,hdB,hdD,
    HD c hc uIn hUD' eps (hEps (min_le_left _ _)) S hB hD hdB hdD,hIeq⟩

end CriticalCollapse.RrChainB
