module

public import CriticalCollapse.Proofs.RrChainB.CurveConstructedContract
public import CriticalCollapse.Proofs.EpsChainB.FirstStripMatchingAgreement

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set B0 DoubleNull Elem GammaCe MiscBGB NCData Rij276 Ri211 RiEps Riixi300 RrChainA RrChainB Rrx294

/-- RIIE1-E and RR-64-A (RR-64A-CLOSE §1.3). All landed matching-curve
data, including the complete difference and incoming clauses, come
from one pair of fields. The pair agrees with the standing physical
background and any realization of the prescribed perturbation on
the stated comparison domains. -/
theorem firstStrip_completeMatchingData {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let K₀ := curveCoeffEps (Real.sqrt d) L 0
    let uA := ((2:ℝ)^(33/20:ℝ)*K₀)^(-4/7:ℝ)
    ∃ Ca > 0, ∃ Cg > 0, ∃ Cp > 0, ∃ Cf > 0,
    ∃ Cr > 0, ∃ Cφ > 0, ∃ CFx > 0, ∃ Cl₁ > 0, ∃ Cl₂ > 0, ∃ Cl₃ > 0,
    ∀ eta ∈ Ioc (0:ℝ) 1,
    let theta := eta/(40*(n:ℝ))
    ∃ CC > 0, ∃ CB > 0, ∃ CD > 0, ∃ CE > 0, ∃ CE2 > 0, ∃ CF > 0, ∃ CG > 0,
    ∃ U > 0, ∃ e > 0,
    ∀ uIn ∈ Ico (-(min U uA)) (0:ℝ), ∃ M > 0,
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let a := uEps eps
      let G := regionIEps uIn a c L eps
      let ce := cEps c eps
      let x := ce^2
      let m := 1/(2*(1-x))
      let Strip : Set (ℝ × ℝ) := {p | p.1 ∈ Icc uIn a ∧
        p.2 ∈ Icc (vCurve ce L p.1) (vCurve ce L a)}
      ∃ S : NonCollapsingSolutionData a (epsilonSeam c L eps) eps L,
        S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn ∧ S.domainEps = G ∧
        EqOn S.OmegaSq (bgSourceLapse hn hL uIn) S.domain ∧
        EqOn S.radius (bgSourceRadius hn hL uIn) S.domain ∧
        EqOn S.phi (fun p => (c/b0c n)*bgSourceScalar hn hL uIn p) S.domain ∧
        HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi ∧
        HasCenterData S.domainEps (phiCenterLog ce) S.OmegaEpsSq S.radiusEps S.phiEps ∧
        (∀ Ω r φ Ωe re φe : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 3 L (b0D uIn) Ω r φ →
          HasCenterData (b0D uIn) (phiCenterLog c) Ω r φ →
          IsDoubleNullSolution 3 L G Ωe re φe →
          HasCenterData G (phiCenterLog ce) Ωe re φe →
          (∀ v ∈ Icc a (epsilonSeam c L eps),
            re (a,v) = r (a,v) ∧ φe (a,v) = (1-eps)*φ (a,v)) →
          S.domain ⊆ b0D uIn ∧
          EqOn S.OmegaSq Ω S.domain ∧ EqOn S.radius r S.domain ∧ EqOn S.phi φ S.domain ∧
          EqOn S.OmegaEpsSq Ωe G ∧ EqOn S.radiusEps re G ∧ EqOn S.phiEps φe G) ∧
        (let θC := fun v => Real.sqrt (S.radiusEps (uCurve ce L v,v))*partialV G S.phiEps (uCurve ce L v,v) /
          partialV G S.radiusEps (uCurve ce L v,v)
        let F := phiA ce L θC (fun u => S.phiEps (u,vCurve ce L u))
        let x := ce^2
        let m := 1/(2*(1-x))
        let eₘ := m*(4*m-1)/(6*m-1)
        let V := fun u => negativePowerChart (1-x) (vCurve ce L u)
        let out := fun z =>
          let v := negativePowerChart (1-x)⁻¹ z
          let p := (uCurve ce L v,v)
          (2*m*|z|^(2*m-1))*(partialV G S.phiEps p-partialV Strip F p)
        (∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let X := |u|
          let Y := |p.2|
          let s := Real.sqrt (Y/X)
          let x := ce^2
          let α := x*(x+1)
          let g := S.OmegaEpsSq p/partialV G S.radiusEps p
          let Q := S.radiusEps p*(partialV G S.phiEps p)^2/partialV G S.radiusEps p
          p ∈ G ∧
          |S.phiEps p-(-ce*Real.log X-2*ce*Real.log ((1+s)/2))| ≤ Ca*X^(2-α+(x+1)/2) ∧
          |partialU G S.phiEps p-(ce/X)*(1-s)| ≤ Ca*X^(1-α+(x+1)/2) ∧
          |partialU G S.phiEps p-ce/X| ≤ Ca*X^(1-α) ∧
          |partialV G S.phiEps p-ce/(Y+Real.sqrt (X*Y))| ≤ Ca*X^(1-α) ∧
          |Q-x/Y| ≤ Ca*X^(2-α)/Y ∧
          |S.radiusEps p-(X-Y)/2| ≤ Ca*X^3 ∧
          |partialU G S.radiusEps p+1/2| ≤ Ca*X^2 ∧
          |partialV G S.radiusEps p-1/2| ≤ Ca*X^(2-α) ∧
          X/Ca ≤ S.radiusEps p ∧ S.radiusEps p ≤ Ca*X ∧
          |Real.log g-(Real.log 2-2*x*Real.log (4*s))| ≤ Ca*X^(2-α) ∧
          |g/((4/|L|)*X^(-α))-1| ≤ Ca*X^(2-α) ∧
          |-(derivWithin (vCurveEps c L eps) (Icc uIn a) u)*Q+(x+α)/X| ≤ Ca*X^(1-α)) ∧
        (∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let X := |u|
          let Y := |p.2|
          let x := ce^2
          let α := alphaEps c eps
          let g := S.OmegaEpsSq p/partialV G S.radiusEps p
          p ∈ G ∧
          |g-gammaA ce L p| ≤ Cg*X^(2-2*α) ∧
          |g-gammaA ce L p| ≤ Cg*(X^(x+2-α)*Y^(-x)) ∧
          |partialV G S.radiusEps p-dvRA ce L p| ≤ Cg*X^(2-α)) ∧
        (∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let X := |u|
          let Y := |p.2|
          let α := alphaEps c eps
          p ∈ G ∧ F p = S.phiEps p ∧
          |partialV G S.phiEps p-partialV Strip F p| ≤ Cp*X^(2-α)*|partialV G S.phiEps p| ∧
          |partialV G S.phiEps p-partialV Strip F p| ≤ Cp*X^(3/2-α)*Y^(-1/2:ℝ) ∧
          |partialU G S.phiEps p-partialU Strip F p| ≤ Cp*X^(1-α)*Real.sqrt (Y/X) ∧
          |partialU G S.phiEps p-partialU Strip F p| ≤ Cp*X^(1-α)) ∧
        (∀ z ∈ Icc (V uIn) (V a), |out z| ≤ Cf*|z|^eₘ) ∧
        (∀ u ∈ Icc uIn a, ∀ z ∈ Icc (V u) (V a),
          (∫ w in V u..z, (out w)^2) ≤ Cf*|u|^(2+(4*m-1)/(4*m^2)))) ∧
        (∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let V := -|p.2|^(1/(2*m))
          let J := Icc (-|u|^(1/(2*m))) V
          let R := fun t => S.radiusEps (u,outgoingPowerInverse m t)
          let P := fun t => S.phiEps (u,outgoingPowerInverse m t)
          let Gar := fun t => GarfExact.phi ce (u,outgoingPowerInverse m t)
          let F := fun t => Real.sqrt (R t)*derivWithin P J t
          let W := -V
          let X := |u|
          let μ := 5/2-x/2-x^2
          (|derivWithin R J V| ≤ Cr*W^(2*m-1) ∧
            |iteratedDerivWithin 2 R J V| ≤ Cr*W^(2*m-2) ∧
            |iteratedDerivWithin 3 R J V| ≤ Cr*W^(2*m-3) ∧
            |derivWithin R J V-m*W^(2*m-1)| ≤ Cr*W^(2*m-1)*X^(2-x*(x+1))) ∧
          (|F V| ≤ CFx*W^(m-1) ∧ |derivWithin F J V| ≤ CFx*W^(m-2) ∧
            |iteratedDerivWithin 2 F J V| ≤ CFx*W^(m-3)) ∧
          (Real.sqrt (S.radiusEps p)*|derivWithin (fun t => P t-Gar t) J V| ≤ Cφ*W^(m-1)*X^μ ∧
            Real.sqrt (S.radiusEps p)*|iteratedDerivWithin 2 (fun t => P t-Gar t) J V| ≤ Cφ*W^(m-2)*X^μ ∧
            Real.sqrt (S.radiusEps p)*|iteratedDerivWithin 3 (fun t => P t-Gar t) J V| ≤ Cφ*W^(m-3)*X^μ ∧
            Real.sqrt (S.radiusEps p)*|iteratedDerivWithin 3 (fun t => P t-Gar t) J V| ≤
              Cφ*W^(2*m-3)*X^(-1:ℝ)*X^(1/2:ℝ)) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |iteratedDerivWithin j P J V| ≤ Cφ*X^(-1/2:ℝ)*W^(m-j) ∧
            Real.sqrt (S.radiusEps p)*|iteratedDerivWithin j P J V| ≤ Cφ*W^(m-j)) ∧
          ∀ j : ℕ, 0 < j →
            iteratedDerivWithin j Gar J V =
              (-2*ce)*iteratedDerivWithin j
                (fun t => Real.log (1+|t|^m*X^(-1/2:ℝ))) J V) ∧
        (let ell := logLapseError S.OmegaEpsSq ce
        let h₁ := fun v => eps*(2-eps)*
          (partialV S.domain (partialV S.domain S.radius) (a,v)/partialV S.domain S.radius (a,v))
        let h₂ := fun v => eps*(2-eps)*
          (partialV S.domain (partialV S.domain (partialV S.domain S.radius)) (a,v)/
            partialV S.domain S.radius (a,v)-
            (partialV S.domain (partialV S.domain S.radius) (a,v)/
              partialV S.domain S.radius (a,v))^2)
        let h₃ := derivWithin h₂ (Icc a (epsilonSeam c L eps))
        ∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let X := |u|
          let Y := |p.2|
          let x := ce^2
          let α := x*(x+1)
          let μ := 5/2-x/2-x^2
          let w := min (S.radiusEps p*X^(x+1/2)*Y^(-x-1/2))
            (X^(3/2+(x+1)/2-α)*Y^(-1/2:ℝ))
          p ∈ G ∧
          |partialV G ell p-(if a < p.2 then h₁ p.2 else 0)| ≤ Cl₁*w ∧
          |partialV G ell p-(if a < p.2 then h₁ p.2 else 0)| ≤ Cl₁*Y^(-1:ℝ)*X^μ ∧
          |partialV G ell p| ≤ Cl₁*w+(if a < p.2 then |h₁ p.2| else 0) ∧
          |partialV G (partialV G ell) p+L/2-(if a < p.2 then h₂ p.2 else 0)| ≤
            Cl₂*(X/Y)^(x+1) ∧
          |partialV G (partialV G ell) p+L/2| ≤
            Cl₂*(X/Y)^(x+1)+(if a < p.2 then |h₂ p.2| else 0) ∧
          |partialV G (partialV G (partialV G ell)) p-(if a < p.2 then h₃ p.2 else 0)| ≤
            Cl₃*(X^(x+1)*Y^(-x-2)) ∧
          |partialV G (partialV G (partialV G ell)) p| ≤
            Cl₃*(X^(x+1)*Y^(-x-2))+(if a < p.2 then |h₃ p.2| else 0)) ∧
        ((∀ u ∈ Icc uIn (uEps eps),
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
          |((partialV BE)^[i] phe) (uIn,ρ)-((partialV B)^[i] ph) (uIn,ρ)| ≤ M*eps) := by
  intro d K₀ uA
  obtain ⟨Ca,hCa,Cg,hCg,Cp,hCp,Cf,hCf,Cr,hCr,Cφ,hCφ,CFx,hCFx,Cl₁,hCl₁,Cl₂,hCl₂,
    Cl₃,hCl₃,H⟩ := rr64A_constructedSourceContract hn hL
  refine ⟨Ca,hCa,Cg,hCg,Cp,hCp,Cf,hCf,Cr,hCr,Cφ,hCφ,CFx,hCFx,Cl₁,hCl₁,Cl₂,hCl₂,
    Cl₃,hCl₃,?_⟩
  intro eta heta theta
  obtain ⟨CC,hCC,CB,hCB,CD,hCD,CE,hCE,CE2,hCE2,CF,hCF,CG,hCG,U,hU,e,he,Hcut⟩ := H eta heta
  refine ⟨CC,hCC,CB,hCB,CD,hCD,CE,hCE,CE2,hCE2,CF,hCF,CG,hCG,U,hU,min e 1,
    lt_min he one_pos,?_⟩
  intro uIn hu
  obtain ⟨M,hM,Hcone⟩ := Hcut uIn hu
  refine ⟨M,hM,?_⟩
  intro eps hε c a G ce x m Strip
  have hε' : eps ∈ Ioo 0 (min e (eps1 uIn)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  obtain ⟨S,hB,hG,hO,hR,hP,hC,hCE,hLow,hPower,hLapse,hPair,hIncoming⟩ :=
    Hcone c (b0c_sq_eq n hn) eps hε'
  refine ⟨S,hB,hG,hO,hR,hP,hC,hCE,?_,hLow,hPower,hLapse,hPair,hIncoming⟩
  intro Ω r φ Ωe re φe hBg hBgCentre hEpsSol hEpsCentre hTrace
  have he₁ : eps < 1 := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hce : ce ≠ 0 := mul_ne_zero (sub_pos.mpr he₁).ne' (b0Par_c_pos n hn).ne'
  have hNeg : epsilonSeam c L eps < 0 := vCurveEps_neg c L eps a hL hce (uEps_neg hε.1)
  have hG' : S.domainEps = G := hG
  have hAg := firstStrip_matchingFieldsAgreement hL hε.1 hNeg hBg hBgCentre S hB hC hG hCE
    (hG'.symm ▸ hEpsSol) (hG'.symm ▸ hEpsCentre) hTrace
  rw [hG'] at hAg
  exact hAg

end CriticalCollapse.EpsChainB
