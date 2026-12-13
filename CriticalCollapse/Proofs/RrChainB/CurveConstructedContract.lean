module

public import CriticalCollapse.Proofs.RrChainB.CurveLowRows
public import CriticalCollapse.Proofs.RrChainB.CurveChartRows
public import CriticalCollapse.Proofs.RrChainB.CurveLapseRows
public import CriticalCollapse.Proofs.RrChainB.CurveDifferenceConstructed

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData Elem Rrx294 MiscBGB RrChainA Ri211 RiEps GammaCe Rij276 EpsChainB Riixi300

/-- Graph node RR-64-A (RR-64A-CLOSE §1.3). The basic data,
approximate-system data, power-chart jets, anomaly-corrected lapse data
and comparison rows are simultaneous on the same prescribed matching curve. -/
theorem rr64A_constructedSourceContract {n : ℕ} {L : ℝ}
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
    ∀ c : ℝ, c^2 = d →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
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
  obtain ⟨Ca,hCa,Cg,hCg,Cp,hCp,Cf,hCf,Ul,hUl,el,hel,Hl⟩ := rr64A_sourceCurveLowRows hn hL
  obtain ⟨Cr,hCr,Cφ,hCφ,CFx,hCFx,Uc,hUc,ec,hec,Hc⟩ := rr64A_sourceCurveChartRows hn hL
  obtain ⟨Cl₁,hCl₁,Cl₂,hCl₂,Cl₃,hCl₃,Uo,hUo,eo,heo,Ho⟩ := rr64A_sourceCurveLapseRows hn hL
  refine ⟨Ca,hCa,Cg,hCg,Cp,hCp,Cf,hCf,Cr,hCr,Cφ,hCφ,CFx,hCFx,Cl₁,hCl₁,Cl₂,hCl₂,Cl₃,hCl₃,?_⟩
  intro eta heta theta
  obtain ⟨CC,hCC,CB,hCB,CD,hCD,CE,hCE,CE2,hCE2,CF,hCF,CG,hCG,Ud,hUd,ed,hed,Hd⟩ :=
    rr64A_constructedCurveDifferences hn hL heta
  let eP := min (1/16:ℝ) (1/(16*(1+|Real.log |L|/Real.log 4|)))
  let U := min 1 (min Ud (min Ul (min Uc Uo)))
  let e := min eP (min ed (min el (min ec eo)))
  refine ⟨CC,hCC,CB,hCB,CD,hCD,CE,hCE,CE2,hCE2,CF,hCF,CG,hCG,
    U,lt_min zero_lt_one (lt_min hUd (lt_min hUl (lt_min hUc hUo))),
    e,lt_min (by dsimp [eP]; positivity) (lt_min hed (lt_min hel (lt_min hec heo))),?_⟩
  intro uIn hu
  have hCut {W : ℝ} (hUW : U ≤ W) : uIn ∈ Ico (-(min W uA)) 0 :=
    ⟨(neg_le_neg (min_le_min_right _ hUW)).trans hu.1,hu.2⟩
  have hRest : U ≤ min Ud (min Ul (min Uc Uo)) := min_le_right _ _
  have hUlo : U ≤ min Ul (min Uc Uo) := hRest.trans (min_le_right _ _)
  have hUhi : U ≤ min Uc Uo := hUlo.trans (min_le_right _ _)
  obtain ⟨M,hM,Hd⟩ := Hd uIn (hCut (hRest.trans (min_le_left _ _)))
  refine ⟨M,hM,?_⟩
  intro c hc eps he a G ce x m Strip
  have hEps {E : ℝ} (hEE : e ≤ E) : eps ∈ Ioo 0 (min E (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ hEE)⟩
  have heP : eps ∈ Ioc 0 eP :=
    ⟨he.1,he.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have heRest : e ≤ min ed (min el (min ec eo)) := min_le_right _ _
  have heLo : e ≤ min el (min ec eo) := heRest.trans (min_le_right _ _)
  have heHi : e ≤ min ec eo := heLo.trans (min_le_right _ _)
  obtain ⟨S,hSB,hSG,hSO,hSR,hSP,hSC,hSD,hDiff,hInitial⟩ :=
    Hd c hc eps (hEps (heRest.trans (min_le_left _ _)))
  obtain ⟨Ωl,rl,φl,hSoll,hDatal,hTracel,hLow⟩ :=
    Hl c hc uIn (hCut (hUlo.trans (min_le_left _ _))) eps (hEps (heLo.trans (min_le_left _ _)))
  obtain ⟨Dc,_,hDGc,_,hDatac,hTracec,hChart⟩ :=
    Hc c hc uIn (hCut (hUhi.trans (min_le_left _ _))) eps (hEps (heHi.trans (min_le_left _ _)))
  obtain ⟨Do,_,hDGo,_,hDatao,hTraceo,hLapse⟩ :=
    Ho c hc uIn (hCut (hUhi.trans (min_le_right _ _))) eps (hEps (heHi.trans (min_le_right _ _)))
  let I := Icc a (epsilonSeam c L eps)
  have hAxis : (a,a) ∈ G := by
    change (uEps eps,a) ∈ regionIEps uIn a c L eps
    rw [← hSG]
    exact S.coneEps a ⟨le_rfl,S.hab.le⟩
  have hIn : uIn ≤ a := hAxis.1
  have ha := uEps_neg he.1
  have hCone v (hv : v ∈ I) : (a,v) ∈ G := ⟨hIn,le_rfl,hv.1,hv.2⟩
  have hTraceS v (hv : v ∈ I) :
      S.radiusEps (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
      S.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v)) :=
    ⟨(S.radius_data v hv).trans (hSR (S.cone v hv)),
      (S.scalar_data v hv).trans (congrArg ((1-eps)*·) (hSP (S.cone v hv)))⟩
  have hSolS : IsDoubleNullSolution 3 L G S.OmegaEpsSq S.radiusEps S.phiEps := by
    change IsDoubleNullSolution 3 L (regionIEps uIn a c L eps) S.OmegaEpsSq S.radiusEps S.phiEps
    rw [← hSG]
    exact S.solutionEps
  have hDataS : HasCenterData G (phiCenterLog ce) S.OmegaEpsSq S.radiusEps S.phiEps := by
    change HasCenterData (regionIEps uIn a c L eps) (phiCenterLog ce) S.OmegaEpsSq S.radiusEps S.phiEps
    rw [← hSG]
    exact hSD
  have hSlope v (hv : v ∈ I) : 0 < partialV G S.radiusEps (a,v) := by
    change 0 < partialV (regionIEps uIn a c L eps) S.radiusEps (a,v)
    rw [← hSG,S.dRadius_eq hv]
    exact S.dRadius_pos v hv
  have hLO := r63b4_prescribedRegionI_eq hL ha hIn S.hab hSoll hSolS hDatal hDataS
    (fun v hv => (hTracel v (hCone v hv)).1.trans (hTraceS v hv).1.symm)
    (fun v hv => (hTracel v (hCone v hv)).2.trans (hTraceS v hv).2.symm) hSlope
  have hCO := rr64A_prescribedCurveAgreement hL ha hIn hDGc hSG
    (hDGc.symm ▸ hDatac) hSD
    (fun v hv => (hTracec v (hCone v hv)).1.trans (hTraceS v hv).1.symm)
    (fun v hv => (hTracec v (hCone v hv)).2.trans (hTraceS v hv).2.symm)
  have hOO := rr64A_prescribedCurveAgreement hL ha hIn hDGo hSG
    (hDGo.symm ▸ hDatao) hSD
    (fun v hv => (hTraceo v (hCone v hv)).1.trans (hTraceS v hv).1.symm)
    (fun v hv => (hTraceo v (hCone v hv)).2.trans (hTraceS v hv).2.symm)
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hPar := rrP_parameterShifts hc0 hc1 he.1.le (heP.2.trans (min_le_left _ _))
  have hx1 : x < 1 := hPar.2.2.2.2.1.trans_lt hc1
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hPar.2.2.2.1])
  have hm0 : 0 < m := div_pos one_pos (by linarith only [hx1])
  have hCurve t (ht : t ∈ Icc uIn a) := (rr64A_sourceCurveCutoff hn hL).2
    c hc uIn (hCut (min_le_left _ _)) eps heP t ht
  have hcv : vCurveEps c L eps = vCurve ce L := Eps290.vCurveEps_eq_vCurve c L eps
  have hMapCurve t (ht : t ∈ Icc uIn a) : (t,vCurve ce L t) ∈ G := by
    rw [← hcv]
    exact (hCurve t ht).1
  have hLowR : EqOn rl S.radiusEps G := fun p hp => (hLO p hp).2.1
  have hLowP : EqOn φl S.phiEps G := fun p hp => (hLO p hp).2.2
  have hApprox := rr64A_approximateScalarAgreement hce hL hIn ha hMapCurve hLowR hLowP
  have hV {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g G) :
      EqOn (partialV G f) (partialV G g) G := fun p hp => partialV_congr hfg hp
  refine ⟨S,hSB,hSG,hSO,hSR,hSP,hSC,hSD,?_,?_,?_,⟨hDiff,hInitial⟩⟩
  · dsimp only at hLow ⊢
    obtain ⟨hPoint,hFlux,hA,hB₁,hB₂⟩ := hLow
    let b := 1-x
    let V := fun u => negativePowerChart b (vCurve ce L u)
    let P := fun z => (uCurve ce L (negativePowerChart b⁻¹ z),negativePowerChart b⁻¹ z)
    have hb : 0 < b := sub_pos.mpr hx1
    let hcChart := negativePowerChart_diffeomorphism hb 1
    have hInvMono := (negativePowerChart_diffeomorphism (inv_pos.mpr hb) 1).strictMonoOn
    have hV0 u (hu : u < 0) : V u < 0 := hcChart.mapsTo (xi_vCurve_neg_of_neg hce hL hu)
    have hNegIn := hIn.trans_lt ha
    have hCurveMono {u : ℝ} (hu : u ∈ Icc uIn a) : V uIn ≤ V u :=
      hcChart.strictMonoOn.monotoneOn (xi_vCurve_neg_of_neg hce hL hNegIn)
        (xi_vCurve_neg_of_neg hce hL (hu.2.trans_lt ha))
        ((xi_vCurve_le_iff_le_uCurve hce hL hNegIn
          (xi_vCurve_neg_of_neg hce hL (hu.2.trans_lt ha))).2
          (by rw [Riid288.uCurve_vCurve (sq_pos_of_ne_zero hce) hL (hu.2.trans_lt ha)]; exact hu.1))
    have hOut z (hz : z ∈ Icc (V uIn) (V a)) : P z ∈ G ∧ P z ∈ Strip := by
      have hz₀ := hz.2.trans_lt (hV0 a ha)
      let y := negativePowerChart b⁻¹ z
      have hy₀ : y < 0 := hcChart.mapsTo_inv hz₀
      have hlo := hInvMono.monotoneOn (hV0 uIn hNegIn) hz₀ hz.1
      have hhi := hInvMono.monotoneOn hz₀ (hV0 a ha) hz.2
      rw [show negativePowerChart b⁻¹ (V uIn) = vCurve ce L uIn from
        hcChart.leftInvOn (xi_vCurve_neg_of_neg hce hL hNegIn)] at hlo
      rw [show negativePowerChart b⁻¹ (V a) = vCurve ce L a from
        hcChart.leftInvOn (xi_vCurve_neg_of_neg hce hL ha)] at hhi
      have hBack := Riid288.vCurve_uCurve (sq_pos_of_ne_zero hce) hL hy₀
      have hU : uCurve ce L y ∈ Icc uIn a :=
        ⟨(xi_vCurve_le_iff_le_uCurve hce hL hNegIn hy₀).1 hlo,
          le_of_not_gt fun h => (not_lt_of_ge hhi) ((xi_vCurve_lt_iff_lt_uCurve hce hL ha hy₀).2 h)⟩
      refine ⟨?_,⟨hU,hBack.le,hhi⟩⟩
      change (uCurve ce L y,y) ∈ G
      have H := hMapCurve _ hU
      rw [hBack] at H
      exact H
    let θl := fun v => Real.sqrt (rl (uCurve ce L v,v))*partialV G φl (uCurve ce L v,v) /
      partialV G rl (uCurve ce L v,v)
    let θ := fun v => Real.sqrt (S.radiusEps (uCurve ce L v,v))*partialV G S.phiEps (uCurve ce L v,v) /
      partialV G S.radiusEps (uCurve ce L v,v)
    let Fl := phiA ce L θl (fun u => φl (u,vCurve ce L u))
    let F := phiA ce L θ (fun u => S.phiEps (u,vCurve ce L u))
    let outl := fun z => (2*m*|z|^(2*m-1))*(partialV G φl (P z)-partialV Strip Fl (P z))
    let out := fun z => (2*m*|z|^(2*m-1))*
      (partialV G S.phiEps (P z)-partialV Strip F (P z))
    have hOutEq : EqOn outl out (Icc (V uIn) (V a)) := by
      intro z hz
      obtain ⟨hGz,hSz⟩ := hOut z hz
      change _ * (partialV G φl (P z)-partialV Strip Fl (P z)) =
        _ * (partialV G S.phiEps (P z)-partialV Strip F (P z))
      rw [hV hLowP hGz,hApprox.2.2 hSz]
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro u hu
      have H := hA u hu
      have hp := H.1
      have hrV := partialV_congr hLowR hp
      have hrU := partialU_congr hLowR hp
      have hφV := partialV_congr hLowP hp
      have hφU := partialU_congr hLowP hp
      dsimp only [G,a] at hrV hrU hφV hφU
      simpa only [G,ce,a,(hLO _ hp).1,hLowR hp,hLowP hp,hrV,hrU,hφV,hφU] using H
    · intro u hu
      have H := hB₁ u hu
      have hp := H.1
      have hrV := partialV_congr hLowR hp
      dsimp only [G,a] at hrV
      simpa only [G,ce,a,(hLO _ hp).1,hrV] using H
    · intro u hu
      have H := hB₂ u hu
      have hp := H.1
      have hs : (u,vCurveEps c L eps u) ∈ Strip := by
        rw [hcv]
        refine ⟨hu,le_rfl,?_⟩
        exact (xi_vCurve_le_iff_le_uCurve hce hL (hu.2.trans_lt ha)
          (xi_vCurve_neg_of_neg hce hL ha)).2
          (by rw [Riid288.uCurve_vCurve (sq_pos_of_ne_zero hce) hL ha]; exact hu.2)
      have hφV := partialV_congr hLowP hp
      have hφU := partialU_congr hLowP hp
      have hAp := hApprox.1 hs
      have hAv := hApprox.2.2 hs
      have hAu := hApprox.2.1 hs
      dsimp only [G,ce,a,Strip] at hφV hφU hAp hAv hAu
      simpa only [G,ce,a,Strip,hAp,hAu,hAv,hLowP hp,hφV,hφU] using H
    · intro z hz
      change |out z| ≤ _
      rw [← hOutEq hz]
      exact hPoint z hz
    · intro u hu z hz
      change (∫ w in V u..z, (out w)^2) ≤ _
      have hEq : (∫ w in V u..z, (out w)^2) = ∫ w in V u..z, (outl w)^2 := by
        apply intervalIntegral.integral_congr
        intro w hw
        rw [uIcc_of_le hz.1] at hw
        exact congrArg (fun t : ℝ => t^2) (hOutEq ⟨(hCurveMono hu).trans hw.1,hw.2.trans hz.2⟩).symm
      rw [hEq]
      exact hFlux u hu z hz
  · intro u hu p V J R P Gar F W X μ
    let b := vCurveEps c L eps u
    have hu₀ := hu.2.trans_lt ha
    have hb₀ := vCurveEps_neg c L eps u hL hce hu₀
    have hV₀ : V < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb₀.ne) _)
    obtain ⟨hp,hHalf⟩ := hCurve u hu
    have hub : u < b := by
      change |b| ≤ |u|/2 at hHalf
      rw [abs_of_neg hb₀,abs_of_neg hu₀] at hHalf
      linarith only [hHalf,hu₀]
    have hA₀ : -|u|^(1/(2*m)) < 0 :=
      neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hu₀.ne) _)
    have hV : V ∈ J := by
      refine ⟨?_,le_rfl⟩
      change -|u|^(1/(2*m)) ≤ -|b|^(1/(2*m))
      exact neg_le_neg (Real.rpow_le_rpow (abs_nonneg b) (by
        rw [abs_of_neg hu₀,abs_of_neg hb₀]
        exact neg_le_neg hub.le) (by positivity))
    have hMap t (ht : t ∈ J) : (u,outgoingPowerInverse m t) ∈ G := by
      have hMono := (rrF1ChDef_powerInverseGeometry hm0).2.monotoneOn
      have ht₀ := ht.2.trans_lt hV₀
      have hlo := hMono hA₀ ht₀ ht.1
      have hhi := hMono ht₀ hV₀ ht.2
      rw [rrF1ChDef_powerInverse_left hm0 hu₀] at hlo
      change outgoingPowerInverse m t ≤ outgoingPowerInverse m (-|b|^(1/(2*m))) at hhi
      rw [rrF1ChDef_powerInverse_left hm0 hb₀] at hhi
      exact ⟨hu.1,hu.2,hlo,hhi⟩
    let R' := fun t => Dc.radiusEps (u,outgoingPowerInverse m t)
    let P' := fun t => Dc.phiEps (u,outgoingPowerInverse m t)
    let F' := fun t => Real.sqrt (R' t)*derivWithin P' J t
    have hR : EqOn R' R J := fun t ht => hCO.2.1 (hMap t ht)
    have hP : EqOn P' P J := fun t ht => hCO.2.2.1 (hMap t ht)
    have hF : EqOn F' F J := by
      intro t ht
      change Real.sqrt (R' t)*derivWithin P' J t = Real.sqrt (R t)*derivWithin P J t
      rw [hR ht,derivWithin_congr hP (hP ht)]
    have hErr : EqOn (fun t => P' t-Gar t) (fun t => P t-Gar t) J :=
      fun t ht => congrArg (fun z => z-Gar t) (hP ht)
    obtain ⟨⟨hr₁,hr₂,hr₃,hr₄⟩,⟨hf₁,hf₂,hf₃⟩,⟨he₁,he₂,he₃,heGain⟩,hSize,hExact⟩ := hChart u hu
    rw [derivWithin_congr hR (hR hV)] at hr₁ hr₄
    rw [iteratedDerivWithin_congr hR hV] at hr₂ hr₃
    change |F' V| ≤ CFx*W^(m-1) at hf₁
    rw [hF hV] at hf₁
    rw [derivWithin_congr hF (hF hV)] at hf₂
    rw [iteratedDerivWithin_congr hF hV] at hf₃
    have hRad := hCO.2.1 hp
    rw [hRad,derivWithin_congr hErr (hErr hV)] at he₁
    rw [hRad,iteratedDerivWithin_congr hErr hV] at he₂ he₃ heGain
    refine ⟨⟨hr₁,hr₂,hr₃,hr₄⟩,⟨hf₁,hf₂,hf₃⟩,⟨he₁,he₂,he₃,heGain⟩,?_,hExact⟩
    intro j hj hj'
    obtain ⟨h₁,h₂⟩ := hSize j hj hj'
    rw [iteratedDerivWithin_congr hP hV] at h₁
    rw [hRad,iteratedDerivWithin_congr hP hV] at h₂
    exact ⟨h₁,h₂⟩
  · intro ell h₁ h₂ h₃ u hu p X Y x' α μ w
    obtain ⟨hp,h11,h12,h1u,h22,h2u,h33,h3u⟩ := hLapse u hu
    have hTop : p.2 ≤ epsilonSeam c L eps := by
      have hAbs : |a| ≤ |u| := by
        rw [abs_of_neg ha,abs_of_neg (hu.2.trans_lt ha)]
        exact neg_le_neg hu.2
      have hExp : 0 ≤ 1+alphaEps c eps/(cEps c eps)^2 := by unfold alphaEps; positivity
      have hPow := Real.rpow_le_rpow (abs_nonneg a) hAbs hExp
      change vCurveEps c L eps u ≤ vCurveEps c L eps a
      unfold vCurveEps
      exact mul_le_mul_of_nonpos_left hPow (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg (abs_nonneg L) _))
    let a₁ := fun v => eps*(2-eps)*
      (partialV Do.domain (partialV Do.domain Do.radius) (a,v)/partialV Do.domain Do.radius (a,v))
    let a₂ := fun v => eps*(2-eps)*
      (partialV Do.domain (partialV Do.domain (partialV Do.domain Do.radius)) (a,v)/
        partialV Do.domain Do.radius (a,v)-
        (partialV Do.domain (partialV Do.domain Do.radius) (a,v)/
          partialV Do.domain Do.radius (a,v))^2)
    let a₃ := derivWithin a₂ I
    have ha₁ : EqOn a₁ h₁ I := by
      intro v hv
      obtain ⟨hj₁,hj₂,_⟩ := hOO.2.2.2 v hv
      simp only [a₁,h₁,a,hj₁,hj₂]
    have ha₂ : EqOn a₂ h₂ I := by
      intro v hv
      obtain ⟨hj₁,hj₂,hj₃⟩ := hOO.2.2.2 v hv
      simp only [a₂,h₂,a,hj₁,hj₂,hj₃]
    have ha₃ : EqOn a₃ h₃ I := fun _ hv => derivWithin_congr ha₂ (ha₂ hv)
    have hIf {f g : ℝ → ℝ} (hfg : EqOn f g I) :
        (if a < p.2 then f p.2 else 0) = (if a < p.2 then g p.2 else 0) := by
      split_ifs with h
      · exact hfg ⟨h.le,hTop⟩
      · rfl
    have hIfAbs {f g : ℝ → ℝ} (hfg : EqOn f g I) :
        (if a < p.2 then |f p.2| else 0) = (if a < p.2 then |g p.2| else 0) :=
      hIf (fun _ hv => congrArg abs (hfg hv))
    let ell' := logLapseError Do.OmegaEpsSq ce
    have hEll : EqOn ell' ell G := fun q hq => by
      simp only [ell',ell,logLapseError,hOO.1 hq]
    have hJet₁ := hV hEll hp
    have hJet₂ := hV (hV hEll) hp
    have hJet₃ := hV (hV (hV hEll)) hp
    let w' := min (Do.radiusEps p*X^(x'+1/2)*Y^(-x'-1/2))
      (X^(3/2+(x'+1)/2-α)*Y^(-1/2:ℝ))
    have hRad := hOO.2.1 hp
    change Do.radiusEps (u,vCurveEps c L eps u) = S.radiusEps (u,vCurveEps c L eps u) at hRad
    have hw : w' = w := by simp only [w',w,p,hRad]
    change |partialV G ell' p-(if a < p.2 then a₁ p.2 else 0)| ≤ Cl₁*w' at h11
    change |partialV G ell' p-(if a < p.2 then a₁ p.2 else 0)| ≤ Cl₁*Y^(-1:ℝ)*X^μ at h12
    change |partialV G ell' p| ≤ Cl₁*w'+(if a < p.2 then |a₁ p.2| else 0) at h1u
    change |partialV G (partialV G ell') p+L/2-(if a < p.2 then a₂ p.2 else 0)| ≤
      Cl₂*(X/Y)^(x'+1) at h22
    change |partialV G (partialV G ell') p+L/2| ≤ Cl₂*(X/Y)^(x'+1)+
      (if a < p.2 then |a₂ p.2| else 0) at h2u
    change |partialV G (partialV G (partialV G ell')) p-(if a < p.2 then a₃ p.2 else 0)| ≤
      Cl₃*(X^(x'+1)*Y^(-x'-2)) at h33
    change |partialV G (partialV G (partialV G ell')) p| ≤
      Cl₃*(X^(x'+1)*Y^(-x'-2))+(if a < p.2 then |a₃ p.2| else 0) at h3u
    rw [hJet₁,hIf ha₁,hw] at h11
    rw [hJet₁,hIf ha₁] at h12
    rw [hJet₁,hIfAbs ha₁,hw] at h1u
    rw [hJet₂,hIf ha₂] at h22
    rw [hJet₂,hIfAbs ha₂] at h2u
    rw [hJet₃,hIf ha₃] at h33
    rw [hJet₃,hIfAbs ha₃] at h3u
    exact ⟨hp,h11,h12,h1u,h22,h2u,h33,h3u⟩

end CriticalCollapse.RrChainB
