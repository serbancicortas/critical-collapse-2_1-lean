module

public import CriticalCollapse.Proofs.Skel.RR_F1_CH
public import CriticalCollapse.Proofs.RrChainA.ParameterSource
public import CriticalCollapse.Proofs.RrChainA.SignedRegionILapseSource
public import CriticalCollapse.Proofs.RrChainE.RegionILapseSources
public import CriticalCollapse.Proofs.RrChainE.RegionICommutedConsumer
public import CriticalCollapse.Proofs.RrChainE.RegionIRadiusSharpness

@[expose] public section

namespace CriticalCollapse.Skel

open Set Filter B0 DoubleNull Elem GammaCe GarfExact Gt36 NCData Ri211 RiEps
  Rrx294 RrChainA RrChainB RrChainC
open scoped Topology

set_option autoImplicit false

/-- RR-F1-RI (RR-F1-DOWNSTREAM §§2.1–2.4). On the same prescribed
Region I fields the source errors fit their original weights, and the
first-strip reads use the corrected chart. The radius lower bound and
the sharp failure of the uncorrected improved lapse estimate are retained. -/
def RR_F1_RI : Prop :=
  ∀ (n : ℕ) (Λ : ℝ) (hn : 4 ≤ n) (hΛ : Λ < 0),
  ∀ (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) ((6*(n:ℝ)-1)/(160*(n:ℝ)^2))),
    let L1 := rrF1L1_source hn hΛ
    let params := rrP_source hn hΛ hη.1
    let cut := params.choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
    let hRR64B1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
    let U1 := hRR64B1.choose
    let e1 := hRR64B1.choose_spec.2.choose
    let hSIDES := FrontierSIDES.rr64b2Sides_source hn hΛ
    let hSIDESeta := hSIDES.choose_spec.2 η hη
    let US := hSIDESeta.choose
    let eS := hSIDESeta.choose_spec.2.choose
    let U2 := min U1 US
    let e2 := min (min e1 eS) (1/3184:ℝ)
    let U := min (min params.choose L1.choose_spec.2.choose) U2
    let e := min (min cut.choose L1.choose_spec.2.choose_spec.2.choose) e2
    ∃ C > 0, ∃ b > 0,
    (∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let z := epsilonSeam c Λ eps
      let G := regionIEps uIn a c Λ eps
      let ce := cEps c eps
      ∀ D : NonCollapsingSolutionData a z eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      D.domainEps = G →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps →
      let Ω := D.OmegaEpsSq
      let r := D.radiusEps
      let φ := D.phiEps
      let L := Rij276.logLapseError Ω ce
      let H := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))
      let h₁ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      let h₂ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))^2)
      let h₃ := derivWithin h₂ (Icc a z)
      let active := fun (h : ℝ → ℝ) v => if a < v then h v else 0
      let V := partialV G
      let ge := bondiGamma G Ω r
      let logΩ := fun p => Real.log (Ω p)
      -- I-1, I-2 and I-4, including the signed Region I lapse readings.
      (∀ p ∈ G,
        let u := |p.1|
        let v := |p.2|
        let X := u/v
        let q := X^(ce^2)
        let F := eps*|a|^(2-c^2*(c^2+1))
        let ℓ₁ := V logΩ p-active h₁ p.2
        let ℓ₂ := V (V logΩ) p-active h₂ p.2
        let B₁ := u^((1-ce^2)*(3+2*ce^2)/2)*Real.sqrt X
        let B₁' := r p*(u^(ce^2+1/2)*v^(-ce^2-1/2))
        let B₀ := r p*(u^(2*ce^2+1/2)*v^(-2*ce^2+1/2))
        |V L p-active h₁ p.2| ≤ C*B₁ ∧
        |V L p-active h₁ p.2| ≤ C*B₁' ∧
        |V (V L) p+Λ/2-active h₂ p.2| ≤ C*X^(ce^2+1) ∧
        |V (V (V L)) p-active h₃ p.2| ≤ C*u^(ce^2+1)*v^(-ce^2-2) ∧
        |lapse ce p*(Real.exp (L p-active H p.2)-1)| ≤ C*B₀ ∧
        F ≤ eps ∧ |active h₁ p.2| ≤ C*F*v⁻¹ ∧
        |active h₂ p.2| ≤ C*F*v^(-2 : ℝ) ∧
        |V Ω p-Ω p*ℓ₁| ≤ C*F*q*v⁻¹ ∧
        |V (V Ω) p-Ω p*(ℓ₂+ℓ₁^2)| ≤ C*F*q*v^(-2 : ℝ) ∧
        |V r p*active h₂ p.2+V (V r) p*active h₁ p.2| ≤ C*eps*u^(ce^2+2)*v^(-ce^2-2) ∧
        |partialU G (V (V r)) p| ≤ C*X^(ce^2+1) ∧
        |V (V r) p| ≤ C*r p*X^(ce^2+1) ∧
        |V (V (V r)) p| ≤ C*u^(ce^2+2)*v^(-ce^2-2)) ∧
      -- I-3, the scalar forcing expressed through the radius and Garfinkle scalar.
      (let rError := fun p => r p-garfinkleR p
       let φError := fun p => φ p-garfinklePhi ce p
       ∀ p ∈ G, p.1 < p.2 →
         2*r p*partialU G (V φError) p+
             partialU G r p*V φError p+V r p*partialU G φError p =
           -(rError p/(2*garfinkleR p)+partialU G rError p)*V (garfinklePhi ce) p+
             (rError p/(2*garfinkleR p)-V rError p)*partialU G (garfinklePhi ce) p) ∧
      -- I-5 and I-8, cancellation of the outgoing Jacobian in the Bondi readings.
      (let J := fun p : ℝ × ℝ => Real.exp (-active H p.2)
       (∀ p ∈ G, (J p*Ω p)/(J p*V r p) = ge p) ∧
       ∀ (f : ℝ × ℝ → ℝ) (k : ℕ), (f = ge ∨ f = bondiGammabar G r ∨ f = φ ∨
         f = partialU G φ) → k ≤ 3 →
         EqOn ((radialOperatorInChart G J r)^[k] f) ((radialOperator G r)^[k] f) G) ∧
      -- I-6, the three corrected lapse reads on the matching curve.
      (let m := firstStripIndex c eps
       let P := firstStripPowerV c eps
       let v := outgoingPowerInverse m
       let E := fun W => if P a < W then H (v W) else H (v (P a))
       let χ := renormalizedV E (P z)
       ∀ s ∈ Icc uIn a,
         let p := (s,vCurveEps c Λ eps s)
         let l := if a < p.2 then a else s
         let W := P p.2
         let J := Icc (P l) W
         let K := Icc (χ (P l)) (χ W)
         let Lbar := fun x => Real.log (2*m*|x|^(2*m-1)*Ω (s,v x))-E x
         let LHat := Lbar ∘ Function.invFunOn χ J
         let lead := 4*ce^2*iteratedDerivWithin 3
           (fun x => Real.log (1+|x|^m*|s|^(-(1/2):ℝ))) J W
         |derivWithin LHat K (χ W)| ≤ C*|W|^(m-1)*|s|^(-(1/2):ℝ) ∧
         |iteratedDerivWithin 2 LHat K (χ W)| ≤ C*|W|^(m-2)*|s|^(-(1/2):ℝ) ∧
         |iteratedDerivWithin 3 LHat K (χ W)-Real.exp (-3*E W)*lead| ≤
           C*|W|^(m-2)*|s|^(-(1/2):ℝ)) ∧
      -- I-7 uses the same Region I fields with the wider RR-P4 background.
      (∀ W : NonCollapsingSolutionData a z eps Λ,
        W.domain = regionK (c^2) (curveCoeffEps c Λ 0/4) uIn → W.domainEps = G →
        HasCenterData W.domain (phiCenterLog c) W.OmegaSq W.radius W.phi →
        EqOn Ω W.OmegaEpsSq G → EqOn r W.radiusEps G → EqOn φ W.phiEps G →
        let g := bondiGamma G W.OmegaSq W.radius
        let dr := radiusDifference W.radius r
        let dφ := scalarDifference W.phi φ eps
        let dℓ := logarithmicGammaDifference g ge eps
        (∀ p ∈ G, partialU G (V (V dr)) p =
          (Λ/2)*((V ge p*r p*V r p+ge p*(V r p)^2+ge p*r p*V (V r) p)-
            (V g p*W.radius p*V W.radius p+g p*(V W.radius p)^2+
              g p*W.radius p*V (V W.radius) p))) ∧
        ∀ v ∈ Icc a z,
          dφ (a,v) = 0 ∧ V dφ (a,v) = 0 ∧ dr (a,v) = 0 ∧ V dr (a,v) = 0 ∧ dℓ (a,v) = 0) ∧
      (∀ v ∈ Icc a z, |v| ≤ |a|/4 →
        b * |Λ| * |a|^(c^2+2)*|v|^(-c^2-1) ≤ V (V r) (a,v))) ∧
    (∀ N > 0, ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ c uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn ∈ Ico (-U) 0 →
      let a := uEps eps
      let z := epsilonSeam c Λ eps
      let ce := cEps c eps
      ∀ D : NonCollapsingSolutionData a z eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        N*D.radiusEps (a,z)*|a|^(ce^2+1/2)*|z|^(-ce^2-1/2) <
          |derivWithin (fun v => Real.log (D.OmegaEpsSq (a,v))-
            Real.log (garfinkleGamma ce (a,v)/2)) (Icc a z) z|)

end CriticalCollapse.Skel
