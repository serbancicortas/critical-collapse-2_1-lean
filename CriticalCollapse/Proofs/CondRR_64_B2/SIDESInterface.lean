module

public import CriticalCollapse.Proofs.FrontierSIDES.Source

@[expose] public section

namespace CriticalCollapse.Cond

open Set NCData Elem B0 B0x287 GammaCe Geom GarfEight Ri211 Rrx294 RrChainA RrChainB RrChainC
  EpsChainB FrontierSIDES FrontierW74 Prio12 Gcc258 LocRi191 DoubleNull

set_option autoImplicit false

/-- The SIDES development at fixed data. An optional bound restricts the
points at which the estimates are read, with their derivative domains
still given by the entire original open sides. -/
noncomputable abbrev rr64b2SidesDevelopmentWithMatchingBound
    (n : ℕ) (Λ uIn eps M : ℝ) (rb φb : ℝ × ℝ → ℝ) (matchingBound : Option ℝ) : Prop :=
  let c := b0c n
  let t := uEps eps
  let d := cEps c eps
  let a := d^2
  let m := firstStripIndex c eps
  let S := firstStrip c Λ uIn eps
  let I := regionIEps uIn t c Λ eps
  let X := epsilonSeam c Λ eps
  let P₀ := kM uIn t X
  let a₀ := phiCenterLog d
  ∃ (η : ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ωm rm φm : ℝ × ℝ → ℝ),
    MixedData 3 Λ uIn t X η a₀ XL Ωm rm φm ∧
  ∃ dev : BackwardDevelopment 3 Λ P₀ (dataM uIn t X)
    centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
    (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
    IsMaximalBackwardDevelopment dev ∧ P₀ ⊆ dev.domain ∧
    S ⊆ dev.domain ∧ I ⊆ dev.domain ∧
    HasCenterData I a₀ dev.lapse dev.radius dev.scalar ∧
    (∀ v, (t,v) ∈ I → dev.radius (t,v) = rb (toUV n (t,v)) ∧
      dev.scalar (t,v) = (1-eps)*φb (toUV n (t,v))) ∧
  ∃ source : NonCollapsingSolutionData t X eps Λ,
    source.domainEps = I ∧ EqOn dev.lapse source.OmegaEpsSq I ∧
    EqOn dev.radius source.radiusEps I ∧ EqOn dev.scalar source.phiEps I ∧
    let q := 1/(2*m)
    let Q := firstStripPowerV c eps
    let E := conePowerAnomaly source m
    let F := renormalizedV E (Q X)
    let g := F ∘ Q
    let J := Icc (Q uIn) (Q X)
    let inv := Function.invFunOn F J
    let w := fun p : ℝ × ℝ => (p.1,outgoingPowerInverse m (inv p.2))
    let r := dev.radius ∘ w
    let φ := dev.scalar ∘ w
    let Ω := fun p => dev.lapse (w p)/(q*(-(w p).2)^(q-1)*Real.exp (E (inv p.2)))
    let L := fun p => Real.log (Ω p)
    let rows := fun (p : ℝ × ℝ) =>
      let side := S ∩ Prod.snd ⁻¹' (if p.2 < t then Iio t else Ioi t)
      let T := (fun p : ℝ × ℝ => (p.1,g p.2)) '' side
      let dU := partialU T
      let dV := partialV T
      let z := (p.1,g p.2)
      let U := |p.1|
      let W := |z.2|
      let B := |inverseEpsilonCurve c Λ eps p.2|
      |dV (dV r) z| ≤ M*(U^(2*a+3)+U^(a+2)*W^(m-1)*B^(-(1/2):ℝ)+W^(2*m-2)) ∧
      |Real.sqrt (r z)*dV (dV φ) z| ≤ M*(W^(m-2)+U^(2*a+5/2)) ∧
      |dU (dV (dV φ)) z| ≤ M*(U^(-(3/2):ℝ)*W^(m-2)+U^(2*a+1)) ∧
      |dU (dV L) z| ≤ M*(U^a+W^(m-1)*U^(-(3/2):ℝ)) ∧
      |dU (dU (dV r)) z| ≤ M*U^a ∧
      |dU (dV (dV r)) z| ≤ M*(U^(2*a+2)+U^(a+1)*W^(m-1)*B^(-(1/2):ℝ)) ∧
      |dU (dV (dV L)) z| ≤ M*(U^(2*a+1)+U^(-(3/2):ℝ)*W^(m-2)) ∧
      |dV (dV L) z| ≤ M*(U^(2*a+2)+W^(m-2)*B^(-(1/2):ℝ)) ∧
      |dV (dV (dV r)) z| ≤ M*(U^(3*a+4)+U^(a+2)*W^(m-2)*B^(-(1/2):ℝ)+W^(2*m-3)) ∧
      |Real.sqrt (r z)*dV (dV (dV φ)) z| ≤
        M*(U^(3*a+7/2)+W^(m-3)+W^(m-2)*B^(-(1/2):ℝ)*U^(a+3/2)) ∧
      |dV (dV (dV L)) z| ≤ M*(U^(3*a+3)+W^(m-2)*B^(-(1/2):ℝ)+W^(m-3)*U^(-(1/2):ℝ)) ∧
      |dV (dV (dV (dV r))) z| ≤ M*(U^(4*a+5)+U^(a+2)*W^(m-2)*B^(-(1/2):ℝ)+W^(m-3))
    match matchingBound with
    | none => ∀ p ∈ S, p.2 ≠ t → rows p
    | some δ => ∀ p ∈ S, p.2 ≠ t → |inverseEpsilonCurve c Λ eps p.2| ≤ δ → rows p

/-- The conclusion of the landed SIDES export at fixed background and perturbation data. -/
noncomputable abbrev rr64b2SidesDevelopment (n : ℕ) (Λ uIn eps M : ℝ)
    (rb φb : ℝ × ℝ → ℝ) : Prop :=
  rr64b2SidesDevelopmentWithMatchingBound n Λ uIn eps M rb φb none

/-- The SIDES development and estimates over the specified parameter range. -/
noncomputable abbrev rr64b2SidesOnRange (n : ℕ) (Λ U e M : ℝ) : Prop :=
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)), uIn ≤ uEps eps →
      rr64b2SidesDevelopment n Λ uIn eps M rb φb

/-- The SIDES conclusion with the cutoffs fixed to the zero-loss B1 witnesses. -/
noncomputable abbrev rr64b2SidesOnB1Range : Prop :=
  ∀ {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0),
    let hRR64B1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
    let U := hRR64B1.choose
    let e := hRR64B1.choose_spec.2.choose
    ∃ M > 0, ∀ eta ∈ Ioc (0:ℝ) ((6*(n:ℝ)-1)/(160*(n:ℝ)^2)),
      rr64b2SidesOnRange n Λ U e M

end CriticalCollapse.Cond
