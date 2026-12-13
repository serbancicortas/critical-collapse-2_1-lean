module

public import CriticalCollapse.Proofs.NonColl.IntegralFullWidth

@[expose] public section

namespace CriticalCollapse.NonColl

open Set B0 B0x287 BnChainA BnChainB DoubleNull Elem GammaCe Gcc258 Geom LocRi191 NCData
  P51x289 RiiX2 RrChainB RrChainD

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §6.1). The prescribed full-width backward development
covers the four physical regions. Its native chart and integral
chart cover old V through V₀, with the specified interface jets. -/
theorem mainNoncollapsingProposition_integralFullWidth
    {n : ℕ} {Λ η : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hη : 0 < η) (hη₁ : η ≤ 1/(4*(n : ℝ)))
    (A : ℝ) (hA : 0 < A) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) Vstar,
    ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω₀ r₀ φ₀ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω₀) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r₀ (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ₀ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r₀ (u,b0VGamma n u)=0 ∧
          hawkingMass Λ (b0P n uIn V₀) Ω₀ r₀ (u,b0VGamma n u)=0 ∧
          φ₀ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
          partialV (b0P n uIn V₀) r₀ (u,b0VGamma n u)/
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) →
    (∀ p ∈ regionExt uIn V₀,
      kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V₀) r₀ p ∧
      0 < kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2)) →
    let c := b0c n
    HasCurveCData c Λ uIn (regionI c Λ uIn) A (paperLapse n Ω₀) (r₀ ∘ toUV n) (φ₀ ∘ toUV n) →
    ∀ (B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn)
      (F₀ : ExteriorAuxiliaryFamily B V₀),
    localCkLimit 3 uIn V₀ F₀.lapse Ω₀ →
    localCkLimit 4 uIn V₀ F₀.radius r₀ →
    localCkLimit 3 uIn V₀ F₀.scalar φ₀ →
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
    let t := uEps ε
    let a := phiCenterLog (cEps c ε)
    let Vneg := b0Vchart n (vCurveEps c Λ ε t)
    let old := Icc Vneg V₀
    let γ := fun V => Ω₀ (t,V) / derivWithin (fun x => r₀ (t,x)) old V
    let w := fun V => ∫ x in (0 : ℝ)..V, (2*|t|^(c^2)/γ x)^(ε*(2-ε))
    let inv := Function.invFunOn w old
    uIn < t ∧ t < 0 ∧ w 0 = 0 ∧
    w Vneg < 0 ∧ 0 < w V₀ ∧ IsIncrDiffeoOn 4 w inv old (Icc (w Vneg) (w V₀)) ∧
    ∃ (K J G : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ),
      (∀ x, HasDerivAt K (J x) x ∧ 0 < J x) ∧
      IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0VGamma n t) V₀))
        (Icc (b0VGamma n t) V₀) (Icc t (K V₀)) ∧
      ∃ d : BackwardDevelopment 3 Λ (kM uIn t (K V₀)) (dataM uIn t (K V₀)) centerLine a
        (fun p => Real.exp (mixedDatum t a XL p).2.1)
        (fun p => (mixedDatum t a XL p).1)
        (fun p => (mixedDatum t a XL p).2.2),
      IsMaximalBackwardDevelopment d ∧ d.domain = kM uIn t (K V₀) ∧
      (∀ V ∈ Icc (b0VGamma n t) V₀,
        d.radius (t,K V) = r₀ (t,V) ∧ d.lapse (t,K V)*J V = G V ∧
        d.scalar (t,K V) = (1-ε)*φ₀ (t,V)) ∧
      let F := fun v : ℝ => if v ≤ t then v else K (b0Vchart n v)
      let cut := vCurveEps c Λ ε t
      let L := (fun p : ℝ × ℝ => (p.1,F p.2)) ''
        (regionIIEps uIn t c Λ ε ∩ {p | p.2 ≤ cut})
      let M := (fun p : ℝ × ℝ => (p.1,F p.2)) ''
        (regionIIEps uIn t c Λ ε ∩ {p | cut ≤ p.2})
      let R := (fun p : ℝ × ℝ => (p.1,K p.2)) '' regionExtEps uIn t V₀
      d.domain = (fun p : ℝ × ℝ => (p.1,F p.2)) '' regionIEps uIn t c Λ ε ∪ L ∪ M ∪ R ∧
      IsDoubleNullSolution 3 Λ d.domain d.lapse d.radius d.scalar ∧
      (let S := regionIIEps uIn t c Λ ε ∩ {p | p.2 ≤ cut}
       let D₁ := regionIEps uIn t c Λ ε ∪ S
       let m := 1/(2*(1-(cEps c ε)^2))
       let P := l94VChart m
       let Pi := inverseVChart m
       let T := (fun p : ℝ × ℝ => (p.1,P p.2)) '' S
       let ΩV := fun p : ℝ × ℝ => d.lapse (p.1,Pi p.2) * derivWithin Pi (Iio 0) p.2
       let rV := fun p : ℝ × ℝ => d.radius (p.1,Pi p.2)
       let φV := fun p : ℝ × ℝ => d.scalar (p.1,Pi p.2)
       EqOn F id (Icc uIn cut) ∧
       D₁ = kM uIn t cut ∧ IsDoubleNullSolution 3 Λ D₁ d.lapse d.radius d.scalar ∧
       HasCenterData D₁ a d.lapse d.radius d.scalar ∧
       (∀ p ∈ D₁, 0 < partialV D₁ d.radius p) ∧
       (∀ v ∈ Icc t cut, d.radius (t,v) = r₀ (t,b0Vchart n v) ∧
         d.scalar (t,v) = (1-ε)*φ₀ (t,b0Vchart n v)) ∧
       IsDoubleNullSolution 3 Λ T ΩV rV φV ∧
       (∀ p ∈ S, ΩV (p.1,P p.2) = 2*m*|P p.2|^(2*m-1)*d.lapse p ∧
         rV (p.1,P p.2) = d.radius p ∧ φV (p.1,P p.2) = d.scalar p) ∧
       ∀ p ∈ T, 0 < rV p ∧ 0 < partialV T rV p) ∧
      (let Jw := Icc (w Vneg) (w V₀)
       let Q := kR uIn t (w Vneg) (w V₀)
       let χ := K ∘ inv
       let r := paperChartField χ d.radius
       IsIncrDiffeoOn 4 χ (w ∘ Function.invFunOn K (Icc (b0VGamma n t) V₀))
         Jw (Icc (K Vneg) (K V₀)) ∧
       IsDoubleNullSolution 3 Λ Q (paperChartLapse Jw χ d.lapse) r
         (paperChartField χ d.scalar) ∧
       (∀ p ∈ Q, (p.1,χ p.2) ∈ d.domain ∧ 0 < r p ∧ 0 < partialV Q r p) ∧
       (∀ u ∈ Icc uIn t,
         paperChartLapse Jw χ d.lapse (u,w Vneg) * derivWithin w old Vneg =
           outgoingJacobian n Vneg * d.lapse (u,cut) ∧
         r (u,w Vneg) = d.radius (u,cut) ∧
         paperChartField χ d.scalar (u,w Vneg) = d.scalar (u,cut)) ∧
       ∀ V ∈ old,
         paperChartLapse Jw χ d.lapse (t,w V) = |t|^(-ε*c^2*(2-ε))*Ω₀ (t,V) ∧
         r (t,w V) = r₀ (t,V) ∧ paperChartField χ d.scalar (t,w V) = (1-ε)*φ₀ (t,V)) ∧
      (∀ i j, i+j ≤ 3 → ∀ u ∈ Icc uIn t,
        ((partialU L)^[i] ((partialV L)^[j] d.lapse)) (u,F cut) =
          ((partialU M)^[i] ((partialV M)^[j] d.lapse)) (u,F cut) ∧
        ((partialU M)^[i] ((partialV M)^[j] d.lapse)) (u,K 0) =
          ((partialU R)^[i] ((partialV R)^[j] d.lapse)) (u,K 0)) ∧
      (∀ i j, i+j ≤ 4 → ∀ u ∈ Icc uIn t,
        ((partialU L)^[i] ((partialV L)^[j] d.radius)) (u,F cut) =
          ((partialU M)^[i] ((partialV M)^[j] d.radius)) (u,F cut) ∧
        ((partialU M)^[i] ((partialV M)^[j] d.radius)) (u,K 0) =
          ((partialU R)^[i] ((partialV R)^[j] d.radius)) (u,K 0)) ∧
      (∀ i j, i+j ≤ 3 → ∀ u ∈ Icc uIn t,
        ((partialU L)^[i] ((partialV L)^[j] d.scalar)) (u,F cut) =
          ((partialU M)^[i] ((partialV M)^[j] d.scalar)) (u,F cut) ∧
        ((partialU M)^[i] ((partialV M)^[j] d.scalar)) (u,K 0) =
          ((partialU R)^[i] ((partialV R)^[j] d.scalar)) (u,K 0)) :=
  mainNoncollapsingProposition_integralFullWidth_of_inputs hn hΛ hη hη₁ A hA C_H hCH
    (bnasmB2_prescribed_integral hn hΛ hη hη₁ A hA C_H hCH)

end CriticalCollapse.NonColl
