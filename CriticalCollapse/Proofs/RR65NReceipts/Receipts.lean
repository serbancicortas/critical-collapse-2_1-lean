module

public import CriticalCollapse.Proofs.Skel.RR_65_N_INPUTS
public import CriticalCollapse.Proofs.RrChainC.StripMixedDispersion
public import CriticalCollapse.Proofs.RrChainD.PhysicalIncomingEstimates

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set Geom LocRi191 Gcc258 DoubleNull Rrx294 MeasureTheory
open CriticalCollapse.Skel.RR65N
theorem strip2B_mixedDispersion_viaRR65N {n : ℕ} (hn : 4 ≤ n)
    {eta Λ K A B C0 CI CO P : ℝ}
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (hΛ : Λ < 0)
    (hK : 1 ≤ K) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hC0 : 0 ≤ C0) (hCI : 0 ≤ CI) (hCO : 0 ≤ CO) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let q := (n : ℝ)-1
    let rho := (6*x-x^2)/4
    let z := rho-eta
    let d1 := 2+x/2-x^2/8-2*eta
    let d2 := (5*x-x^2)/4-2*eta
    ∃ L > 0, ∃ U0 > 0, U0 ≤ 1 ∧
    ∀ {T uIn W b m X2 η : ℝ}, 0 < T → -U0 ≤ uIn → 0 < W → W ≤ 1 → 0 ≤ b →
      W ≤ K*T^rho → W^(2*q+2) ≤ B*T^(a+2) →
      ∀ {aCentre : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ωc rc φc : ℝ × ℝ → ℝ},
      MixedData 3 Λ uIn (-T) X2 η aCentre XL Ωc rc φc →
      ∀ (d : BackwardDevelopment 3 Λ (kM uIn (-T) X2) (dataM uIn (-T) X2)
        centerLine aCentre (fun p => Real.exp (mixedDatum (-T) aCentre XL p).2.1)
          (fun p => (mixedDatum (-T) aCentre XL p).1) (fun p => (mixedDatum (-T) aCentre XL p).2.2)),
      IsMaximalBackwardDevelopment d →
      ∀ {χ χi : ℝ → ℝ}, -T < χ (-W) → χ 0 ≤ X2 →
      IsIncrDiffeoOn 4 χ χi (Icc (-W) 0) (Icc (χ (-W)) (χ 0)) →
      (kM uIn (-T) X2 ∩ {p : ℝ × ℝ | p.2 ≤ χ (-W)}) ⊆ d.domain →
      ∀ {gEnd rVEnd : ℝ → ℝ},
      let F := fun p : ℝ × ℝ => (p.1, χ p.2)
      let R := strip2 uIn (-T) (-W)
      let D := R ∩ F ⁻¹' d.domain
      let Ω := fun p => d.lapse (F p) * derivWithin χ (Icc (-W) 0) p.2
      let r := d.radius ∘ F
      let φ := d.scalar ∘ F
      let ga := stripGammaA Λ b (-T) gEnd
      let va := stripDvRA Λ b (-T) gEnd rVEnd
      (∀ v ∈ Icc (-W) 0, 0 < rVEnd v ∧
        gEnd v = Ω (-T,v)/partialV D r (-T,v) ∧ rVEnd v = partialV D r (-T,v)) →
      (∀ v ∈ Icc (-W) 0, |partialV D φ (-T,v)| ≤ CO*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ)))) →
      (∀ s, (s,-W) ∈ D → bootRows s a rho CI A C0 (ga (s,-W))
          (readFor .dispersion .boot (by decide) (fun a _ => value D Ω r φ (s,-W) a))) →
      (∀ p ∈ R,
        (|p.1|^(a+2)+|p.2|^(2*q+1))/A ≤ va p ∧ va p ≤ A*(|p.1|^(a+2)+|p.2|^(2*q+1)) ∧
        |p.1|^a/(A*(|p.1|^(a+2)+|p.2|^(2*q+1))) ≤ ga p ∧
        ga p ≤ A*|p.1|^a/(|p.1|^(a+2)+|p.2|^(2*q+1))) →
      (∀ p ∈ R, |p.1|^b/ga p ≤ P*(|p.2|^m+|p.1|^(b+2)) ∧
        va p ≤ P*(|p.2|^m+|p.1|^(b+2))) →
      let ψ := stripPsi (-T) (-W) φ
      let f := partialU R ψ
      let g := partialV R ψ
      R ⊆ F ⁻¹' d.domain ∧ IsDoubleNullSolution 3 Λ R Ω r φ ∧
      ∀ p ∈ R,
        let γ := Ω p/partialV R r p
        0 < r p ∧ 0 < γ ∧ 0 < partialV R r p ∧
        ((∫ t in -W..p.2, g (p.1,t)^2) +
          (∫ s in p.1..-T, ∫ t in -W..p.2, |s|⁻¹ * g (s,t)^2) ≤ L*|p.1|^d1) ∧
        ((∫ s in p.1..-T, |s|^a*f (s,p.2)^2) ≤ L*|p.1|^d2) ∧
        abs (|p.1|^b/γ - stripInvGammaWeight Λ b (-T) gEnd p) ≤ L*|p.1|^z*(|p.2|^m+|p.1|^(b+2)) ∧
        |partialV R r p-va p| ≤ L*|p.1|^z*(|p.2|^m+|p.1|^(b+2)) := @strip2B_mixedDispersion n hn eta Λ K A B C0 CI CO P heta heta1 hΛ hK hA hB hC0 hCI hCO
end CriticalCollapse.RrChainC

namespace CriticalCollapse.RrChainD
open Set Elem NCData Rrx294 GammaCe RrChainA RrChainC DoubleNull
open CriticalCollapse.Skel.RR65N
theorem strip2GJ_fromPhysicalIncoming_viaRR65N {n : ℕ} {c Λ C_N : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (A : ℝ) (hA : 0 < A) (hCN : 0 ≤ C_N) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ CG ≥ (1 : ℝ), ∃ CJ ≥ (1 : ℝ), ∃ CK > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ,
      0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ V0 ≥ (0 : ℝ),
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      let vE := epsilonVSeam n c Λ eps
      let _v := epsilonSeam c Λ eps
      let t := uEps eps
      let G := strip2 uIn t vE
      let gEnd := fun V => E.OmegaEpsSq (t,V)/partialV E.domainEps E.radiusEps (t,V)
      let vaEnd := fun V => partialV E.domain E.radius (t,V)
      let a := (cEps c eps)^2
      let ga := stripGammaA Λ a t gEnd
      let va := stripDvRA Λ a t gEnd vaEnd
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc vE 0, V < 0 → E.radius (t,V) = D.radius (Eiib299.chartW n (t,V))) →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc vE 0, V < 0 → E.phi (t,V) = D.phi (Eiib299.chartW n (t,V))) →
      (∀ V ∈ Icc vE 0, V < 0 →
        E.OmegaSq (t,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*D.OmegaSq (Eiib299.chartW n (t,V))) →
      G ⊆ E.domainEps →
      (∀ u ∈ Icc uIn t,
        pointRows u (c^2) C_N
          (readFor .estimates .point (by decide)
            (fun a _ => value G E.OmegaEpsSq E.radiusEps E.phiEps (u,vE) a))) →
      (∀ p ∈ G,
        0 < partialV E.domainEps E.radiusEps p ∧
        |Real.log ((E.OmegaEpsSq p/partialV E.domainEps E.radiusEps p)/ga p)| ≤ 1/2 ∧
        |Real.log (partialV E.domainEps E.radiusEps p/va p)| ≤ 1/2) →
    let a0 := c^2
    let m := (n : ℝ)
    let T := |uEps eps|
    let γ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
    let w := tildeV eps a0 T γ
    let wE := w vE
    let fi := Function.invFunOn w (Icc vE 0)
    let Dw := strip2 uIn (uEps eps) wE
    let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
      Real.exp (-coneLogJacobian E a0 (fi p.2))
    let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
    let Lw := fun p => Real.log (Ωw p)
    (ContDiffOn ℝ 3 φw (Dw) ∧
      ContDiffOn ℝ 3 Lw (Dw) ∧
      ContDiffOn ℝ 4 rw (Dw) ∧
      ∀ p ∈ Dw,
        CG⁻¹*(|p.1|^(a0+2)+|p.2|^(2*m-1)) ≤ partialV (Dw) rw p ∧
        partialV (Dw) rw p ≤ CG*(|p.1|^(a0+2)+|p.2|^(2*m-1)) ∧
        CG⁻¹*(|p.1|^a0/(|p.1|^(a0+2)+|p.2|^(2*m-1))) ≤ (Ωw p / (partialV (Dw) rw p)) ∧
        (Ωw p / (partialV (Dw) rw p)) ≤ CG*(|p.1|^a0/(|p.1|^(a0+2)+|p.2|^(2*m-1))) ∧
        CG⁻¹*|p.1|^a0 ≤ Ωw p ∧ Ωw p ≤ CG*|p.1|^a0 ∧
        |partialV (Dw) φw p| ≤ CG*(|p.1|^(a0+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) Lw p| ≤ CG*(|p.1|^(a0+1)+|p.2|^(m-1-m/(a0+2))) ∧
        |partialV (Dw) (partialV (Dw) rw) p| ≤ CG*(|p.1|^(2*a0+3)+|p.1|^(a0+2)*|p.2|^(m-1-m/(a0+2))+|p.2|^(2*m-2)) ∧
        |partialV (Dw) (partialV (Dw) φw) p| ≤ CG*(|p.1|^(2*a0+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) (partialV (Dw) Lw) p| ≤ CG*(|p.1|^(2*a0+2)+|p.2|^(m-2-m/(a0+2))) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) rw)) p| ≤ CG*(|p.1|^(3*a0+4)+|p.1|^(a0+2)*|p.2|^(m-2-m/(a0+2))+|p.2|^(2*m-3)) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) φw)) p| ≤ CG*(|p.1|^(3*a0+3)+|p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|p.2|^(m-2-m/(a0+2))*|p.1|^(a0+1)) ∧
        |partialU (Dw) φw p| ≤ CG*|p.1|^(-1 : ℝ)) ∧
      (∀ p ∈ Dw,
        |partialV (Dw) (partialV (Dw) (partialV (Dw) Lw)) p| ≤
          CJ*T^(-(1/(4*m-2)))*(|p.1|^(3*a0+3)+|p.2|^(m-2-m/(a0+2))+|p.2|^(m-3)*T^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) (partialV (Dw) rw))) p| ≤
          CJ*T^(-(1/(4*m-2)))*(|p.1|^(4*a0+5)+|p.1|^(a0+2)*|p.2|^(m-2-m/(a0+2))+|p.2|^(m-3)+
            (|p.1|^(a0+2)+|p.2|^(2*m-1))*|p.2|^(m-3)*T^(-(1 : ℝ)/2)) ∧
        ∀ epsA : ℝ, 0 < epsA → epsA ≤ eps →
          |partialV Dw (partialV Dw (partialV Dw Lw)) p| +
          |partialV Dw (partialV Dw (partialV Dw (partialV Dw rw))) p| ≤
            CK*(2 : ℝ)^((n : ℝ)/((2*(n : ℝ)-1)*epsA)) ∧
          CK*(2 : ℝ)^((n : ℝ)/((2*(n : ℝ)-1)*epsA)) ≤ CK*(2 : ℝ)^(4/(7*epsA))) := @strip2GJ_fromPhysicalIncoming n c Λ C_N hn hΛ hc A hA hCN
end CriticalCollapse.RrChainD
