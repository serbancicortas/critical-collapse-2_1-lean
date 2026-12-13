module

public import CriticalCollapse.Proofs.NonColl.WholeConeOnSource
public import CriticalCollapse.Proofs.NonColl.PrescribedFullWidth
public import CriticalCollapse.Proofs.NonColl.WholeConeComparison

@[expose] public section

namespace CriticalCollapse.Skel

open NonColl Set B0 B0x287 BnChainA CentreExt DoubleNull Elem Geom Gcc258 LocRi191 NCData

set_option autoImplicit false

def P_main_noncollapsing_proposition_existence_single_solution : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ κ Cbg : ℝ), Λ < 0 → 0 < κ → 0 < Cbg →
    ∀ η ∈ Ioc (0 : ℝ) ((2 - b0alpha n) / 4),
    ∃ U Vstar : ℝ, 0 < U ∧ U < 1 ∧ 0 < Vstar ∧
    ∀ a V₀ : ℝ, |a| ≤ U → a < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∀ Ω₂ rbg φbg : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω₂ rbg φbg ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω₂) (b0D a) ∧
          ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D a) ∧
          ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D a)) ∧
        ∀ u ∈ Ico a 0, rbg (u,b0VGamma n u)=0 ∧
          hawkingMass Λ (b0P n a V₀) Ω₂ rbg (u,b0VGamma n u)=0 ∧
          φbg (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
          partialV (b0P n a V₀) rbg (u,b0VGamma n u)/
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) →
    (∀ p ∈ regionExt a V₀,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt a V₀) rbg p) →
    (∀ p ∈ regionExt a V₀, Ω₂ p ≤ Cbg * |p.1|^(b0c n^2)) →
    ∀ Vsharp : ℝ, 0 < Vsharp →
      Vsharp ≤ min 1 (κ / (2*Cbg)) * (4:ℝ)^(-(b0c n^2+2)) * V₀ / 2 →
    (∃ εB > 0, ∀ ε ∈ Ioo (0:ℝ) εB,
      let t := uEps ε
      let c := b0c n
      let oldCut := Function.invFunOn (bnTildeV n a V₀ Ω₂ rbg ε) (Icc 0 V₀) Vsharp
      ∀ (K J : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ),
      (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) →
      EqOn K (GammaCe.inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VC n Λ t)) →
      IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0VGamma n t) V₀))
        (Icc (b0VGamma n t) V₀) (Icc t (K V₀)) →
      ContDiffOn ℝ 3 XL (Icc t (K V₀)) →
      ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc t (K V₀)) →
      (∀ v ∈ Icc t (K V₀), GtCore148.edgeRay (Icc t (K V₀)) XL v = 0) →
      (∀ v ∈ Icc t (K V₀), 0 < derivWithin (fun ξ => (XL ξ).1) (Icc t (K V₀)) v) →
      (XL t).2.1 = 0 →
      (∀ V ∈ Icc (b0VGamma n t) V₀,
        (XL (K V)).1 = rbg (t,V) ∧ (XL (K V)).2.2 = (1-ε)*φbg (t,V)) →
      (∀ V ∈ Icc 0 V₀,
        Real.exp (XL (K V)).2.1 * J V / bnTildeJacobian n a V₀ Ω₂ rbg ε V =
          |t|^(-ε*c^2*(2-ε))*Ω₂ (t,V)) →
      ∀ d : BackwardDevelopment 3 Λ (kM a t (K V₀)) (dataM a t (K V₀))
        centerLine (phiCenterLog ((1-ε)*c))
        (fun p => Real.exp (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.1)
        (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).1)
        (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.2),
      IsMaximalBackwardDevelopment d →
      ∀ δc aN : ℝ, 0 < δc → 0 < aN →
        mixedCollar a t (K V₀) δc aN ⊆ d.domain →
        ∃ M : ℝ,
          (∀ p ∈ (d.domain ∩ kM a t (K oldCut)) \
            mixedCollar a t (K V₀) (δc/4) (aN/2), d.lapse p ≤ M) ∧
          (∀ p ∈ d.domain ∩ (Icc a t ×ˢ Icc (K 0) (K V₀)), d.lapse p ≤ M)) →
    ∃ ε₀ > 0, ε₀ ≤ min (1 / (200 * (n : ℝ)^2)) (eps1 a) ∧
    ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      let t := uEps ε
      let c := b0c n
      let L₀ := b0VGamma n t
      let oldCut := Function.invFunOn (bnTildeV n a V₀ Ω₂ rbg ε) (Icc 0 V₀) Vsharp
      |t|^η ≤ ε ∧
      ∃ (K J : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ),
      a < t ∧ t < 0 ∧ oldCut ∈ Ioo 0 V₀ ∧
      IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L₀ V₀)) (Icc L₀ V₀) (Icc t (K V₀)) ∧
      (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
      EqOn K (GammaCe.inverseOutgoingChart n) (Icc L₀ (b0VC n Λ t)) ∧
      ∃ d : BackwardDevelopment 3 Λ (kM a t (K V₀)) (dataM a t (K V₀))
        centerLine (phiCenterLog ((1-ε)*c))
        (fun p => Real.exp (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.1)
        (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).1)
        (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.2),
      IsMaximalBackwardDevelopment d ∧
      ((∀ V ∈ Icc L₀ V₀,
        d.radius (t,K V) = rbg (t,V) ∧ d.scalar (t,K V) = (1-ε)*φbg (t,V)) ∧
       (∀ V ∈ Icc 0 V₀,
        d.lapse (t,K V) * J V / bnTildeJacobian n a V₀ Ω₂ rbg ε V =
          |t|^(-ε*c^2*(2-ε))*Ω₂ (t,V))) ∧
    let F := fun v : ℝ => if v ≤ t then v else K (b0Vchart n v)
    let cut := vCurveEps c Λ ε t
    let L := (fun p : ℝ × ℝ => (p.1,F p.2)) ''
      (regionIIEps a t c Λ ε ∩ {p | p.2 ≤ cut})
    let M := (fun p : ℝ × ℝ => (p.1,F p.2)) ''
      (regionIIEps a t c Λ ε ∩ {p | cut ≤ p.2})
    let R := (fun p : ℝ × ℝ => (p.1,K p.2)) '' regionExtEps a t V₀
    d.domain = kM a t (K V₀) ∧
    d.domain = (fun p : ℝ × ℝ => (p.1,F p.2)) '' regionIEps a t c Λ ε ∪ L ∪ M ∪ R ∧
    ContDiffOn ℝ 3 d.lapse d.domain ∧ ContDiffOn ℝ 4 d.radius d.domain ∧
    ContDiffOn ℝ 3 d.scalar d.domain ∧
    (∀ i j, i+j ≤ 3 → ∀ u ∈ Icc a t,
      ((partialU L)^[i] ((partialV L)^[j] d.lapse)) (u,F cut) =
        ((partialU M)^[i] ((partialV M)^[j] d.lapse)) (u,F cut) ∧
      ((partialU M)^[i] ((partialV M)^[j] d.lapse)) (u,K 0) =
        ((partialU R)^[i] ((partialV R)^[j] d.lapse)) (u,K 0)) ∧
    (∀ i j, i+j ≤ 4 → ∀ u ∈ Icc a t,
      ((partialU L)^[i] ((partialV L)^[j] d.radius)) (u,F cut) =
        ((partialU M)^[i] ((partialV M)^[j] d.radius)) (u,F cut) ∧
      ((partialU M)^[i] ((partialV M)^[j] d.radius)) (u,K 0) =
        ((partialU R)^[i] ((partialV R)^[j] d.radius)) (u,K 0)) ∧
    (∀ i j, i+j ≤ 3 → ∀ u ∈ Icc a t,
      ((partialU L)^[i] ((partialV L)^[j] d.scalar)) (u,F cut) =
        ((partialU M)^[i] ((partialV M)^[j] d.scalar)) (u,F cut) ∧
      ((partialU M)^[i] ((partialV M)^[j] d.scalar)) (u,K 0) =
        ((partialU R)^[i] ((partialV R)^[j] d.scalar)) (u,K 0))

end CriticalCollapse.Skel
