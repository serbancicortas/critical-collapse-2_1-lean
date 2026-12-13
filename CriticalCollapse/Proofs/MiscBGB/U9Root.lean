module

public import CriticalCollapse.Proofs.MiscBGB.ParameterRestriction

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set MeasureTheory DoubleNull GarfExact Ri211 Riabc272 Rij276 Ria279 NCData
open scoped ContDiff

variable {n : ℕ} (hn : 4 ≤ n) {c Lambda UBG epsBG : ℝ}
    (hcn : c ^ (2 : ℕ) = 1 - 1 / (2 * (n : ℝ))) (hLambda : Lambda < 0)
    (hUBG : 0 < UBG) (hepsBG : 0 < epsBG)
    {Ob rb phib : ℝ → ℝ × ℝ → ℝ}
    (hBGStrip : ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ UBG →
      ∀ Omega r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Lambda
        (regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn) Omega r phi →
      HasCenterData (regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn)
        (phiCenterLog c) Omega r phi →
      let D : Set (ℝ × ℝ) := regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn
      let RI := regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn
      EqOn Omega (Ob uIn) D ∧ EqOn r (rb uIn) D ∧ EqOn phi (phib uIn) D ∧
      (∀ eps u : ℝ, 0 < eps → eps ≤ epsBG → u ∈ Icc uIn (Elem.uEps eps) →
        Omega (u, vCurveEps c Lambda eps u) = Ob uIn (u, vCurveEps c Lambda eps u) ∧
        r (u, vCurveEps c Lambda eps u) = rb uIn (u, vCurveEps c Lambda eps u) ∧
        phi (u, vCurveEps c Lambda eps u) = phib uIn (u, vCurveEps c Lambda eps u)) ∧
      RI ⊆ D ∧ EqOn Omega (Ob uIn) RI ∧ EqOn r (rb uIn) RI ∧ EqOn phi (phib uIn) RI)

include hn hcn hLambda hUBG hepsBG hBGStrip in
/-- Graph node U9-BG (RR-63A-CLOSE section 7), conditional only on
BG-STRIP. Every RR-63A-U clause, including all integral and RIB/source
majorants, is retained directly in the conclusion. The epsilon region
inclusion and the membership of both parameter pairs in the compact box
follow from their source definitions. Constants precede epsilon, u_in, and both c choices.
The BG-STRIP premise retains enlarged-region equality, every admissible
C_epsilon point, and original-region inclusion and equality, in the
centre-normalized (u,v) lapse gauge of the source contract. -/
theorem u9Bg_of_bgStrip :
    ∃ C0 : ℝ, 3 ≤ C0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧ U ≤ UBG ∧
    ∃ epsP4 : ℝ, 0 < epsP4 ∧ epsP4 ≤ epsBG ∧ epsP4 ≤ 1 / 16 ∧
      let CG : ℝ := 7*C0+8*|Lambda| *C0^ (2 : ℕ)
      let A : ℝ := 4*CG+16*C0
      let B : ℝ := 4*CG+2*A
      let T : ℝ := 1+32*C0+4*A+A+B+(4*C0+(3/2)*A)
      (∀ eps uIn : ℝ, 0 < eps → eps ≤ epsP4 → |uIn| ≤ U →
        regionIEps uIn (Elem.uEps eps) c Lambda eps ⊆
          regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn) ∧
      ∀ eps uIn : ℝ, 0 ≤ eps → eps ≤ 1 / 16 → uIn < 0 → |uIn| ≤ U →
      ∀ d : ℝ, d = c ∨ d = cEps c eps → ∃ Ω r φ : ℝ × ℝ → ℝ,
      let K : ℝ := (4 : ℝ) ^ (zC d - 1) * |Lambda| ^ (1 / d ^ (2 : ℕ))
      let D : Set (ℝ × ℝ) := regionK (d ^ (2 : ℕ)) K uIn
      (let f : ℝ × ℝ → ℝ := fun q : ℝ × ℝ => φ q-phi d q
      let δ : ℝ := (1-d^ (2 : ℕ))*(3+2*d^ (2 : ℕ))/2
      let β : ℝ := (2-d^ (2 : ℕ)*(d^ (2 : ℕ)+1))/2
      let γ : ℝ × ℝ → ℝ := fun p => Ω p/partialV D r p
      let M : ℝ × ℝ → ℝ := fun q : ℝ × ℝ => |partialU D φ q*partialV D f q|+|partialV D (phi d) q*partialU D f q|+(|Lambda|/2)*Ω q
      let G : ℝ × ℝ → ℝ := partialV D (partialV D (partialU D (partialV D (fun q : ℝ × ℝ => Real.sqrt (r q)*f q))))
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Lambda D Ω r φ) ∧
      HasCenterData D (phiCenterLog d) Ω r φ ∧
      ContDiffOn ℝ ∞ Ω D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D ∧
      (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Lambda D Ω' r' φ' → HasCenterData D (phiCenterLog d) Ω' r' φ' →
          EqOn Ω Ω' D ∧ EqOn r r' D ∧ EqOn φ φ' D) ∧
      (∀ p : ℝ × ℝ, p ∈ D →
        |γ p-gamma d p| ≤ C*(|p.1|^β*|gamma d p|) ∧
        C⁻¹*|gamma d p| ≤ |γ p| ∧ |γ p| ≤ C*|gamma d p| ∧
        |r p-radius p| ≤ C*(|p.1|^β*|p.2-p.1|) ∧
        C⁻¹*(|p.1|-|p.2|) ≤ r p ∧ r p ≤ C*(|p.1|-|p.2|) ∧
        |partialV D r p-1/2| ≤ C*(r p)^ (2 : ℕ)*(|p.1|/|p.2|)^(d^ (2 : ℕ)) ∧
        |partialV D r p-1/2| ≤ C*|p.1|^(2-d^ (2 : ℕ)*(d^ (2 : ℕ)+1)) ∧
        |partialU D r p+1/2| ≤ C*min ((r p)^ (2 : ℕ)*(|p.1|/|p.2|)^(d^ (2 : ℕ))) (r p*|p.1|) ∧
        |r p-radius p| ≤ C*min ((r p)^ (3 : ℕ)*(|p.1|/|p.2|)^(d^ (2 : ℕ))) ((r p)^ (2 : ℕ)*|p.1|) ∧
        energy D f p ≤ C*(r p*|p.1|^(2*((1-d^ (2 : ℕ))*(3+2*d^ (2 : ℕ))/2))) ∧
        |Real.log (γ p)-Real.log (gamma d p)| ≤ C*|p.1|^(2-d^ (2 : ℕ)*(d^ (2 : ℕ)+1)) ∧
        C⁻¹*(|p.1|/|p.2|)^(d^ (2 : ℕ)) ≤ Ω p ∧ Ω p ≤ C*(|p.1|/|p.2|)^(d^ (2 : ℕ)) ∧
        C⁻¹*(|p.1|/|p.2|)^(d^ (2 : ℕ)) ≤ γ p ∧ γ p ≤ C*(|p.1|/|p.2|)^(d^ (2 : ℕ))) ∧
      (∀ p : ℝ × ℝ, p ∈ D →
        |f p| ≤ C*r p*|p.1|^δ ∧
        |scalarForcing D r d p| ≤ C*r p*(|p.1|/|p.2|)^(d^ (2 : ℕ)) ∧
        (p.1 < p.2 →
          partialU D (partialV D (weightedScalar r φ d)) p =
            scalarForcing D r d p/(2*Real.sqrt (r p)) +
            (Lambda/4)*f p*Real.sqrt (r p)*Ω p - f p*partialU D r p*partialV D r p/(4*r p*Real.sqrt (r p)) ∧
          |partialU D (partialV D (weightedScalar r φ d)) p| ≤
            C*(Real.sqrt (r p)*(|p.1|/|p.2|)^(d^ (2 : ℕ))+|p.1|^δ/Real.sqrt (r p))) ∧
        |partialU D (weightedScalar r φ d) p| ≤ C*Real.sqrt (r p)*|p.1|^δ ∧
        |partialV D (weightedScalar r φ d) p| ≤
          C*Real.sqrt (r p)*(|p.1| *(|p.1|/|p.2|)^(d^ (2 : ℕ))+|p.1|^δ) ∧
        |partialU D f p| ≤ C*|p.1|^δ ∧
        |partialV D f p| ≤ C*(|p.1| *(|p.1|/|p.2|)^(d^ (2 : ℕ))+|p.1|^δ) ∧
        |partialV D (logLapseError Ω d) p| ≤ C*|p.1|^δ*Real.sqrt (|p.1|/|p.2|) ∧
        |partialU D (logLapseError Ω d) p| ≤ C*|p.1|^δ ∧
        |partialV D Ω p| ≤ C*(|p.1|/|p.2|)^(d^ (2 : ℕ))/|p.2| ∧
        |partialU D Ω p| ≤ C*(|p.1|/|p.2|)^(d^ (2 : ℕ))/|p.1| ∧
        |partialV D (partialV D r) p| ≤ C*r p*(|p.1|/|p.2|)^(d^ (2 : ℕ)+1) ∧
        |partialU D (partialU D r) p| ≤ C*|p.1| ∧
        |f p| ≤ ∫ t in p.1..p.2, |partialV D f (p.1,t)| ∧
        |partialV D (weightedScalar r φ d) p| ≤ ∫ s in p.1..p.2,
          (2*radiusConstant Lambda (d^ (2 : ℕ))*Real.sqrt (r p)*(|p.1|/|p.2|)^(d^ (2 : ℕ))+
            2*weightedConstant Lambda (d^ (2 : ℕ)) K*|p.1|^δ*(p.2-s)^(-(1:ℝ)/2)) ∧
        |partialU D (weightedScalar r φ d) p| ≤ ∫ t in p.1..p.2,
          (2*radiusConstant Lambda (d^ (2 : ℕ))*Real.sqrt (r p)*(|p.1|/|t|)^(d^ (2 : ℕ))+
            2*weightedConstant Lambda (d^ (2 : ℕ)) K*|p.1|^δ*(t-p.1)^(-(1:ℝ)/2)) ∧
        (|partialV D (logLapseError Ω d) p| ≤ ∫ s in p.1..p.2, M (s,p.2) ∧
          |partialU D (logLapseError Ω d) p| ≤ ∫ t in p.1..p.2, M (p.1,t) ∧
          |partialV D (partialV D r) p| ≤ (|Lambda|/2)*∫ s in p.1..p.2,
            (|r (s,p.2)*partialV D Ω (s,p.2)|+|Ω (s,p.2)*partialV D r (s,p.2)|) ∧
          |partialU D (partialU D r) p| ≤ (|Lambda|/2)*∫ t in p.1..p.2,
            (|r (p.1,t)*partialU D Ω (p.1,t)|+|Ω (p.1,t)*partialU D r (p.1,t)|))) ∧
      ((∀ p : ℝ × ℝ, p ∈ D →
        (1/4 ≤ partialV D r p ∧ partialV D r p ≤ 3/4 ∧
        1/4 ≤ -partialU D r p ∧ -partialU D r p ≤ 3/4 ∧
        (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 ∧
        2*r p/3 ≤ radius p ∧ radius p ≤ 2*r p) ∧
        |scalarForcing D r d p| ≤ C*(r p)^ (2 : ℕ)*(|p.1|^(d^ (2 : ℕ)-1/2)*|p.2|^(-d^ (2 : ℕ)-1/2)) ∧
        energy D f p ≤ C*(r p)^ (5 : ℕ)*(|p.1|^(d^ (2 : ℕ)-1/2)*|p.2|^(-d^ (2 : ℕ)-1/2))^ (2 : ℕ) ∧
        |f p| ≤ C*min ((r p)^ (3 : ℕ)*(|p.1|^(d^ (2 : ℕ)-1/2)*|p.2|^(-d^ (2 : ℕ)-1/2)))
        ((r p)^ (2 : ℕ)*(|p.1|^(d^ (2 : ℕ)-1/2)*|p.2|^(-d^ (2 : ℕ)-1/2))*|p.2|) ∧
        |partialU D f p| ≤ C*min ((r p)^ (2 : ℕ)*(|p.1|^(d^ (2 : ℕ)-1/2)*|p.2|^(-d^ (2 : ℕ)-1/2)))
        (r p*(|p.1|^(d^ (2 : ℕ)-1/2)*|p.2|^(-d^ (2 : ℕ)-1/2))*|p.2|) ∧
        |partialV D f p| ≤ C*(r p)^ (2 : ℕ)*(|p.1|^(d^ (2 : ℕ)-1/2)*|p.2|^(-d^ (2 : ℕ)-1/2)) ∧
        |partialU D (partialV D f) p| ≤ C*r p*(|p.1|^(d^ (2 : ℕ)-1/2)*|p.2|^(-d^ (2 : ℕ)-1/2))) ∧
      (∀ p : ℝ × ℝ, p ∈ D →
        |partialU D φ p| ≤ C/|p.1| ∧
        |partialV D φ p| ≤ C*|p.1*p.2|^(-(1:ℝ)/2) ∧
        |partialV D (fun q : ℝ × ℝ => Real.log (Ω q)) p| ≤ C/|p.2| ∧
        |partialV D Ω p| ≤ C*|p.1|^(d^ (2 : ℕ))*|p.2|^(-d^ (2 : ℕ)-1) ∧
        |partialV D (partialV D r) p| ≤ C*r p*(|p.1|/|p.2|)^(d^ (2 : ℕ)+1)) ∧
      (∀ p : ℝ × ℝ, p ∈ D →
        |partialV D (scalarForcing D r d) p| ≤ C*r p*|p.1|^(d^ (2 : ℕ))*|p.2|^(-d^ (2 : ℕ)-1) ∧
        |partialU D (partialV D (partialV D (fun q : ℝ × ℝ => Real.sqrt (r q)*f q))) p| ≤
        C*Real.sqrt (r p)*|p.1|^(d^ (2 : ℕ))*|p.2|^(-d^ (2 : ℕ)-1) ∧
        |partialV D (partialV D f) p| ≤ C*r p*|p.1|^(d^ (2 : ℕ))*|p.2|^(-d^ (2 : ℕ)-1) ∧
        |partialU D (partialV D (partialV D f)) p| ≤ C*|p.1|^(d^ (2 : ℕ))*|p.2|^(-d^ (2 : ℕ)-1)) ∧
      (∀ p : ℝ × ℝ, p ∈ D →
        (∀ a b : ℝ, p.1 ≤ a → a ≤ b → b ≤ p.2 →
        (∫ s in a..b, |partialU D (partialV D (logLapseError Ω d)) (s,p.2)|) ≤
          ∫ s in p.1..p.2, (ribB15Majorant (d^ (2 : ℕ)) Lambda C0 T T r) (s,p.2)) ∧
        (∫ s in p.1..p.2, (ribB15Majorant (d^ (2 : ℕ)) Lambda C0 T T r) (s,p.2)) ≤ C*r p*(|p.1|^(d^ (2 : ℕ)+1/2)*|p.2|^(-d^ (2 : ℕ)-1/2)) ∧
        |partialV D (logLapseError Ω d) p| ≤ C*r p*(|p.1|^(d^ (2 : ℕ)+1/2)*|p.2|^(-d^ (2 : ℕ)-1/2)) ∧
        |logLapseError Ω d p| ≤ C*r p*(|p.1|^(d^ (2 : ℕ)+1/2)*|p.2|^(-d^ (2 : ℕ)+1/2)) ∧
        |Ω p-lapse d p| ≤ C*r p*(|p.1|^(2*d^ (2 : ℕ)+1/2)*|p.2|^(-2*d^ (2 : ℕ)+1/2)))) ∧
      (∀ p : ℝ × ℝ, p ∈ D →
        |partialV D (partialU D (partialV D (logLapseError Ω d))) p| ≤ C*|p.1|^(d^ (2 : ℕ))*|p.2|^(-d^ (2 : ℕ)-1) ∧
        (p.1 = p.2 → partialV D (partialV D (fun q : ℝ × ℝ => Real.log (Ω q))) p =
        |Lambda|/2+partialV D (partialV D (fun q : ℝ × ℝ => Real.log (lapse d q))) p) ∧
        |partialV D (partialV D (fun q : ℝ × ℝ => Real.log (Ω q))) p-
        partialV D (partialV D (fun q : ℝ × ℝ => Real.log (lapse d q))) p+Lambda/2| ≤ C*(|p.1|/|p.2|)^(d^ (2 : ℕ)+1) ∧
        |partialV D (partialV D (fun q : ℝ × ℝ => Real.log (Ω q))) p| ≤ C/|p.2|^ (2 : ℕ) ∧
        |partialV D (partialV D Ω) p| ≤ C*|p.1|^(d^ (2 : ℕ))*|p.2|^(-d^ (2 : ℕ)-2) ∧
        |partialV D (partialV D Ω) p-partialV D (partialV D (lapse d)) p| ≤
      C*(|p.1|/|p.2|)^(2*d^ (2 : ℕ)+3/2) ∧
        |partialV D (partialV D (partialV D r)) p| ≤
      C*|p.1|^(d^ (2 : ℕ)+2)*|p.2|^(-d^ (2 : ℕ)-2) ∧
        |partialV D (partialV D (scalarForcing D r d)) p| ≤
      C*|p.1|^(d^ (2 : ℕ)+1)*|p.2|^(-d^ (2 : ℕ)-2)) ∧
      ((∀ p : ℝ × ℝ, p ∈ D → p.1 < p.2 → |G p| ≤ C*(r p)^(-(1:ℝ)/2)*|p.1|^(d^ (2 : ℕ)+1)*|p.2|^(-d^ (2 : ℕ)-2)) ∧
      (∀ p : ℝ × ℝ, p ∈ D → |partialV D (partialV D (partialV D f)) p| ≤ C*|p.1|^(d^ (2 : ℕ)+1)*|p.2|^(-d^ (2 : ℕ)-2)) ∧
      (∀ p : ℝ × ℝ, p ∈ D → ∀ a b : ℝ, p.1 ≤ a → a ≤ b → b ≤ p.2 →
        IntervalIntegrable (fun s => G (s,p.2)) volume p.1 p.2 ∧
        (∫ s in a..b, |G (s,p.2)|) ≤ 8*C*Real.sqrt (r p)*|p.1|^(d^ (2 : ℕ)+1)*|p.2|^(-d^ (2 : ℕ)-2)) ∧
      (∀ p : ℝ × ℝ, p ∈ D → |partialV D (partialV D (partialU D (partialV D (logLapseError Ω d)))) p| ≤
        C*|p.1|^(d^ (2 : ℕ))*|p.2|^(-d^ (2 : ℕ)-2)) ∧
      (∀ p : ℝ × ℝ, p ∈ D → partialV D (partialV D (partialV D (logLapseError Ω d))) p =
        -∫ s in p.1..p.2, partialV D (partialV D (partialU D (partialV D (logLapseError Ω d)))) (s,p.2) ∧
        |partialV D (partialV D (partialV D (logLapseError Ω d))) p| ≤
          C*|p.1|^(d^ (2 : ℕ)+1)*|p.2|^(-d^ (2 : ℕ)-2)) ∧
      (∀ t, (t,t) ∈ D → partialV D (partialV D (partialV D (logLapseError Ω d))) (t,t) = 0) ∧
      (∀ p : ℝ × ℝ, p ∈ D → |partialV D (partialV D (partialV D (fun q : ℝ × ℝ => Real.log (Ω q)))) p-
        partialV D (partialV D (partialV D (fun q : ℝ × ℝ => Real.log (lapse d q)))) p| ≤
          C*|p.1|^(d^ (2 : ℕ)+1)*|p.2|^(-d^ (2 : ℕ)-2)) ∧
      (∀ t, (t,t) ∈ D →
        partialU D (partialV D (logLapseError Ω d)) (t,t) = Lambda/2 ∧
        partialV D (partialU D (partialV D (logLapseError Ω d))) (t,t) = 0)) ∧
      (∀ p : ℝ × ℝ, p ∈ D →
        |partialU D (partialV D (partialV D (fun q : ℝ × ℝ => Real.log (Ω q)))) p-
          partialU D (partialV D (partialV D (fun q : ℝ × ℝ => Real.log (lapse d q)))) p| ≤
            C*|p.1|^(d^ (2 : ℕ))*|p.2|^(-d^ (2 : ℕ)-1) ∧
        (p.1 < p.2 →
          |partialU D (partialV D (partialV D (partialV D (fun q : ℝ × ℝ => Real.sqrt (r q)*f q)))) p| ≤
            C*(r p)^(-(1:ℝ)/2)*|p.1|^(d^ (2 : ℕ)+1)*|p.2|^(-d^ (2 : ℕ)-2))) ) ∧
      (∀ Omega0 r0 phi0 : ℝ × ℝ → ℝ,
        let RI := regionK (d ^ (2 : ℕ)) ((4 : ℝ) ^ zC d * |Lambda| ^ (1 / d ^ (2 : ℕ))) uIn
        IsDoubleNullSolution 2 Lambda RI Omega0 r0 phi0 →
        HasCenterData RI (phiCenterLog d) Omega0 r0 phi0 →
        EqOn Ω Omega0 RI ∧ EqOn r r0 RI ∧ EqOn φ phi0 RI) ∧
      (d = c →
        EqOn Ω (Ob uIn) D ∧ EqOn r (rb uIn) D ∧ EqOn φ (phib uIn) D ∧
        (∀ e u : ℝ, 0 < e → e ≤ epsP4 → u ∈ Icc uIn (Elem.uEps e) →
          Ω (u, vCurveEps c Lambda e u) = Ob uIn (u, vCurveEps c Lambda e u) ∧
          r (u, vCurveEps c Lambda e u) = rb uIn (u, vCurveEps c Lambda e u) ∧
          φ (u, vCurveEps c Lambda e u) = phib uIn (u, vCurveEps c Lambda e u)) ∧
        regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn ⊆ D ∧
        EqOn Ω (Ob uIn) (regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn) ∧
        EqOn r (rb uIn) (regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn) ∧
        EqOn φ (phib uIn) (regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn)) := by
  obtain ⟨C0, hC0, C, hC, US, hUS, hUS1, H⟩ := rr63aU hn hLambda
  obtain ⟨epsG, hepsG, hepsG1, Hinc⟩ := u9Bg_epsilon_inclusion hn hcn hLambda
  let U := min US UBG
  let epsP4 := min epsG epsBG
  have hU : 0 < U := lt_min hUS hUBG
  have hEP : 0 < epsP4 := lt_min hepsG hepsBG
  refine ⟨C0, hC0, C, hC, U, hU, (min_le_left _ _).trans hUS1,
    min_le_right _ _, epsP4, hEP, min_le_right _ _, (min_le_left _ _).trans hepsG1, ?_⟩
  dsimp only
  dsimp only at H
  refine ⟨?_, ?_⟩
  · intro eps uIn he0 he1 hu
    exact Hinc eps uIn he0 (he1.trans (min_le_left _ _))
      (hu.trans ((min_le_left _ _).trans hUS1))
  · intro eps uIn he0 he1 huIn huCut d hd
    have hpar (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
        (d ^ (2 : ℕ), (4 : ℝ) ^ (zC d - s) * |Lambda| ^ (1 / d ^ (2 : ℕ))) ∈ campaignParameters n Lambda := by
      rcases hd with rfl | rfl
      · simpa only [cEps, zEps, zC, sub_zero, one_mul] using
          u9Bg_parameters hn (Lambda := Lambda) hcn (eps := 0) (by norm_num) (by norm_num) hs0 hs1
      · exact u9Bg_parameters hn (Lambda := Lambda) hcn he0 he1 hs0 hs1
    let K : ℝ := (4 : ℝ) ^ (zC d - 1) * |Lambda| ^ (1 / d ^ (2 : ℕ))
    let K0 := (4 : ℝ) ^ zC d * |Lambda| ^ (1 / d ^ (2 : ℕ))
    have hcut : |uIn| ≤ US := huCut.trans (min_le_left _ _)
    obtain ⟨Ω, r, φ, hFull⟩ := H d K uIn (hpar 1 (by norm_num) le_rfl) huIn hcut
    have hS := hFull.1
    have hData := hFull.2.1
    obtain ⟨O0, r0, p0, hFull0⟩ := H d K0 uIn (by simpa only [sub_zero] using hpar 0 le_rfl (by norm_num)) huIn hcut
    have hS0 := hFull0.1 2 le_rfl
    have hUnique0 := hFull0.2.2.2.2.2.1
    have hsub := u9Bg_original_subset (c := d) (uIn := uIn) hLambda
    have hRes := Model2.isDoubleNullSolution_mono (hS 2 le_rfl) hsub hS0.2.1
    have hDataRes := R1fu287.hasCenterData_mono (hS 2 le_rfl) hData hsub hS0.2.1
    refine ⟨Ω, r, φ, hFull, ?_, ?_⟩
    · intro Omega0 radius0 scalar0 hsol0 hdata0
      obtain ⟨hO1, hR1, hP1⟩ := hUnique0 Ω r φ hRes hDataRes
      obtain ⟨hO2, hR2, hP2⟩ := hUnique0 Omega0 radius0 scalar0 hsol0 hdata0
      exact ⟨fun p hp => (hO1 hp).symm.trans (hO2 hp),
        fun p hp => (hR1 hp).symm.trans (hR2 hp),
        fun p hp => (hP1 hp).symm.trans (hP2 hp)⟩
    · intro hdc
      subst d
      obtain ⟨hO, hR, hP, hCurve, hSub, hO0, hR0, hP0⟩ :=
        hBGStrip uIn huIn (huCut.trans (min_le_right _ _)) Ω r φ (hS 2 le_rfl) hData
      exact ⟨hO, hR, hP, fun e u he heP hu =>
        hCurve e u he (heP.trans (min_le_right _ _)) hu, hSub, hO0, hR0, hP0⟩

end CriticalCollapse.MiscBGB
