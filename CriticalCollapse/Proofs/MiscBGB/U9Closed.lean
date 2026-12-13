module

public import CriticalCollapse.Proofs.MiscBGB.BackgroundClosed
public import CriticalCollapse.Proofs.MiscBGB.U9Contract

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Elem MeasureTheory DoubleNull GarfExact Ri211 Riabc272 Rij276 Ria279 NCData
open scoped ContDiff

/-- Graph node U9-BG (RR-63A-CLOSE section 7): the entire uniform
Prop. 3.1 package at c and c-epsilon, original-region restrictions and explicit
epsilon-P4 inclusion, with background identification proved internally on the
actual selected family. All constants precede epsilon and the cone. -/
theorem u9Bg {n : ℕ} (hn : 4 ≤ n) {Lambda : ℝ} (hLambda : Lambda < 0) :
    let c := b0c n
    ∃ C0 : ℝ, 3 ≤ C0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧ U ≤ bgSourceCutoff hn hLambda ∧
    ∃ epsP4 : ℝ, 0 < epsP4 ∧ epsP4 ≤ 1 / 16 ∧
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
        EqOn Ω (bgSourceLapse hn hLambda uIn) D ∧ EqOn r (bgSourceRadius hn hLambda uIn) D ∧ EqOn φ (bgSourceScalar hn hLambda uIn) D ∧
        (∀ e u : ℝ, 0 < e → e ≤ epsP4 → u ∈ Icc uIn (Elem.uEps e) →
          Ω (u, vCurveEps c Lambda e u) = bgSourceLapse hn hLambda uIn (u, vCurveEps c Lambda e u) ∧
          r (u, vCurveEps c Lambda e u) = bgSourceRadius hn hLambda uIn (u, vCurveEps c Lambda e u) ∧
          φ (u, vCurveEps c Lambda e u) = bgSourceScalar hn hLambda uIn (u, vCurveEps c Lambda e u)) ∧
        regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn ⊆ D ∧
        EqOn Ω (bgSourceLapse hn hLambda uIn) (regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn) ∧
        EqOn r (bgSourceRadius hn hLambda uIn) (regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn) ∧
        EqOn φ (bgSourceScalar hn hLambda uIn) (regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn)) := by
  intro c
  obtain ⟨UBG,hUBG,_,hUB0,hUS,_,epsBG,hepsBG,_,HBG⟩ := bgStrip hn hLambda
  obtain ⟨C0,hC0,C,hC,U,hU,hU1,hUB,e,he,_,he16,H⟩ :=
    u9Bg_of_graph_predecessors hn (b0Par_c_sq n hn) hLambda hUBG hepsBG hUS
      (Ob := bgSourceLapse hn hLambda) (rb := bgSourceRadius hn hLambda)
      (phib := bgSourceScalar hn hLambda) (by
        intro uIn huIn hcut
        have hpar := u9Source_parameter (Lambda := Lambda) hn (b0Par_c_sq n hn)
        have hs := u9Source_spec hn hLambda hpar huIn (le_trans hcut hUS)
        exact HBG uIn huIn hcut _ _ _ (hs.1 2 le_rfl) hs.2.1)
  exact ⟨C0,hC0,C,hC,U,hU,hU1,hUB.trans hUB0,e,he,he16,H⟩

end CriticalCollapse.MiscBGB
