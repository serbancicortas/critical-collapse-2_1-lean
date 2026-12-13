module

public import CriticalCollapse.Proofs.MiscBGB.U9SelectedSource
public import CriticalCollapse.Proofs.MiscBGB.CurveInclusion

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set MeasureTheory DoubleNull GarfExact Ri211 Riabc272 Rij276 Ria279 NCData
open scoped ContDiff

/-- Graph node U9-BG (RR-63A-CLOSE section 7), using the complete
selected-solution BG-STRIP conclusion. The source X' is constructed
from landed RR-63A-U. Its existence and uniqueness are proved, rather
than extra assumptions. The complete uniform Prop. 3.1 package for
both c and c_epsilon, the original-region restrictions, and explicit
epsilon_P4 inclusion are retained. No Region II parent is assumed. -/
theorem u9Bg_of_graph_predecessors {n : ℕ} (hn : 4 ≤ n)
    {c Lambda UBG epsBG : ℝ}
    (hcn : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hLambda : Lambda < 0)
    (hUBG : 0 < UBG) (hepsBG : 0 < epsBG)
    (hUBGle : UBG ≤ u9SourceCutoff hn hLambda)
    {Ob rb phib : ℝ → ℝ × ℝ → ℝ}
    (hBGStrip : ∀ (uIn : ℝ) (huIn : uIn < 0) (hcut : |uIn| ≤ UBG),
      let hpar := u9Source_parameter (Lambda := Lambda) hn hcn
      let Omega := u9SourceLapse hn hLambda hpar huIn (le_trans hcut hUBGle)
      let r := u9SourceRadius hn hLambda hpar huIn (le_trans hcut hUBGle)
      let phi := u9SourceScalar hn hLambda hpar huIn (le_trans hcut hUBGle)
      let D : Set (ℝ × ℝ) := regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn
      let RI := regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn
      EqOn Omega (Ob uIn) D ∧ EqOn r (rb uIn) D ∧ EqOn phi (phib uIn) D ∧
      (∀ eps u : ℝ, 0 < eps → eps ≤ epsBG → u ∈ Icc uIn (Elem.uEps eps) →
        Omega (u, vCurveEps c Lambda eps u) = Ob uIn (u, vCurveEps c Lambda eps u) ∧
        r (u, vCurveEps c Lambda eps u) = rb uIn (u, vCurveEps c Lambda eps u) ∧
        phi (u, vCurveEps c Lambda eps u) = phib uIn (u, vCurveEps c Lambda eps u)) ∧
      RI ⊆ D ∧ EqOn Omega (Ob uIn) RI ∧ EqOn r (rb uIn) RI ∧ EqOn phi (phib uIn) RI) :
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
  obtain ⟨UC, hUC, hUC1, eC, heC, heC16, HC⟩ := bgStrip_curve_inclusion hn hcn hLambda
  let UB := min UBG UC
  let eB := min epsBG eC
  have hUB : 0 < UB := lt_min hUBG hUC
  have heB : 0 < eB := lt_min hepsBG heC
  have hUniversal : ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ UB →
      ∀ Omega r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Lambda
        (regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn) Omega r phi →
      HasCenterData (regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn)
        (phiCenterLog c) Omega r phi →
      let D : Set (ℝ × ℝ) := regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn
      let RI := regionK (c ^ (2 : ℕ)) ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ (2 : ℕ))) uIn
      EqOn Omega (Ob uIn) D ∧ EqOn r (rb uIn) D ∧ EqOn phi (phib uIn) D ∧
      (∀ eps u : ℝ, 0 < eps → eps ≤ eB → u ∈ Icc uIn (Elem.uEps eps) →
        Omega (u, vCurveEps c Lambda eps u) = Ob uIn (u, vCurveEps c Lambda eps u) ∧
        r (u, vCurveEps c Lambda eps u) = rb uIn (u, vCurveEps c Lambda eps u) ∧
        phi (u, vCurveEps c Lambda eps u) = phib uIn (u, vCurveEps c Lambda eps u)) ∧
      RI ⊆ D ∧ EqOn Omega (Ob uIn) RI ∧ EqOn r (rb uIn) RI ∧ EqOn phi (phib uIn) RI := by
    intro uIn huIn hcut Omega r phi hsol hdata
    have hcutBG : |uIn| ≤ UBG := hcut.trans (min_le_left _ _)
    have hcutS := hcutBG.trans hUBGle
    have hpar := u9Source_parameter (Lambda := Lambda) hn hcn
    have hs := u9Source_spec hn hLambda hpar huIn hcutS
    obtain ⟨hO, hR, hP⟩ := hs.2.2.2.2.2 Omega r phi hsol hdata
    obtain ⟨hBO, hBR, hBP, hBC, hSub, hBO0, hBR0, hBP0⟩ := hBGStrip uIn huIn hcutBG
    have hOE : EqOn Omega (Ob uIn) (regionK (c ^ 2) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ 2)) uIn) := fun p hp => (hO hp).symm.trans (hBO hp)
    have hRE : EqOn r (rb uIn) (regionK (c ^ 2) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ 2)) uIn) := fun p hp => (hR hp).symm.trans (hBR hp)
    have hPE : EqOn phi (phib uIn) (regionK (c ^ 2) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ 2)) uIn) := fun p hp => (hP hp).symm.trans (hBP hp)
    refine ⟨hOE, hRE, hPE, ?_, hSub, hOE.mono hSub, hRE.mono hSub, hPE.mono hSub⟩
    intro e u he heB hu
    have hcpt := HC e uIn u he (heB.trans (min_le_right _ _))
      (hcut.trans (min_le_right _ _)) hu
    exact ⟨hOE hcpt, hRE hcpt, hPE hcpt⟩
  obtain ⟨C0, hC0, C, hC, U, hU, hU1, hUle, eP, heP, heBG, he16, H⟩ :=
    u9Bg_of_bgStrip hn hcn hLambda hUB heB hUniversal
  exact ⟨C0, hC0, C, hC, U, hU, hU1, hUle.trans (min_le_left _ _),
    eP, heP, heBG.trans (min_le_left _ _), he16, H⟩

end CriticalCollapse.MiscBGB
