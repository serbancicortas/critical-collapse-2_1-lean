module

public import CriticalCollapse.Proofs.RrChainA.CenterSubregion
public import CriticalCollapse.Proofs.RrChainA.ThresholdPowers
public import CriticalCollapse.Proofs.MiscBGB.U9Closed
public import CriticalCollapse.Proofs.R1fu287.Main

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact Ri211 Riabc272 Rij276 Ria279 NCData Elem MiscBGB
open scoped ContDiff

/-- Graph node RR-63-A (RR-63A-CLOSE L264–284): scalar reflection
preserves the double-null solution in the same metric and chart. -/
private theorem rr63a_negSolution {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ) :
    IsDoubleNullSolution k Λ D Ω r (fun p => -φ p) := by
  obtain ⟨hk,hD,hΩ,hr,hφ,hpos,heq⟩ := hs
  have eU (p : ℝ × ℝ) (hp : p ∈ D) :
      partialU D (fun q => -φ q) p = -partialU D φ p := by
    simp [partialU, fderivWithin_fun_neg (hD p hp)]
  have eV (p : ℝ × ℝ) (hp : p ∈ D) :
      partialV D (fun q => -φ q) p = -partialV D φ p := by
    simp [partialV, fderivWithin_fun_neg (hD p hp)]
  refine ⟨hk,hD,hΩ,hr,hφ.neg,hpos,?_⟩
  intro p hp
  have eUV : partialU D (partialV D (fun q => -φ q)) p =
      -partialU D (partialV D φ) p := by
    rw [partialU_congr eV hp]
    simp [partialU, fderivWithin_fun_neg (hD p hp)]
  obtain ⟨hscalar,hradius,hlapse,hRayU,hRayV⟩ := heq p hp
  refine ⟨?_,hradius,?_,?_,?_⟩
  · rw [eUV,eU p hp,eV p hp]; linarith only [hscalar]
  · rw [eU p hp,eV p hp]; nlinarith only [hlapse]
  · simpa only [eU p hp,neg_sq] using hRayU
  · simpa only [eV p hp,neg_sq] using hRayV

/-- Graph node RR-63-A (P63-65-RERUNS L14–17, RR-63A-CLOSE
L264–284): reversing the scalar sign reverses its complete centre datum
and preserves the centre-normalised metric data. -/
theorem rr63a_negCenterData {D : Set (ℝ × ℝ)} {c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hd : HasCenterData D (phiCenterLog c) Ω r φ) :
    HasCenterData D (phiCenterLog (-c)) Ω r (fun p => -φ p) := by
  have hφ : phiCenterLog (-c) = -(phiCenterLog c) := by
    funext t
    simp [phiCenterLog]
  refine ⟨hd.1,?_⟩
  intro p hp he
  obtain ⟨hr,hval,hU,hV,hΩ,hΩU,hΩV⟩ := hd.2 p hp he
  have eU : partialU D (fun q => -φ q) p = -partialU D φ p := by
    simp [partialU, fderivWithin_fun_neg (hD p hp)]
  have eV : partialV D (fun q => -φ q) p = -partialV D φ p := by
    simp [partialV, fderivWithin_fun_neg (hD p hp)]
  refine ⟨hr,?_,?_,?_,hΩ,hΩU,hΩV⟩
  · change -φ p = phiCenterLog (-c) p.1
    rw [hval,hφ]; rfl
  · rw [eU,hU,hφ,deriv.neg,neg_div]
  · rw [eV,hV,hφ,deriv.neg,neg_div]

/-- Graph node RR-63-A (P63-65-RERUNS L179–206, RR-63A-CLOSE L48–57,
L81–142 and L264–284): the full uniform Region I reference at the
epsilon parameter restricts to the centre part of the actual region and
agrees there with every epsilon development with the prescribed centre
data. The enlarged background and its source identification use the
landed U9-BG theorem, with its cone and epsilon-P4 caps retained. -/
theorem rr63a_source {n : ℕ} {Λ eta : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) :
    ∃ C0 ≥ 3, ∃ C > 0, ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∃ epsP4 > 0, ∃ epsRR > 0, epsRR ≤ epsP4 ∧
      epsRR ≤ 1/(200*(n : ℝ)^2) ∧
      let CG := 7*C0+8*|Λ| *C0^2
      let A := 4*CG+16*C0
      let B := 4*CG+2*A
      let T := 1+32*C0+4*A+A+B+(4*C0+(3/2)*A)
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
      ∀ eps : ℝ, 0 < eps → eps < epsRR → uIn < uEps eps →
      let G := regionIEps uIn (uEps eps) c Λ eps
      let S := G ∩ {p | p.2 ≤ uEps eps}
      let E := regionK (c^2) ((4 : ℝ)^(zC c-1)*|Λ|^(1/c^2)) uIn
      (G ⊆ E ∧
        ∃ ΩB rB φB : ℝ × ℝ → ℝ,
          (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ E ΩB rB φB) ∧
          HasCenterData E (phiCenterLog c) ΩB rB φB ∧
          EqOn ΩB (bgSourceLapse hn hΛ uIn) E ∧
          EqOn rB (bgSourceRadius hn hΛ uIn) E ∧
          EqOn φB (fun p => (c / b0c n) * bgSourceScalar hn hΛ uIn p) E) ∧
      ∃ Ω r φ : ℝ × ℝ → ℝ,
      let ce := cEps c eps
      let K := curveCoeffEps c Λ eps
      let D := regionK (ce^2) K uIn
      let f := fun q => φ q-phi ce q
      let δ := (1-ce^2)*(3+2*ce^2)/2
      let β := (2-ce^2*(ce^2+1))/2
      let γ := fun p => Ω p/partialV D r p
      let M := fun q => |partialU D φ q*partialV D f q|+|partialV D (phi ce) q*partialU D f q|+(|Λ|/2)*Ω q
      let F := partialV D (partialV D (partialU D (partialV D (fun q => Real.sqrt (r q)*f q))))
      (S ⊆ D ∧
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ S Ω r φ) ∧
        HasCenterData S (phiCenterLog ce) Ω r φ ∧
        (∀ ΩE rE φE : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 2 Λ G ΩE rE φE → HasCenterData G (phiCenterLog ce) ΩE rE φE →
          EqOn ΩE Ω S ∧ EqOn rE r S ∧ EqOn φE φ S ∧
          EqOn (partialU G rE) (partialU D r) S ∧ EqOn (partialV G rE) (partialV D r) S ∧
          ∀ k : ℕ, IsDoubleNullSolution k Λ G ΩE rE φE →
            (∀ j : ℕ, j ≤ k →
              EqOn (iteratedFDerivWithin ℝ j ΩE G) (iteratedFDerivWithin ℝ j Ω D) S ∧
              EqOn (iteratedFDerivWithin ℝ j φE G) (iteratedFDerivWithin ℝ j φ D) S) ∧
            (∀ j : ℕ, j ≤ k+1 →
              EqOn (iteratedFDerivWithin ℝ j rE G) (iteratedFDerivWithin ℝ j r D) S))) ∧
      (
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D Ω r φ) ∧
      HasCenterData D (phiCenterLog ce) Ω r φ ∧
      ContDiffOn ℝ ∞ Ω D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D ∧
      (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ D Ω' r' φ' → HasCenterData D (phiCenterLog ce) Ω' r' φ' →
          EqOn Ω Ω' D ∧ EqOn r r' D ∧ EqOn φ φ' D) ∧
      (∀ p ∈ D,
        |γ p-gamma ce p| ≤ C*(|p.1|^β*|gamma ce p|) ∧
        C⁻¹*|gamma ce p| ≤ |γ p| ∧ |γ p| ≤ C*|gamma ce p| ∧
        |r p-radius p| ≤ C*(|p.1|^β*|p.2-p.1|) ∧
        C⁻¹*(|p.1|-|p.2|) ≤ r p ∧ r p ≤ C*(|p.1|-|p.2|) ∧
        |partialV D r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(ce^2) ∧
        |partialV D r p-1/2| ≤ C*|p.1|^(2-ce^2*(ce^2+1)) ∧
        |partialU D r p+1/2| ≤ C*min ((r p)^2*(|p.1|/|p.2|)^(ce^2)) (r p*|p.1|) ∧
        |r p-radius p| ≤ C*min ((r p)^3*(|p.1|/|p.2|)^(ce^2)) ((r p)^2*|p.1|) ∧
        energy D f p ≤ C*(r p*|p.1|^(2*((1-ce^2)*(3+2*ce^2)/2))) ∧
        |Real.log (γ p)-Real.log (gamma ce p)| ≤ C*|p.1|^(2-ce^2*(ce^2+1)) ∧
        C⁻¹*(|p.1|/|p.2|)^(ce^2) ≤ Ω p ∧ Ω p ≤ C*(|p.1|/|p.2|)^(ce^2) ∧
        C⁻¹*(|p.1|/|p.2|)^(ce^2) ≤ γ p ∧ γ p ≤ C*(|p.1|/|p.2|)^(ce^2)) ∧
      (∀ p ∈ D,
        |f p| ≤ C*r p*|p.1|^δ ∧
        |scalarForcing D r ce p| ≤ C*r p*(|p.1|/|p.2|)^(ce^2) ∧
        (p.1 < p.2 →
          partialU D (partialV D (weightedScalar r φ ce)) p =
            scalarForcing D r ce p/(2*Real.sqrt (r p)) +
            (Λ/4)*f p*Real.sqrt (r p)*Ω p - f p*partialU D r p*partialV D r p/(4*r p*Real.sqrt (r p)) ∧
          |partialU D (partialV D (weightedScalar r φ ce)) p| ≤
            C*(Real.sqrt (r p)*(|p.1|/|p.2|)^(ce^2)+|p.1|^δ/Real.sqrt (r p))) ∧
        |partialU D (weightedScalar r φ ce) p| ≤ C*Real.sqrt (r p)*|p.1|^δ ∧
        |partialV D (weightedScalar r φ ce) p| ≤
          C*Real.sqrt (r p)*(|p.1| *(|p.1|/|p.2|)^(ce^2)+|p.1|^δ) ∧
        |partialU D f p| ≤ C*|p.1|^δ ∧
        |partialV D f p| ≤ C*(|p.1| *(|p.1|/|p.2|)^(ce^2)+|p.1|^δ) ∧
        |partialV D (logLapseError Ω ce) p| ≤ C*|p.1|^δ*Real.sqrt (|p.1|/|p.2|) ∧
        |partialU D (logLapseError Ω ce) p| ≤ C*|p.1|^δ ∧
        |partialV D Ω p| ≤ C*(|p.1|/|p.2|)^(ce^2)/|p.2| ∧
        |partialU D Ω p| ≤ C*(|p.1|/|p.2|)^(ce^2)/|p.1| ∧
        |partialV D (partialV D r) p| ≤ C*r p*(|p.1|/|p.2|)^(ce^2+1) ∧
        |partialU D (partialU D r) p| ≤ C*|p.1| ∧
        |f p| ≤ ∫ t in p.1..p.2, |partialV D f (p.1,t)| ∧
        |partialV D (weightedScalar r φ ce) p| ≤ ∫ s in p.1..p.2,
          (2*radiusConstant Λ (ce^2)*Real.sqrt (r p)*(|p.1|/|p.2|)^(ce^2)+
            2*weightedConstant Λ (ce^2) K*|p.1|^δ*(p.2-s)^(-(1:ℝ)/2)) ∧
        |partialU D (weightedScalar r φ ce) p| ≤ ∫ t in p.1..p.2,
          (2*radiusConstant Λ (ce^2)*Real.sqrt (r p)*(|p.1|/|t|)^(ce^2)+
            2*weightedConstant Λ (ce^2) K*|p.1|^δ*(t-p.1)^(-(1:ℝ)/2)) ∧
        (|partialV D (logLapseError Ω ce) p| ≤ ∫ s in p.1..p.2, M (s,p.2) ∧
          |partialU D (logLapseError Ω ce) p| ≤ ∫ t in p.1..p.2, M (p.1,t) ∧
          |partialV D (partialV D r) p| ≤ (|Λ|/2)*∫ s in p.1..p.2,
            (|r (s,p.2)*partialV D Ω (s,p.2)|+|Ω (s,p.2)*partialV D r (s,p.2)|) ∧
          |partialU D (partialU D r) p| ≤ (|Λ|/2)*∫ t in p.1..p.2,
            (|r (p.1,t)*partialU D Ω (p.1,t)|+|Ω (p.1,t)*partialU D r (p.1,t)|))) ∧
      ((∀ p ∈ D,
        (1/4 ≤ partialV D r p ∧ partialV D r p ≤ 3/4 ∧
        1/4 ≤ -partialU D r p ∧ -partialU D r p ≤ 3/4 ∧
        (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 ∧
        2*r p/3 ≤ radius p ∧ radius p ≤ 2*r p) ∧
        |scalarForcing D r ce p| ≤ C*(r p)^2*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)) ∧
        energy D f p ≤ C*(r p)^5*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2))^2 ∧
        |f p| ≤ C*min ((r p)^3*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)))
        ((r p)^2*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2))*|p.2|) ∧
        |partialU D f p| ≤ C*min ((r p)^2*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)))
        (r p*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2))*|p.2|) ∧
        |partialV D f p| ≤ C*(r p)^2*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)) ∧
        |partialU D (partialV D f) p| ≤ C*r p*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2))) ∧
      (∀ p ∈ D,
        |partialU D φ p| ≤ C/|p.1| ∧
        |partialV D φ p| ≤ C*|p.1*p.2|^(-(1:ℝ)/2) ∧
        |partialV D (fun q => Real.log (Ω q)) p| ≤ C/|p.2| ∧
        |partialV D Ω p| ≤ C*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
        |partialV D (partialV D r) p| ≤ C*r p*(|p.1|/|p.2|)^(ce^2+1)) ∧
      (∀ p ∈ D,
        |partialV D (scalarForcing D r ce) p| ≤ C*r p*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
        |partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
        C*Real.sqrt (r p)*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
        |partialV D (partialV D f) p| ≤ C*r p*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
        |partialU D (partialV D (partialV D f)) p| ≤ C*|p.1|^(ce^2)*|p.2|^(-ce^2-1)) ∧
      (∀ p ∈ D,
        (∀ a b, p.1 ≤ a → a ≤ b → b ≤ p.2 →
        (∫ s in a..b, |partialU D (partialV D (logLapseError Ω ce)) (s,p.2)|) ≤
          ∫ s in p.1..p.2, (ribB15Majorant (ce^2) Λ C0 T T r) (s,p.2)) ∧
        (∫ s in p.1..p.2, (ribB15Majorant (ce^2) Λ C0 T T r) (s,p.2)) ≤ C*r p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2)) ∧
        |partialV D (logLapseError Ω ce) p| ≤ C*r p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2)) ∧
        |logLapseError Ω ce p| ≤ C*r p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2+1/2)) ∧
        |Ω p-lapse ce p| ≤ C*r p*(|p.1|^(2*ce^2+1/2)*|p.2|^(-2*ce^2+1/2)))) ∧
      (∀ p ∈ D,
        |partialV D (partialU D (partialV D (logLapseError Ω ce))) p| ≤ C*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
        (p.1 = p.2 → partialV D (partialV D (fun q => Real.log (Ω q))) p =
        |Λ|/2+partialV D (partialV D (fun q => Real.log (lapse ce q))) p) ∧
        |partialV D (partialV D (fun q => Real.log (Ω q))) p-
        partialV D (partialV D (fun q => Real.log (lapse ce q))) p+Λ/2| ≤ C*(|p.1|/|p.2|)^(ce^2+1) ∧
        |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ C/|p.2|^2 ∧
        |partialV D (partialV D Ω) p| ≤ C*|p.1|^(ce^2)*|p.2|^(-ce^2-2) ∧
        |partialV D (partialV D Ω) p-partialV D (partialV D (lapse ce)) p| ≤
      C*(|p.1|/|p.2|)^(2*ce^2+3/2) ∧
        |partialV D (partialV D (partialV D r)) p| ≤
      C*|p.1|^(ce^2+2)*|p.2|^(-ce^2-2) ∧
        |partialV D (partialV D (scalarForcing D r ce)) p| ≤
      C*|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) ∧
      ((∀ p ∈ D, p.1 < p.2 → |F p| ≤ C*(r p)^(-(1:ℝ)/2)*|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) ∧
      (∀ p ∈ D, |partialV D (partialV D (partialV D f)) p| ≤ C*|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) ∧
      (∀ p ∈ D, ∀ a b : ℝ, p.1 ≤ a → a ≤ b → b ≤ p.2 →
        IntervalIntegrable (fun s => F (s,p.2)) volume p.1 p.2 ∧
        (∫ s in a..b, |F (s,p.2)|) ≤ 8*C*Real.sqrt (r p)*|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) ∧
      (∀ p ∈ D, |partialV D (partialV D (partialU D (partialV D (logLapseError Ω ce)))) p| ≤
        C*|p.1|^(ce^2)*|p.2|^(-ce^2-2)) ∧
      (∀ p ∈ D, partialV D (partialV D (partialV D (logLapseError Ω ce))) p =
        -∫ s in p.1..p.2, partialV D (partialV D (partialU D (partialV D (logLapseError Ω ce)))) (s,p.2) ∧
        |partialV D (partialV D (partialV D (logLapseError Ω ce))) p| ≤
          C*|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) ∧
      (∀ t, (t,t) ∈ D → partialV D (partialV D (partialV D (logLapseError Ω ce))) (t,t) = 0) ∧
      (∀ p ∈ D, |partialV D (partialV D (partialV D (fun q => Real.log (Ω q)))) p-
        partialV D (partialV D (partialV D (fun q => Real.log (lapse ce q)))) p| ≤
          C*|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) ∧
      (∀ t, (t,t) ∈ D →
        partialU D (partialV D (logLapseError Ω ce)) (t,t) = Λ/2 ∧
        partialV D (partialU D (partialV D (logLapseError Ω ce))) (t,t) = 0)) ∧
      (∀ p ∈ D,
        |partialU D (partialV D (partialV D (fun q => Real.log (Ω q)))) p-
          partialU D (partialV D (partialV D (fun q => Real.log (lapse ce q)))) p| ≤
            C*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
        (p.1 < p.2 →
          |partialU D (partialV D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q)))) p| ≤
            C*(r p)^(-(1:ℝ)/2)*|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)))) := by
  obtain ⟨C0,hC0,C,hC,UR,hUR,hUR1,HR⟩ := Ria279.rr63aU hn hΛ
  obtain ⟨_,_,UG,hUG,_,HGeometry⟩ := rr63aU_inputs7 hn hΛ
  obtain ⟨_,_,_,_,UB,hUB,_,hUBCap,e4,he4,he416,HB⟩ := MiscBGB.u9Bg hn hΛ
  obtain ⟨e1,he1,_,_⟩ := rrP_regionWidths hn hΛ
  obtain ⟨e5,he5,_,_⟩ := rrP_commonCutoffPowers hn heta
  let U := min UR (min UG UB)
  let epsRR := min (1/(200*(n : ℝ)^2)) (min e4 (min e1 e5))
  have hU : 0 < U := lt_min hUR (lt_min hUG hUB)
  have hUR' : U ≤ UR := min_le_left _ _
  have hUG' : U ≤ UG := (min_le_right _ _).trans (min_le_left _ _)
  have hUB' : U ≤ UB := (min_le_right _ _).trans (min_le_right _ _)
  have heRR : 0 < epsRR := lt_min (by positivity) (lt_min he4 (lt_min he1 he5))
  have heRR4 : epsRR ≤ e4 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨C0,hC0,C,hC,U,hU,hUR'.trans hUR1,hUB'.trans hUBCap,e4,he4,epsRR,heRR,heRR4,
    min_le_left _ _,?_⟩
  intro CG A B T c hc uIn huIn hUIn eps heps hepsRR hInE G S E
  have heps4 : eps ≤ e4 := hepsRR.le.trans heRR4
  have heps16 : eps ≤ 1/16 := heps4.trans he416
  have hcc : c^2 = (b0c n)^2 := hc.trans (b0c_sq_eq n hn).symm
  have hEc : E = regionK ((b0c n)^2) ((4 : ℝ)^(zC (b0c n)-1)*|Λ|^(1/(b0c n)^2)) uIn := by
    simp only [E,zC,hcc]
  have hGc : G = regionIEps uIn (uEps eps) (b0c n) Λ eps := by
    simp only [G,regionIEps,vCurveEps,zEps,alphaEps,cEps,mul_pow,hcc]
  have hBG : G ⊆ E := by
    rw [hGc,hEc]
    exact HB.1 eps uIn heps heps4 (hUIn.trans hUB')
  obtain ⟨ΩB,rB,φB,hB,-,hBE⟩ :=
    HB.2 eps uIn heps.le heps16 huIn (hUIn.trans hUB') (b0c n) (Or.inl rfl)
  have hBEq := hBE rfl
  have hsign : c = b0c n ∨ c = -b0c n := by
    have hzero : (c-b0c n)*(c+b0c n) = 0 := by nlinarith only [hcc]
    exact (mul_eq_zero.mp hzero).imp (fun h => by linarith) (fun h => by linarith)
  have hBc : b0c n ≠ 0 := (b0Par_c_pos n hn).ne'
  refine ⟨⟨hBG,?_⟩,?_⟩
  · rw [hEc]
    rcases hsign with he | he
    · refine ⟨ΩB,rB,φB,hB.1,?_,hBEq.1,hBEq.2.1,?_⟩
      · rw [he]; exact hB.2.1
      · simpa only [he,div_self hBc,one_mul] using hBEq.2.2.1
    · refine ⟨ΩB,rB,fun p => -φB p,fun k hk => rr63a_negSolution (hB.1 k hk),
        ?_,hBEq.1,hBEq.2.1,?_⟩
      · rw [he]
        exact rr63a_negCenterData (hB.1 2 le_rfl).2.1 hB.2.1
      · intro p hp
        change -φB p = (c/b0c n)*bgSourceScalar hn hΛ uIn p
        rw [he,neg_div,div_self hBc,neg_one_mul,hBEq.2.2.1 hp]
  let ce := cEps c eps
  let K := curveCoeffEps c Λ eps
  have hpar : (ce^2,K) ∈ campaignParameters n Λ :=
    r63b3srcClipped_epsParameters8 hn hΛ hc heps.le heps16
  have hparams := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hpar
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hparams.1])
  have ha := uEps_neg heps
  have hP1 := riaBc_threshold_p1 hΛ hparams.1 hparams.2.1 hparams.2.2 huIn
    ((hUIn.trans hUG').trans (HGeometry ce K uIn hpar huIn (hUIn.trans hUG')).1)
  have hS := rr63a_belowSeam_uniqueDiff hΛ hce hInE ha hP1
  have hGD := r63b3srcClipped_epsRegion8 (uIn := uIn) (Λ := Λ) hce ha
  have hSD : S ⊆ regionK (ce^2) K uIn := fun _ hp => hGD hp.1
  obtain ⟨Ω,r,φ,hRef⟩ := HR ce K uIn hpar huIn (hUIn.trans hUR')
  have hs := hRef.1 2 le_rfl
  have hd := hRef.2.1
  refine ⟨Ω,r,φ,⟨hSD,fun k hk => Model2.isDoubleNullSolution_mono (hRef.1 k hk) hSD hS,
    R1fu287.hasCenterData_mono hs hd hSD hS,?_⟩,hRef⟩
  intro ΩE rE φE hsE hdE
  obtain ⟨heΩ,her,heφ⟩ := rr63a_actualIdentification hΛ hce ha hs hd hsE hdE
  have hEr := rr63a_partialAgreement inter_subset_left hSD hS
    (hsE.2.2.2.1.differentiableOn (by norm_num))
    (hs.2.2.2.1.differentiableOn (by norm_num)) her
  refine ⟨heΩ,her,heφ,hEr.1,hEr.2,?_⟩
  intro k hk
  refine ⟨?_,?_⟩
  · intro j hj
    have hle : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hj
    exact ⟨rr63a_jetAgreement inter_subset_left hSD hS hk.2.1 hs.2.1
      (hk.2.2.1.of_le hle) (hRef.2.2.1.of_le (by simp)) heΩ,
      rr63a_jetAgreement inter_subset_left hSD hS hk.2.1 hs.2.1
      (hk.2.2.2.2.1.of_le hle) (hRef.2.2.2.2.1.of_le (by simp)) heφ⟩
  · intro j hj
    have hle : (j : WithTop ℕ∞) ≤ ((k+1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj
    exact rr63a_jetAgreement inter_subset_left hSD hS hk.2.1 hs.2.1
      (hk.2.2.2.1.of_le hle) (hRef.2.2.2.1.of_le (by simp)) her

end CriticalCollapse.RrChainA
