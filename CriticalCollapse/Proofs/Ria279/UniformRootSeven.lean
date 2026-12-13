module

public import CriticalCollapse.Proofs.Ria279.UniformEstimatesSeven
public import CriticalCollapse.Proofs.Ria279.UniformExistenceSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull GarfExact Ri211 Riabc272 Rij276
open scoped ContDiff

/-- Graph node RR-63A-U (RR-63A-CLOSE L48–57,L103–142):
the full uniform Region I proposition on the compact parameter box.
One coefficient and one positive cutoff are fixed from n and |Lambda|
before c,K,uIn or the unique centre-data solution. Every displayed
pointwise estimate, C2PHI/RIB bound, source/null majorant and subinterval
bulk estimate is stated directly; all derivatives are within the domain. -/
theorem rr63aU {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C0 ≥ 3, ∃ C > 0, ∃ U > 0, U ≤ 1 ∧
      let CG := 7*C0+8*|Λ| *C0^2
      let A := 4*CG+16*C0
      let B := 4*CG+2*A
      let T := 1+32*C0+4*A+A+B+(4*C0+(3/2)*A)
      ∀ c K uIn : ℝ, (c^2,K) ∈ campaignParameters n Λ → uIn < 0 → |uIn| ≤ U →
      ∃ Ω r φ : ℝ × ℝ → ℝ,
      let D := regionK (c^2) K uIn
      let f := fun q => φ q-phi c q
      let δ := (1-c^2)*(3+2*c^2)/2
      let β := (2-c^2*(c^2+1))/2
      let γ := fun p => Ω p/partialV D r p
      let M := fun q => |partialU D φ q*partialV D f q|+|partialV D (phi c) q*partialU D f q|+(|Λ|/2)*Ω q
      let G := partialV D (partialV D (partialU D (partialV D (fun q => Real.sqrt (r q)*f q))))
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D Ω r φ) ∧
      HasCenterData D (phiCenterLog c) Ω r φ ∧
      ContDiffOn ℝ ∞ Ω D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D ∧
      (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ D Ω' r' φ' → HasCenterData D (phiCenterLog c) Ω' r' φ' →
          EqOn Ω Ω' D ∧ EqOn r r' D ∧ EqOn φ φ' D) ∧
      (∀ p ∈ D,
        |γ p-gamma c p| ≤ C*(|p.1|^β*|gamma c p|) ∧
        C⁻¹*|gamma c p| ≤ |γ p| ∧ |γ p| ≤ C*|gamma c p| ∧
        |r p-radius p| ≤ C*(|p.1|^β*|p.2-p.1|) ∧
        C⁻¹*(|p.1|-|p.2|) ≤ r p ∧ r p ≤ C*(|p.1|-|p.2|) ∧
        |partialV D r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2) ∧
        |partialV D r p-1/2| ≤ C*|p.1|^(2-c^2*(c^2+1)) ∧
        |partialU D r p+1/2| ≤ C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|) ∧
        |r p-radius p| ≤ C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|) ∧
        energy D f p ≤ C*(r p*|p.1|^(2*((1-c^2)*(3+2*c^2)/2))) ∧
        |Real.log (γ p)-Real.log (gamma c p)| ≤ C*|p.1|^(2-c^2*(c^2+1)) ∧
        C⁻¹*(|p.1|/|p.2|)^(c^2) ≤ Ω p ∧ Ω p ≤ C*(|p.1|/|p.2|)^(c^2) ∧
        C⁻¹*(|p.1|/|p.2|)^(c^2) ≤ γ p ∧ γ p ≤ C*(|p.1|/|p.2|)^(c^2)) ∧
      (∀ p ∈ D,
        |f p| ≤ C*r p*|p.1|^δ ∧
        |scalarForcing D r c p| ≤ C*r p*(|p.1|/|p.2|)^(c^2) ∧
        (p.1 < p.2 →
          partialU D (partialV D (weightedScalar r φ c)) p =
            scalarForcing D r c p/(2*Real.sqrt (r p)) +
            (Λ/4)*f p*Real.sqrt (r p)*Ω p - f p*partialU D r p*partialV D r p/(4*r p*Real.sqrt (r p)) ∧
          |partialU D (partialV D (weightedScalar r φ c)) p| ≤
            C*(Real.sqrt (r p)*(|p.1|/|p.2|)^(c^2)+|p.1|^δ/Real.sqrt (r p))) ∧
        |partialU D (weightedScalar r φ c) p| ≤ C*Real.sqrt (r p)*|p.1|^δ ∧
        |partialV D (weightedScalar r φ c) p| ≤
          C*Real.sqrt (r p)*(|p.1| *(|p.1|/|p.2|)^(c^2)+|p.1|^δ) ∧
        |partialU D f p| ≤ C*|p.1|^δ ∧
        |partialV D f p| ≤ C*(|p.1| *(|p.1|/|p.2|)^(c^2)+|p.1|^δ) ∧
        |partialV D (logLapseError Ω c) p| ≤ C*|p.1|^δ*Real.sqrt (|p.1|/|p.2|) ∧
        |partialU D (logLapseError Ω c) p| ≤ C*|p.1|^δ ∧
        |partialV D Ω p| ≤ C*(|p.1|/|p.2|)^(c^2)/|p.2| ∧
        |partialU D Ω p| ≤ C*(|p.1|/|p.2|)^(c^2)/|p.1| ∧
        |partialV D (partialV D r) p| ≤ C*r p*(|p.1|/|p.2|)^(c^2+1) ∧
        |partialU D (partialU D r) p| ≤ C*|p.1| ∧
        |f p| ≤ ∫ t in p.1..p.2, |partialV D f (p.1,t)| ∧
        |partialV D (weightedScalar r φ c) p| ≤ ∫ s in p.1..p.2,
          (2*radiusConstant Λ (c^2)*Real.sqrt (r p)*(|p.1|/|p.2|)^(c^2)+
            2*weightedConstant Λ (c^2) K*|p.1|^δ*(p.2-s)^(-(1:ℝ)/2)) ∧
        |partialU D (weightedScalar r φ c) p| ≤ ∫ t in p.1..p.2,
          (2*radiusConstant Λ (c^2)*Real.sqrt (r p)*(|p.1|/|t|)^(c^2)+
            2*weightedConstant Λ (c^2) K*|p.1|^δ*(t-p.1)^(-(1:ℝ)/2)) ∧
        (|partialV D (logLapseError Ω c) p| ≤ ∫ s in p.1..p.2, M (s,p.2) ∧
          |partialU D (logLapseError Ω c) p| ≤ ∫ t in p.1..p.2, M (p.1,t) ∧
          |partialV D (partialV D r) p| ≤ (|Λ|/2)*∫ s in p.1..p.2,
            (|r (s,p.2)*partialV D Ω (s,p.2)|+|Ω (s,p.2)*partialV D r (s,p.2)|) ∧
          |partialU D (partialU D r) p| ≤ (|Λ|/2)*∫ t in p.1..p.2,
            (|r (p.1,t)*partialU D Ω (p.1,t)|+|Ω (p.1,t)*partialU D r (p.1,t)|))) ∧
      ((∀ p ∈ D,
        (1/4 ≤ partialV D r p ∧ partialV D r p ≤ 3/4 ∧
        1/4 ≤ -partialU D r p ∧ -partialU D r p ≤ 3/4 ∧
        (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 ∧
        2*r p/3 ≤ radius p ∧ radius p ≤ 2*r p) ∧
        |scalarForcing D r c p| ≤ C*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
        energy D f p ≤ C*(r p)^5*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))^2 ∧
        |f p| ≤ C*min ((r p)^3*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
        |partialU D f p| ≤ C*min ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        (r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
        |partialV D f p| ≤ C*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
        |partialU D (partialV D f) p| ≤ C*r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))) ∧
      (∀ p ∈ D,
        |partialU D φ p| ≤ C/|p.1| ∧
        |partialV D φ p| ≤ C*|p.1*p.2|^(-(1:ℝ)/2) ∧
        |partialV D (fun q => Real.log (Ω q)) p| ≤ C/|p.2| ∧
        |partialV D Ω p| ≤ C*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        |partialV D (partialV D r) p| ≤ C*r p*(|p.1|/|p.2|)^(c^2+1)) ∧
      (∀ p ∈ D,
        |partialV D (scalarForcing D r c) p| ≤ C*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        |partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
        C*Real.sqrt (r p)*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        |partialV D (partialV D f) p| ≤ C*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        |partialU D (partialV D (partialV D f)) p| ≤ C*|p.1|^(c^2)*|p.2|^(-c^2-1)) ∧
      (∀ p ∈ D,
        (∀ a b, p.1 ≤ a → a ≤ b → b ≤ p.2 →
        (∫ s in a..b, |partialU D (partialV D (logLapseError Ω c)) (s,p.2)|) ≤
          ∫ s in p.1..p.2, (ribB15Majorant (c^2) Λ C0 T T r) (s,p.2)) ∧
        (∫ s in p.1..p.2, (ribB15Majorant (c^2) Λ C0 T T r) (s,p.2)) ≤ C*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) ∧
        |partialV D (logLapseError Ω c) p| ≤ C*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) ∧
        |logLapseError Ω c p| ≤ C*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2+1/2)) ∧
        |Ω p-lapse c p| ≤ C*r p*(|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2)))) ∧
      (∀ p ∈ D,
        |partialV D (partialU D (partialV D (logLapseError Ω c))) p| ≤ C*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        (p.1 = p.2 → partialV D (partialV D (fun q => Real.log (Ω q))) p =
        |Λ|/2+partialV D (partialV D (fun q => Real.log (lapse c q))) p) ∧
        |partialV D (partialV D (fun q => Real.log (Ω q))) p-
        partialV D (partialV D (fun q => Real.log (lapse c q))) p+Λ/2| ≤ C*(|p.1|/|p.2|)^(c^2+1) ∧
        |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ C/|p.2|^2 ∧
        |partialV D (partialV D Ω) p| ≤ C*|p.1|^(c^2)*|p.2|^(-c^2-2) ∧
        |partialV D (partialV D Ω) p-partialV D (partialV D (lapse c)) p| ≤
      C*(|p.1|/|p.2|)^(2*c^2+3/2) ∧
        |partialV D (partialV D (partialV D r)) p| ≤
      C*|p.1|^(c^2+2)*|p.2|^(-c^2-2) ∧
        |partialV D (partialV D (scalarForcing D r c)) p| ≤
      C*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      ((∀ p ∈ D, p.1 < p.2 → |G p| ≤ C*(r p)^(-(1:ℝ)/2)*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ p ∈ D, |partialV D (partialV D (partialV D f)) p| ≤ C*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ p ∈ D, ∀ a b : ℝ, p.1 ≤ a → a ≤ b → b ≤ p.2 →
        IntervalIntegrable (fun s => G (s,p.2)) volume p.1 p.2 ∧
        (∫ s in a..b, |G (s,p.2)|) ≤ 8*C*Real.sqrt (r p)*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ p ∈ D, |partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) p| ≤
        C*|p.1|^(c^2)*|p.2|^(-c^2-2)) ∧
      (∀ p ∈ D, partialV D (partialV D (partialV D (logLapseError Ω c))) p =
        -∫ s in p.1..p.2, partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) (s,p.2) ∧
        |partialV D (partialV D (partialV D (logLapseError Ω c))) p| ≤
          C*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ t, (t,t) ∈ D → partialV D (partialV D (partialV D (logLapseError Ω c))) (t,t) = 0) ∧
      (∀ p ∈ D, |partialV D (partialV D (partialV D (fun q => Real.log (Ω q)))) p-
        partialV D (partialV D (partialV D (fun q => Real.log (lapse c q)))) p| ≤
          C*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ t, (t,t) ∈ D →
        partialU D (partialV D (logLapseError Ω c)) (t,t) = Λ/2 ∧
        partialV D (partialU D (partialV D (logLapseError Ω c))) (t,t) = 0)) ∧
      (∀ p ∈ D,
        |partialU D (partialV D (partialV D (fun q => Real.log (Ω q)))) p-
          partialU D (partialV D (partialV D (fun q => Real.log (lapse c q)))) p| ≤
            C*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        (p.1 < p.2 →
          |partialU D (partialV D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q)))) p| ≤
            C*(r p)^(-(1:ℝ)/2)*|p.1|^(c^2+1)*|p.2|^(-c^2-2))) := by
  obtain ⟨C0,hC0,C,hC,US,hUS,hUS1,HS⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨UE,hUE,_hUE1,HE⟩ := rr63aU_existence7 hn hΛ
  let U := min US UE
  have hU : 0 < U := lt_min hUS hUE
  refine ⟨C0,hC0,C,hC,U,hU,(min_le_left _ _).trans hUS1,?_⟩
  intro CG A B T c K uIn hparam huIn huCut
  have huS : |uIn| ≤ US := huCut.trans (min_le_left _ _)
  have huE : |uIn| ≤ UE := huCut.trans (min_le_right _ _)
  obtain ⟨Ω,r,φ,hs,hdata,hΩ,hr,hφ,huniq⟩ := HE c K uIn hparam huIn huE
  refine ⟨Ω,r,φ,hs,hdata,hΩ,hr,hφ,huniq,?_⟩
  exact HS c K uIn hparam huIn huS Ω r φ (hs 2 le_rfl) hdata

end CriticalCollapse.Ria279
