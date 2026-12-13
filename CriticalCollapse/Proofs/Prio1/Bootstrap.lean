module

public import CriticalCollapse.Proofs.RiiOwnerB.BootstrapClosure

@[expose] public section

namespace CriticalCollapse.Prio1

open Set DoubleNull Riabc272 Riixi300 Riia291
open scoped ContDiff

/-- Graph node P:main-proposition-region-ii#bootstrap-closure-II
(arXiv v1 L.1738; RII-MAIN-GAPS §§6.4–6.5): the actual Region I centre-data
solution has a unique smooth global continuation, with every preliminary,
improved and half-bootstrap estimate at one parameter-only cutoff. The
source data constant A is standing and precedes that cutoff. The same
continuation and smoothness clauses discharge RII-BC and RII-SM. -/
theorem bootstrapClosureII (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ ΩI rI φI : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) ΩI rI φI →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) ΩI rI φI →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A ΩI rI φI →
      let RI := regionI c Λ uIn
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ D Ω r φ ∧ HasCenterData D (phiCenterLog c) Ω r φ ∧
        (EqOn Ω ΩI RI ∧ EqOn r rI RI ∧ EqOn φ φI RI) ∧
        HasCurveCData c Λ uIn RI A Ω r φ ∧
        (ContDiffOn ℝ ∞ Ω D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D) ∧
        (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 2 Λ D Ω' r' φ' → HasCenterData D (phiCenterLog c) Ω' r' φ' →
          EqOn Ω Ω' D ∧ EqOn r r' D ∧ EqOn φ φ' D) ∧
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
          partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
        let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
        let φa := phiA c Λ θC φC
        let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
      ∀ p ∈ regionII c Λ uIn,
        let W := (|p.2|^(c^2)*|p.1|^(-c^2)+|p.1|^(2:ℕ))⁻¹
        let T := 1+|p.1|^(c^2+2)*|p.2|^(-c^2)
        let P := |p.1|^(c^2)*|p.2|^(-c^2)
        let γ := Ω p / partialV D r p
        let I := ∫ v in vCurve c Λ p.1..p.2, Ω (p.1,v)*r (p.1,v)
        let R := regionIIRect n c Λ uIn p.1 (coordV n p.2)
        let E1 := (∫ V in coordV n (vCurve c Λ p.1)..coordV n p.2, partialV R ψ (p.1,V)^2) +
          regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1|⁻¹ * partialV R ψ q^2)
        let E2 := ∫ u in p.1..uCurve c Λ p.2, |u|^(c^2)*partialU R ψ (u,coordV n p.2)^2
        (C⁻¹*W ≤ γ ∧ γ ≤ C*W) ∧
        (C⁻¹*T ≤ partialV D r p ∧ partialV D r p ≤ C*T) ∧
        (Ω p = γ*partialV D r p ∧ C⁻¹*P ≤ Ω p ∧ Ω p ≤ C*P) ∧
        |r p+p.1/2| ≤ C*|p.1|^(c^2+2) ∧
        |partialU D r p+1/2| ≤ A*|p.1|^(2:ℕ)+|Λ|/2*I ∧
        A*|p.1|^(2:ℕ)+|Λ|/2*I ≤ C*|p.1|^(2:ℕ) ∧
        (∃ e : ℝ, |e| ≤ C*|p.1|^(2-alphaC c) ∧
          γ = ((4:ℝ)^(2*c^2-1/2)*|p.2|^(c^2)*|p.1|^(-c^2) +
            |Λ|/(4*(c^2+2))*|p.1|^(2:ℕ))⁻¹*(1+e)) ∧
        (∃ e : ℝ, |e| ≤ C*|p.1|^(2-alphaC c) ∧ γ = gammaA c Λ p*(1+e)) ∧
        (∃ e : ℝ, |e| ≤ C*|p.1|^(2-alphaC c) ∧ partialV D r p = dvRA c Λ p*(1+e)) ∧
        E1 ≤ (1/2)*|p.1|^(delta1 n) ∧
        (∀ V ∈ Icc (coordV n (vCurve c Λ p.1)) (coordV n p.2),
          (∫ u in p.1..uCurve c Λ (-|V|^(2*n)), |u|^(c^2)*partialU R ψ (u,V)^2) ≤
            (1/2)*|p.1|^(delta2 n)) ∧
        |γ-gammaA c Λ p| ≤ (1/2)*|p.1|^((2-alphaC c)/2)*W ∧
        |partialV D r p-dvRA c Λ p| ≤ (1/2)*|p.1|^((2-alphaC c)/2)*T ∧
        E1 ≤ C*|p.1|^(2+(4*(n:ℝ)-1)/(4*(n:ℝ)^2)) ∧
        E2 ≤ C*|p.1|^((5*(n:ℝ)-1)/(2*(n:ℝ)^2)) := by
  exact RiiOwnerB.bootstrapClosureII_of_regionIData n hn Λ hΛ A hA

end CriticalCollapse.Prio1
