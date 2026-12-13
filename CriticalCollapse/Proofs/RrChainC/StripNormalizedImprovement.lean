module

public import CriticalCollapse.Proofs.RrChainC.StripTestSetBootstrapClosure
public import CriticalCollapse.Proofs.RrChainC.StripBootstrapFunctionals

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.3–2.10, analytic BS2):
choose the zeroth-order coefficient first, then the M-independent A4
coefficient and a common bootstrap constant, and finally one cone cutoff.
All four bootstrap inequalities improve on every available backward-past
test set inside the ambient solution domain. Zeroth-order bounds and the radius lower bound are
proved internally from the two logarithmic bootstrap errors and incoming
radius data. The conclusion uses the literal four normalized GT-CONT functionals,
with one-half improvement and the positive radius/lapse bounds needed by BS3.
No unique derivatives or solution are assumed on the test set.
Full source-data and chart suppliers and the mixed existence
application are still required for the graph node. -/
theorem strip2B_normalizedBootstrapImprovement {n : ℕ} (hn : 4 ≤ n)
    {eta Λ K A B C0 CI CO : ℝ}
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (hΛ : Λ ≤ 0)
    (hK : 1 ≤ K) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hC0 : 0 ≤ C0) (hCI : 0 ≤ CI) (hCO : 0 ≤ CO) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let q := (n : ℝ)-1
    let rho := (6*x-x^2)/4
    let z := rho-eta
    let d1 := 2+x/2-x^2/8-2*eta
    let d2 := (5*x-x^2)/4-2*eta
    ∃ C ≥ (1 : ℝ), ∃ M > 0, ∃ U0 > 0, U0 ≤ 1 ∧
      ∀ {T uIn W b : ℝ}, 0 < T → -U0 ≤ uIn → 0 < W → W ≤ 1 → 0 ≤ b →
      W ≤ K*T^rho → W^(2*q+2) ≤ B*T^(a+2) →
      ∀ {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {gEnd rVEnd : ℝ → ℝ},
        let ψ := stripPsi (-T) (-W) φ
        let gamma := fun p => Ω p/partialV D r p
        let ga := stripGammaA Λ b (-T) gEnd
        let va := stripDvRA Λ b (-T) gEnd rVEnd
        let e := fun p => Real.log (gamma p/ga p)
        let Q := stripBootstrapFunctionals D (-T) (-W) Λ a b d1 d2 z M Ω r φ gEnd rVEnd
        IsDoubleNullSolution 2 Λ D Ω r φ → S ⊆ D → S ⊆ strip2 uIn (-T) (-W) →
        (∀ p ∈ S, Icc p.1 (-T) ×ˢ Icc (-W) p.2 ⊆ S) →
        ContDiffOn ℝ 1 ψ D →
        S ⊆ closure (interior D) →
        (∀ p ∈ S, 0 < partialV D r p) →
        (∀ v ∈ Icc (-W) 0, 0 < gEnd v ∧ 0 < rVEnd v) →
        (∀ v, (-T,v) ∈ S → gamma (-T,v) = gEnd v ∧ partialV D r (-T,v) = rVEnd v) →
        (∀ s, (s,-W) ∈ S → |partialU D φ (s,-W)| ≤ CI*|s|^(-1 : ℝ)) →
        (∀ v, (-T,v) ∈ S → |partialV D φ (-T,v)| ≤ CO*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ)))) →
        (∀ p ∈ S,
          (|p.1|^(a+2)+|p.2|^(2*q+1))/A ≤ va p ∧ va p ≤ A*(|p.1|^(a+2)+|p.2|^(2*q+1)) ∧
          |p.1|^a/(A*(|p.1|^(a+2)+|p.2|^(2*q+1))) ≤ ga p ∧
          ga p ≤ A*|p.1|^a/(|p.1|^(a+2)+|p.2|^(2*q+1))) →
        (∀ s, (s,-W) ∈ S → |r (s,-W)-|s|/2| ≤ A*|s|^(a+2) ∧
          |partialU D r (s,-W)+1/2| ≤ A*|s|^2) →
        (∀ s, (s,-W) ∈ S → |e (s,-W)| ≤ C0*|s|^rho) →
        (∀ p ∈ S, ∀ i, Q i p ≤ 1) →
        ∀ p ∈ S, (∀ i, Q i p ≤ 1/2) ∧ |p.1|/4 ≤ r p ∧ |Ω p| ≤ C*|p.1|^a := by
  intro x a q rho z d1 d2
  obtain ⟨C,hC,M,hM,U0,hU0,hU01,H⟩ := strip2B_testSetBootstrapClosure hn heta heta1 hΛ
    hK hA hB hC0 hCI hCO
  refine ⟨C,hC,M,hM,U0,hU0,hU01,?_⟩
  intro T uIn W b hT huIn hW hW1 hb hwidth hWP D S Ω r φ gEnd rVEnd ψ gamma ga va e Q
    hsol hSD hS hpast hψ hcl hrV hGp hdata hN hOut happrox hdatum hEdatum hbootQ
  let f := partialU D ψ
  let g := partialV D ψ
  let ev := fun p => Real.log (partialV D r p/va p)
  have hneg (p : ℝ × ℝ) (hp : p ∈ S) : p.1 < 0 :=
    (hS hp).2.1.trans_lt (neg_neg_of_pos hT)
  have hboot (p : ℝ × ℝ) (hp : p ∈ S) :
      ((∫ t in -W..p.2, g (p.1,t)^2) +
        (∫ s in p.1..-T, ∫ t in -W..p.2, |s|⁻¹ * g (s,t)^2) ≤ M*|p.1|^d1) ∧
      ((∫ s in p.1..-T, |s|^a*f (s,p.2)^2) ≤ M*|p.1|^d2) ∧
      |e p| ≤ M*|p.1|^z ∧ |ev p| ≤ M*|p.1|^z := by
    have h := (strip2B_functionals_iff (t := 1) hM (hneg p hp)).mp (hbootQ p hp)
    simpa only [one_mul] using h
  have h := H hT huIn hW hW1 hb hwidth hWP hsol hSD hS hpast hψ hcl hrV
    hGp hdata hN hOut happrox hdatum hEdatum hboot
  intro p hp
  obtain ⟨h1,h2,h3,h4,hr,hΩ⟩ := h p hp
  refine ⟨(strip2B_functionals_iff (t := 1/2) hM (hneg p hp)).mpr ?_,hr,hΩ⟩
  simpa only [one_div_mul_eq_div] using And.intro h1 (And.intro h2 (And.intro h3 h4))

end CriticalCollapse.RrChainC
