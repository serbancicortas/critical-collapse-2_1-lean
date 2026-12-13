module

public import CriticalCollapse.Proofs.RrChainC.StripPastScalarRegularity
public import CriticalCollapse.Proofs.RrChainC.StripScalarPastRestriction

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.5–2.8, 2.10): the two
scalar bootstrap bounds improve simultaneously at every point of a
backward-past test set inside the ambient source domain. All partials and scalar regularity belong to the ambient domain;
no unique derivatives or solution on the test set are required. H2 supplies each slice on the local
rectangle, and the nonnegative boundary energy in H1 supplies its
dissipation bound. The constants and cone cutoff are uniform in S. -/
theorem strip2B_scalarBootstrapTestSet {n : ℕ} (hn : 4 ≤ n)
    {eta Λ K C CI CO M1 M2 : ℝ}
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (hK : 1 ≤ K) (hC : 0 ≤ C) (hCI : 0 ≤ CI) (hCO : 0 ≤ CO)
    (hM1 : 0 < M1) (hM2 : 0 < M2) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let q := (n : ℝ)-1
    let rho := (6*x-x^2)/4
    let d1 := 2+x/2-x^2/8-2*eta
    let d2 := (5*x-x^2)/4-2*eta
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ {T uIn W : ℝ}, 0 < T → -U0 ≤ uIn → 0 < W → W ≤ K*T^rho →
      ∀ {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
        let ψ := stripPsi (-T) (-W) φ
        let f := partialU D ψ
        let g := partialV D ψ
        IsDoubleNullSolution 2 Λ D Ω r φ →
        S ⊆ D → S ⊆ strip2 uIn (-T) (-W) →
        (∀ p ∈ S, Icc p.1 (-T) ×ˢ Icc (-W) p.2 ⊆ S) →
        ContDiffOn ℝ 1 ψ D →
        (∀ s, (s,-W) ∈ S → |partialU D φ (s,-W)| ≤ CI*|s|^(-1 : ℝ)) →
        (∀ v, (-T,v) ∈ S → |partialV D φ (-T,v)| ≤ CO*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ)))) →
        (∀ p ∈ S, |p.1|/4 ≤ r p ∧ |r p-|p.1|/2| ≤ C*|p.1|^(a+2) ∧
          |partialU D r p+1/2| ≤ C*|p.1|^(a+1) ∧
          |partialV D r p| ≤ C*(|p.1|^(a+2)+|p.2|^(2*q+1))) →
        (∀ p ∈ S,
          ((∫ t in -W..p.2, g (p.1,t)^2) +
            (∫ s in p.1..-T, ∫ t in -W..p.2, |s|⁻¹ * g (s,t)^2) ≤ M1*|p.1|^d1) ∧
          ((∫ s in p.1..-T, |s|^a*f (s,p.2)^2) ≤ M2*|p.1|^d2)) →
        ∀ p ∈ S,
          ((∫ t in -W..p.2, g (p.1,t)^2) +
            (∫ s in p.1..-T, ∫ t in -W..p.2, |s|⁻¹ * g (s,t)^2) ≤ (M1/2)*|p.1|^d1) ∧
          ((∫ s in p.1..-T, |s|^a*f (s,p.2)^2) ≤ (M2/2)*|p.1|^d2) := by
  intro x a q rho d1 d2
  obtain ⟨U0,hU0,hU01,H⟩ := strip2B_scalarPastRestriction (Λ := Λ) hn heta heta1
    hK hC hCI hCO hM1.le hM2.le (show 0 < M1/2 by positivity) (show 0 < M2/2 by positivity)
  refine ⟨U0,hU0,hU01,?_⟩
  intro T uIn W hT huIn hW hwidth D S Ω r φ ψ f g hsol hSD hS hpast hψ hN hOut hgeo hboot p hp
  have ht := neg_neg_of_pos hT
  obtain ⟨hpu,hpT,hpV⟩ := hS hp
  have hneg := hpT.trans_lt ht
  have hu : T ≤ -p.1 := by simpa only [neg_neg] using neg_le_neg hpT
  have hU : -p.1 ≤ U0 := by linarith
  have hN' (s : ℝ) (hs : s ∈ Icc p.1 (-T)) : (s,-W) ∈ S :=
    hpast p hp ⟨hs,⟨le_rfl,hpV.1⟩⟩
  have hOut' (v : ℝ) (hv : v ∈ Icc (-W) p.2) : (-T,v) ∈ S :=
    hpast p hp ⟨⟨hpT,le_rfl⟩,hv⟩
  have hA (t : ℝ) (ht : t ∈ Icc (-W) p.2) :
      (∫ s in p.1..-T, |s|^a*f (s,t)^2) ≤ M2*|p.1|^d2 :=
    (hboot (p.1,t) (hpast p hp ⟨⟨le_rfl,hpT⟩,ht⟩)).2
  have hD : (∫ s in p.1..-T, ∫ t in -W..p.2, |s|⁻¹ * g (s,t)^2) ≤ M1*|p.1|^d1 :=
    (le_add_of_nonneg_left (intervalIntegral.integral_nonneg hpV.1
      (fun t _ => sq_nonneg (g (p.1,t))))).trans (hboot p hp).1
  have h := H (U := -p.1) hT hu hU hW hpV hwidth (D := D) hsol
    (by
      intro q hq
      exact hSD (hpast p hp (by simpa only [neg_neg] using hq))) hψ
    (by simpa only [neg_neg,abs_of_neg hneg] using hA)
    (by simpa only [neg_neg,abs_of_neg hneg] using hD)
    (by simpa only [neg_neg] using fun s hs => hN s (hN' s hs))
    (fun t ht => hOut t (hOut' t ht))
    (by simpa only [neg_neg] using fun q hq => hgeo q (hpast p hp hq))
  simpa only [neg_neg,abs_of_neg hneg] using h

end CriticalCollapse.RrChainC
