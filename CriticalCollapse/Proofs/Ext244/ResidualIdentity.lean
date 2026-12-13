module

public import CriticalCollapse.Proofs.Ext244.ResidualExplicit
public import CriticalCollapse.Proofs.Cm232.ScalarMain

@[expose] public section
namespace CriticalCollapse.Ext244
open Set Cm232

/-- Graph node P:renormalized-phi-lemma#residual-bound (source L2014–2015,
L2026–2039): the actual residual obeys the three-term source estimate,
using the landed scalar-only commuted identity. Characteristic log-radius
bounds are kept explicit here and derived from radius jets by the root.
No auxiliary logarithmic estimate is assumed. -/
theorem renormalizedPhiLemma_residualBound_of_characteristicLogBounds (k : ℕ) (hk : 2 ≤ k) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀
    {a b T S : ℝ} {i : ℕ} (_hab : a < b) (_hT : 0 < T) (_hS : 0 < S)
    {r φ ra φa : ℝ × ℝ → ℝ}
    (_hbgR : ContDiffOn ℝ (k+1 : ℕ) r (Icc a b ×ˢ Icc (-S) 0))
    (_hbgPhi : ContDiffOn ℝ k φ (Icc a b ×ˢ Icc (-S) 0))
    (_hbgWave : ∀ p ∈ Icc a b ×ˢ Icc (-S) 0,
      2*r p*partialU (Icc a b ×ˢ Icc (-S) 0)
        (partialV (Icc a b ×ˢ Icc (-S) 0) φ) p =
      -(partialU (Icc a b ×ˢ Icc (-S) 0) r p*partialV (Icc a b ×ˢ Icc (-S) 0) φ p) -
        partialV (Icc a b ×ˢ Icc (-S) 0) r p*partialU (Icc a b ×ˢ Icc (-S) 0) φ p)
    (_hrbg : ∀ p ∈ Icc a b ×ˢ Icc (-S) 0, 0 < r p)
    {D : Set (ℝ × ℝ)} (_hrel : ∃ O, IsOpen O ∧ D = O ∩ (Icc a b ×ˢ Icc 0 T))
    (_haR : ContDiffOn ℝ (k+1 : ℕ) ra D) (_haPhi : ContDiffOn ℝ k φa D)
    (_haWave : ∀ p ∈ D, 2*ra p*partialU D (partialV D φa) p =
      -(partialU D ra p*partialV D φa p) - partialV D ra p*partialU D φa p)
    (_hra : ∀ p ∈ D, 0 < ra p) (_hi : i+1 ≤ k) {p : ℝ × ℝ} (_hp : p ∈ D),
    let I := Icc a b
    let E := I ×ˢ Icc (-S) 0
    let F := {u : ℝ | (u,p.2) ∈ D}
    let P := fun n => ((partialV E)^[n] φ) (p.1,0)
    let Q := fun n => mixedV I E n φ (p.1,0)
    let U := fun n => partialU E ((partialV E)^[n] (fun q => Real.log (r q))) (p.1,0)
    let V := fun n => ((partialV E)^[n] (fun q => Real.log (r q))) (p.1,0)
    let UA := fun n => partialU D ((partialV D)^[n] (fun q => Real.log (ra q))) p
    let VA := fun n => ((partialV D)^[n] (fun q => Real.log (ra q))) p
    ∀ w : ℝ, 0 < w →
    0 < |p.1| → |p.1| ≤ 1 → p.2 ≤ 1 →
    (∀ n : ℕ, 1 ≤ n → n ≤ k → |P n| ≤ C*|p.1|^((n:ℝ)*w)) →
    (∀ n ≤ k, |Q n| ≤ C*|p.1|^((n:ℝ)*w-1)) →
    (∀ n ≤ k-1, |U n| ≤ C*|p.1|^((n:ℝ)*w-1)) →
    (∀ n : ℕ, 1 ≤ n → n ≤ k → |V n| ≤ C*|p.1|^((n:ℝ)*w)) →
    |renormalizedForcing F D ra (Ren227.renormalizedScalarField k E φ φa) i p| ≤
      K*(p.2*|p.1|^(((i:ℝ)+2)*w-1) +
        (∑ l ∈ Finset.range (i+1), |p.1|^(((i-l:ℕ):ℝ)*w-1)*|V (l+1)-VA (l+1)|) +
        ∑ l ∈ Finset.range (i+1), |p.1|^(((i+1-l:ℕ):ℝ)*w)*|U l-UA l|) := by
  obtain ⟨K,hK,hbound⟩ := renormalizedPhiLemma_explicitResidualBound k C hC
  refine ⟨K,hK,?_⟩
  intro a b T S i hab hT hS r φ ra φa hbgR hbgPhi hbgWave hrbg D hrel
    haR haPhi haWave hra hi p hp
  dsimp only
  intro w hw hx hx1 hV1 hP hQ hU hV
  have hdom : p ∈ Icc a b ×ˢ Icc 0 T := by
    obtain ⟨O,_,hDO⟩ := hrel
    rw [hDO] at hp
    exact hp.2
  let I := Icc a b
  let E := I ×ˢ Icc (-S) 0
  let P := fun n => ((partialV E)^[n] φ) (p.1,0)
  let Q := fun n => mixedV I E n φ (p.1,0)
  let U := fun n => partialU E ((partialV E)^[n] (fun q => Real.log (r q))) (p.1,0)
  let L := fun n => ((partialV E)^[n] (fun q => Real.log (r q))) (p.1,0)
  let UA := fun n => partialU D ((partialV D)^[n] (fun q => Real.log (ra q))) p
  let VA := fun n => ((partialV D)^[n] (fun q => Real.log (ra q))) p
  have hformula := ScalarOnly.renormalizedPhiLemma_commutedEquationIdentity_onDomain hk hab hT hS
    hbgR hbgPhi hbgWave hrbg hrel haR haPhi haWave hra hi hp
  have hnumeric := hbound i (by omega) |p.1| p.2 w hx hx1 hdom.2.1 hV1 hw
    P Q U L UA VA hP hQ hU hV
  exact (congrArg abs hformula).le.trans hnumeric

end CriticalCollapse.Ext244
