module

public import CriticalCollapse.Proofs.Fb241.Identity
public import CriticalCollapse.Proofs.Fb241.Explicit
public import CriticalCollapse.Proofs.Cm232.ScalarMain

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Fb241 Set Cm232

/-- Endpoint refinement for graph node P52G-FB (P52-GAPS L79–99; source L2026–2031,
L2069–2072): the actual commuted residual satisfies FB from the source
scalar bounds and LR1–LR2. The seven-term identity is discharged by the
read-only corrected ScalarOnly export; no residual estimate is assumed.
The coefficient is fixed before domains, points, and bootstrap exponents.
All regularity and derivatives remain within the source domains. This is
conditional on P52G-LR, whose literal conclusions are the final six inputs. -/
theorem forcing_of_lr_at_endpoint (k : ℕ) (hk : 2 ≤ k) (C : ℝ) (hC : 1 ≤ C) :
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
    ∀ w δ : ℝ, 0 < w → δ ≤ w →
    0 < |p.1| → |p.1| ≤ 1 → p.2 ≤ 1 →
    (∀ n : ℕ, 1 ≤ n → n ≤ k → |P n| ≤ C*|p.1|^((n:ℝ)*w)) →
    (∀ n ≤ k, |Q n| ≤ C*|p.1|^((n:ℝ)*w-1)) →
    (∀ n ≤ k-1, |U n| ≤ C*|p.1|^((n:ℝ)*w-1)) →
    (∀ n : ℕ, 1 ≤ n → n ≤ k → |V n| ≤ C*|p.1|^((n:ℝ)*w)) →
    (∀ n ≤ k-1, |UA n| ≤ C*|p.1|^((n:ℝ)*w-1)) →
    (∀ n : ℕ, 1 ≤ n → n ≤ k → |VA n| ≤ C*|p.1|^((n:ℝ)*w)) →
    (∀ n : ℕ, 1 ≤ n → n ≤ k → |V n-VA n| ≤ C*p.2*|p.1|^((n:ℝ)*w+δ)) →
    (∀ n ≤ k-1, |U n-UA n| ≤ C*p.2*|p.1|^((n:ℝ)*w-1+δ)) →
    |renormalizedForcing F D ra (Ren227.renormalizedScalarField k E φ φa) i p| ≤
      K*p.2*|p.1|^(((i:ℝ)+1)*w+δ-1) := by
  obtain ⟨K,hK,hbound⟩ := p52gFb_explicit_sum_of_inputs k C hC
  refine ⟨K,hK,?_⟩
  intro a b T S i hab hT hS r φ ra φa hbgR hbgPhi hbgWave hrbg D hrel
    haR haPhi haWave hra hi p hp
  dsimp only
  intro w δ hw hδ hx hx1 hV1 hP hQ hU hV hUA hVA hDL hDU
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
  have hnumeric := hbound i (by omega) |p.1| p.2 w δ hx hx1 hdom.2.1 hV1 hw hδ
    P Q U L UA VA hP hQ hU hV hUA hVA hDL hDU
  exact (congrArg abs hformula).le.trans hnumeric

end CriticalCollapse.ExtOwnerA
