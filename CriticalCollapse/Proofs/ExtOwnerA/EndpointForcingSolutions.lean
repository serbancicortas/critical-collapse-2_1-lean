module

public import CriticalCollapse.Proofs.ExtOwnerA.EndpointForcingIdentity
public import CriticalCollapse.Proofs.Fb241.Identity
public import CriticalCollapse.Proofs.Fb241.Locality
public import CriticalCollapse.Proofs.Pa236.PositiveJets

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Fb241 Set Filter Topology Cm232

/-- Endpoint refinement for graph node P52G-FB (P52-GAPS L79–99; source L2069–2072):
FB for the source background and auxiliary solution, conditional on LR1–LR2.
Only bottom-edge background radius positivity is required. The positive
collar is derived by compactness and every background jet and the actual
residual is transported by domain locality, so no positivity or global
regularity premise is added away from the source cone. -/
theorem forcing_solutions_at_endpoint (k : ℕ) (hk : 2 ≤ k) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀
    {a b T S Λ : ℝ} {i : ℕ} (_hab : a < b) (_hT : 0 < T) (_hS : 0 < S)
    {Ω r φ Ωa ra φa : ℝ × ℝ → ℝ}
    (_hbg : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc (-S) 0) Ω r φ)
    (_hr0 : ∀ u ∈ Icc a b, 0 < r (u,0))
    {D : Set (ℝ × ℝ)} (_hrel : ∃ O, IsOpen O ∧ D = O ∩ (Icc a b ×ˢ Icc 0 T))
    (_ha : IsDoubleNullSolution k Λ D Ωa ra φa)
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
  obtain ⟨K,hK,hbound⟩ := forcing_of_lr_at_endpoint k hk C hC
  refine ⟨K,hK,?_⟩
  intro a b T S Λ i hab hT hS Ω r φ Ωa ra φa hbg hr0 D hrel ha hra hi p hp
  dsimp only
  intro w δ hw hδ hx hx1 hV1 hP hQ hU hV hUA hVA hDL hDU
  let I := Icc a b
  let B := I ×ˢ Icc (-S) 0
  obtain ⟨s,hs,hsS,hrpos⟩ := Pa236.p52gPa_positive_background_strip hS
    hbg.2.2.2.1.continuousOn hr0
  let Bs := I ×ˢ Icc (-s) 0
  have hBs : Bs ⊆ B := prod_mono Subset.rfl (Icc_subset_Icc (by linarith) le_rfl)
  have hBsU : UniqueDiffOn ℝ Bs := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc (by linarith))
  have hsols := Model2.isDoubleNullSolution_mono hbg hBs hBsU
  have hpoint : p ∈ Icc a b ×ˢ Icc 0 T := by
    obtain ⟨O,_,hDO⟩ := hrel
    rw [hDO] at hp
    exact hp.2
  have hj (f : ℝ × ℝ → ℝ) (u : ℝ) (n : ℕ) :
      ((partialV Bs)^[n] f) (u,0) = ((partialV B)^[n] f) (u,0) :=
    (p52gFb_normal_germ (p52gFb_strip_germ I hs hsS) n f).2
  have hmix (f : ℝ × ℝ → ℝ) (u : ℝ) (n : ℕ) :
      partialU Bs ((partialV Bs)^[n] f) (u,0) =
        partialU B ((partialV B)^[n] f) (u,0) :=
    p52gFb_mixed_germ (p52gFb_strip_germ I hs hsS) n f
  have hq (n : ℕ) : mixedV I Bs n φ (p.1,0) = mixedV I B n φ (p.1,0) := by
    unfold mixedV
    apply derivWithin_congr
    · intro u _hu
      exact hj φ u n
    · exact hj φ p.1 n
  have hpsi : EqOn (Ren227.renormalizedScalarField k Bs φ φa)
      (Ren227.renormalizedScalarField k B φ φa) D := by
    intro q _hq
    unfold Ren227.renormalizedScalarField Ode.taylorPoly
    congr 1
    apply Finset.sum_congr rfl
    intro n _hn
    dsimp only
    rw [hj φ q.1 n]
  have hnum := hbound hab hT hs hsols.2.2.2.1 hsols.2.2.2.2.1
    (fun p hp => (hsols.2.2.2.2.2.2 p hp).1) hrpos hrel
    ha.2.2.2.1 ha.2.2.2.2.1 (fun p hp => (ha.2.2.2.2.2.2 p hp).1) hra hi hp
    w δ hw hδ hx hx1 hV1
  dsimp only at hnum
  have hnum' : |renormalizedForcing {u | (u,p.2) ∈ D} D ra
      (Ren227.renormalizedScalarField k Bs φ φa) i p| ≤
        K*p.2*|p.1|^(((i:ℝ)+1)*w+δ-1) := by
    apply hnum
    · intro n hn hnk
      rw [hj φ p.1 n]
      exact hP n hn hnk
    · intro n hn
      rw [hq n]
      exact hQ n hn
    · intro n hn
      rw [hmix (fun q => Real.log (r q)) p.1 n]
      exact hU n hn
    · intro n hn hnk
      rw [hj (fun q => Real.log (r q)) p.1 n]
      exact hV n hn hnk
    · exact hUA
    · exact hVA
    · intro n hn hnk
      rw [hj (fun q => Real.log (r q)) p.1 n]
      exact hDL n hn hnk
    · intro n hn
      rw [hmix (fun q => Real.log (r q)) p.1 n]
      exact hDU n hn
  exact (congrArg abs (p52gFb_residual_congr hpsi i hp).symm).le.trans hnum'

end CriticalCollapse.ExtOwnerA
