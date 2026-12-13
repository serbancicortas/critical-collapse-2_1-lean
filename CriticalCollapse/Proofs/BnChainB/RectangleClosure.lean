module

public import CriticalCollapse.Proofs.BnChainB.ThirdJets
public import CriticalCollapse.Proofs.BnChainB.LapseJets

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set

/-- Graph nodes BNCD-TU and BNCD-ALG, actual-field rectangle closure
(BNCD-CLOSE §§3.6-3.7). All pure ingoing jets through three and all
mixed outgoing-ingoing jets through total order three are conclusions,
including the positive lapse. Only the known first-order package,
positive radius and the prescribed outgoing cone jets are inputs.
No unknown higher derivative, PDE remainder or integral inequality is
assumed. Source compact-J domain/data instantiation remains separate. -/
theorem bncdALG_rectangle_closure (Λ m M C L : ℝ)
    (hm : 0 < m) (hM : 1 ≤ M) (hC : 0 ≤ C) :
    ∃ K > 0, ∀ (a b c d : ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
    a ≤ b → c < d → b-a ≤ L →
    IsDoubleNullSolution 3 Λ D Ω r φ → D ⊆ closure (interior D) →
    Icc a b ×ˢ Icc c d ⊆ D → (∀ p ∈ D, m ≤ r p) →
    (∀ p ∈ D, |r p| ≤ M ∧ |Ω p| ≤ M ∧ |partialU D r p| ≤ M ∧
      |partialU D φ p| ≤ M ∧ |partialV D r p| ≤ M ∧ |partialV D φ p| ≤ M ∧
      |partialV D (fun q => Real.log (Ω q)) p| ≤ M) →
    (∀ p ∈ D, |partialU D (fun q => Real.log (Ω q)) p| ≤ M) →
    (∀ ξ ∈ Icc c d, ∀ k : ℕ, 2 ≤ k → k ≤ 3 →
      |((partialV D)^[k] r) (b,ξ)|+|((partialV D)^[k] φ) (b,ξ)|+
      |((partialV D)^[k] (fun q => Real.log (Ω q))) (b,ξ)| ≤ C) →
    ∀ p ∈ Icc a b ×ˢ Icc c d,
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (|((partialV D)^[j] r) p|+|((partialV D)^[j] φ) p|+
          |((partialV D)^[j] (fun q => Real.log (Ω q))) p| ≤ K) ∧
        |((partialV D)^[j] Ω) p| ≤ K) ∧
      (∀ j : ℕ, j ≤ 2 →
        |partialU D (((partialV D)^[j]) r) p| ≤ K ∧
        |partialU D (((partialV D)^[j]) φ) p| ≤ K ∧
        |partialU D (((partialV D)^[j]) (fun q => Real.log (Ω q))) p| ≤ K ∧
        |partialU D (((partialV D)^[j]) Ω) p| ≤ K) := by
  obtain ⟨N,hN,hpureUniform⟩ := bncdTU_two_three_from_fields Λ m M C L hm hM hC
  let M' := max M N
  have hM' : 0 ≤ M' := (by linarith : 0 ≤ M).trans (le_max_left _ _)
  obtain ⟨A,hA,hmixed⟩ := bncdALG_from_jet_bounds Λ m M' hm hM'
  obtain ⟨B,hB,hlapse⟩ := bncdTU_lapse_jet_bound M N (by linarith) hN.le
  let K := max N (max A B)
  have hNK : N ≤ K := le_max_left _ _
  have hAK : A ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hBK : B ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hN.trans_le hNK,?_⟩
  intro a b c d D Ω r φ hab hcd hL hs hcl hsub hr hb huω hdata
  have hpure := hpureUniform a b c d D Ω r φ hab hcd hL hs hcl hsub hr hb hdata
  have hseconds (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc c d) :
      |partialV D (partialV D r) p| ≤ M' ∧
      |partialV D (partialV D φ) p| ≤ M' ∧
      |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ M' := by
    have hh := hpure p hp 2 (by norm_num) (by norm_num)
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hh
    have hNM : N ≤ M' := le_max_right _ _
    constructor
    · linarith [abs_nonneg (partialV D (partialV D φ) p),
        abs_nonneg (partialV D (partialV D (fun q => Real.log (Ω q))) p)]
    constructor
    · linarith [abs_nonneg (partialV D (partialV D r) p),
        abs_nonneg (partialV D (partialV D (fun q => Real.log (Ω q))) p)]
    · linarith [abs_nonneg (partialV D (partialV D r) p),abs_nonneg (partialV D (partialV D φ) p)]
  have hmixed' := hmixed D (Icc a b ×ˢ Icc c d) Ω r φ hs hcl hsub
    (fun p hp => hr p (hsub hp)) (fun p hp => by
      obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := hb p (hsub hp)
      obtain ⟨h7,h8,h9⟩ := hseconds p hp
      exact ⟨h0.trans (le_max_left _ _),h1.trans (le_max_left _ _),
        h2.trans (le_max_left _ _),h3.trans (le_max_left _ _),
        (huω p (hsub hp)).trans (le_max_left _ _),h4.trans (le_max_left _ _),
        h5.trans (le_max_left _ _),h6.trans (le_max_left _ _),h7,h8,h9⟩)
  intro p hp
  refine ⟨?_,?_⟩
  · intro j hj1 hj3
    refine ⟨(hpure p hp j hj1 hj3).trans hNK,?_⟩
    apply le_trans _ hBK
    refine hlapse D Ω hs.2.1 hs.2.2.1 hs.2.2.2.2.2.1 p (hsub hp)
      (hb p (hsub hp)).2.1 ?_ j hj1 hj3
    intro k hk1 hk3
    have hh := hpure p hp k hk1 hk3
    linarith [abs_nonneg (((partialV D)^[k]) r p),abs_nonneg (((partialV D)^[k]) φ p)]
  · intro j hj
    have hh := hmixed' p hp j hj
    exact ⟨hh.1.trans hAK,hh.2.1.trans hAK,hh.2.2.1.trans hAK,hh.2.2.2.trans hAK⟩

end CriticalCollapse.BnChainB
