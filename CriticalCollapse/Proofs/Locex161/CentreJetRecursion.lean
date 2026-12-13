module

public import CriticalCollapse.Proofs.LocexJet3.Source

@[expose] public section

namespace CriticalCollapse.Locex161

open Set Finset Filter Topology LocexLean LocexJet2 LocexJet3 Loc4 Loc4b
open scoped ContDiff

/-- Graph node P:local-existence-at-center-proposition#centre-jet-recursion
(arXiv v1 L.908-915): the three centre-jet
recursions J-r, J-W, J-phi for xi_i(t) = d_rho^i xi|_Gamma, each under its own
finite regularity (r C^(l+2), W C^l; W C^(l+2), phi C^(l+1); r C^(l+2),
phi C^(l+3), all up to Gamma, as local within-domain C^k on a physical half-box
at each centre time, L.384), for a solution of (rho t 1)-(rho t 3) with centre data
(`CentreJetEquations`) and Lambda <= 0, on an open centre interval I with
K containing a half strip of locally bounded-below width. The J-phi clause is
given in the paper's verbatim form (L.851; it uses r_2 = 0, i.e. J-r at l = 0, so
W is also C^0) and in the reviewed form with the r_2 term, which needs no W
hypothesis. The last clause is the all-l smooth specialization. -/
theorem localExistenceAtCenter_centreJetRecursion {K : Set (ℝ × ℝ)} {I : Set ℝ} {Λ : ℝ}
    (hΛ : Λ ≤ 0) (hI : IsOpen I) (width : ℝ → ℝ)
    (hlower : ∀ t ∈ I, ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[I] t, c ≤ width s)
    (hsub : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < width p.2 → p.2 ∈ I → p ∈ K)
    {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations (radialDomain K) I Λ r W φ F) :
    (∀ l : ℕ, (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ (l+2 : ℕ) r (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) → (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ l W (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
      ∀ t ∈ I, centreJet (radialDomain K) r (l+2) t =
    derivWithin (derivWithin (centreJet (radialDomain K) r l) I) I t +
    2 * |Λ| * ∑ i ∈ range (l+1), (l.choose i : ℝ)*(centreJet (radialDomain K) r i t*centreJet (radialDomain K) W (l-i) t)) ∧
    (∀ l : ℕ, (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ (l+2 : ℕ) W (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) → (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ (l+1 : ℕ) φ (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
      ∀ t ∈ I, centreJet (radialDomain K) W (l+2) t =
    -(∑ i ∈ range l, (l.choose i : ℝ)*(centreJet (radialDomain K) W (l-i) t*centreJet (radialDomain K) W (i+2) t)) +
    (∑ i ∈ range (l+1), (l.choose i : ℝ)*
      (centreJet (radialDomain K) W (l-i) t*derivWithin (derivWithin (centreJet (radialDomain K) W i) I) I t +
      centreJet (radialDomain K) W (l-i+1) t*centreJet (radialDomain K) W (i+1) t -
      derivWithin (centreJet (radialDomain K) W (l-i)) I t*derivWithin (centreJet (radialDomain K) W i) I t)) +
    (∑ i ∈ range (l+1), ∑ j ∈ range (l-i+1), ∑ k ∈ range (i+1),
      ((({l-i-j,j} : Multiset ℕ)+{i-k,k}).multinomial : ℝ)*
        (centreJet (radialDomain K) W (l-i-j) t*centreJet (radialDomain K) W j t*
          (derivWithin (centreJet (radialDomain K) φ (i-k)) I t*derivWithin (centreJet (radialDomain K) φ k) I t -
            centreJet (radialDomain K) φ (i-k+1) t*centreJet (radialDomain K) φ (k+1) t))) +
    2 * |Λ| * (∑ i ∈ range (l+1), ∑ j ∈ range (l-i+1),
      ((({l-i-j,j} : Multiset ℕ)+{i}).multinomial : ℝ)*
        (centreJet (radialDomain K) W (l-i-j) t*centreJet (radialDomain K) W j t*centreJet (radialDomain K) W i t))) ∧
    (∀ l : ℕ, (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ (l+2 : ℕ) r (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) → (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ (l+3 : ℕ) φ (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) → (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ 0 W (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
      ∀ t ∈ I, (l+2 : ℝ)*centreJet (radialDomain K) φ (l+2) t =
    (l+1 : ℝ)*derivWithin (derivWithin (centreJet (radialDomain K) φ l) I) I t -
    ∑ i ∈ range l, ((l+1).choose i : ℝ)*
      (centreJet (radialDomain K) r (l+1-i) t*(centreJet (radialDomain K) φ (i+2) t -
        derivWithin (derivWithin (centreJet (radialDomain K) φ i) I) I t) +
      centreJet (radialDomain K) r (l+2-i) t*centreJet (radialDomain K) φ (i+1) t -
      derivWithin (centreJet (radialDomain K) r (l+1-i)) I t*derivWithin (centreJet (radialDomain K) φ i) I t)) ∧
    (∀ l : ℕ, (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ (l+2 : ℕ) r (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) → (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ (l+3 : ℕ) φ (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
      ∀ t ∈ I, (l+2 : ℝ)*centreJet (radialDomain K) φ (l+2) t =
    (l+1 : ℝ)*derivWithin (derivWithin (centreJet (radialDomain K) φ l) I) I t -
    (l+1 : ℝ)*centreJet (radialDomain K) r 2 t*centreJet (radialDomain K) φ (l+1) t -
    ∑ i ∈ range l, ((l+1).choose i : ℝ)*
      (centreJet (radialDomain K) r (l+1-i) t*(centreJet (radialDomain K) φ (i+2) t -
        derivWithin (derivWithin (centreJet (radialDomain K) φ i) I) I t) +
      centreJet (radialDomain K) r (l+2-i) t*centreJet (radialDomain K) φ (i+1) t -
      derivWithin (centreJet (radialDomain K) r (l+1-i)) I t*derivWithin (centreJet (radialDomain K) φ i) I t)) ∧
    ((∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ ∞ r (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) → (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ ∞ W (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) → (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ ∞ φ (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
      ∀ l : ℕ, (∀ t ∈ I, centreJet (radialDomain K) r (l+2) t =
    derivWithin (derivWithin (centreJet (radialDomain K) r l) I) I t +
    2 * |Λ| * ∑ i ∈ range (l+1), (l.choose i : ℝ)*(centreJet (radialDomain K) r i t*centreJet (radialDomain K) W (l-i) t)) ∧ (∀ t ∈ I, centreJet (radialDomain K) W (l+2) t =
    -(∑ i ∈ range l, (l.choose i : ℝ)*(centreJet (radialDomain K) W (l-i) t*centreJet (radialDomain K) W (i+2) t)) +
    (∑ i ∈ range (l+1), (l.choose i : ℝ)*
      (centreJet (radialDomain K) W (l-i) t*derivWithin (derivWithin (centreJet (radialDomain K) W i) I) I t +
      centreJet (radialDomain K) W (l-i+1) t*centreJet (radialDomain K) W (i+1) t -
      derivWithin (centreJet (radialDomain K) W (l-i)) I t*derivWithin (centreJet (radialDomain K) W i) I t)) +
    (∑ i ∈ range (l+1), ∑ j ∈ range (l-i+1), ∑ k ∈ range (i+1),
      ((({l-i-j,j} : Multiset ℕ)+{i-k,k}).multinomial : ℝ)*
        (centreJet (radialDomain K) W (l-i-j) t*centreJet (radialDomain K) W j t*
          (derivWithin (centreJet (radialDomain K) φ (i-k)) I t*derivWithin (centreJet (radialDomain K) φ k) I t -
            centreJet (radialDomain K) φ (i-k+1) t*centreJet (radialDomain K) φ (k+1) t))) +
    2 * |Λ| * (∑ i ∈ range (l+1), ∑ j ∈ range (l-i+1),
      ((({l-i-j,j} : Multiset ℕ)+{i}).multinomial : ℝ)*
        (centreJet (radialDomain K) W (l-i-j) t*centreJet (radialDomain K) W j t*centreJet (radialDomain K) W i t))) ∧ (∀ t ∈ I, (l+2 : ℝ)*centreJet (radialDomain K) φ (l+2) t =
    (l+1 : ℝ)*derivWithin (derivWithin (centreJet (radialDomain K) φ l) I) I t -
    ∑ i ∈ range l, ((l+1).choose i : ℝ)*
      (centreJet (radialDomain K) r (l+1-i) t*(centreJet (radialDomain K) φ (i+2) t -
        derivWithin (derivWithin (centreJet (radialDomain K) φ i) I) I t) +
      centreJet (radialDomain K) r (l+2-i) t*centreJet (radialDomain K) φ (i+1) t -
      derivWithin (centreJet (radialDomain K) r (l+1-i)) I t*derivWithin (centreJet (radialDomain K) φ i) I t))) := by
  have hs := locexJet_source_of_width hΛ hI width hlower hsub h
  refine ⟨hs.1, hs.2.1, ?_, hs.2.2.1, ?_⟩
  · intro l hr hφ hW
    exact locexJet_scalar_paper_local hI h l hr hφ hW
  · intro hr hW hφ
    exact hs.2.2.2.2.1 hr hW hφ |>.1

end CriticalCollapse.Locex161
