module

public import CriticalCollapse.Proofs.LocexJet3.Smooth

@[expose] public section

namespace CriticalCollapse.LocexJet3

open Set Finset Filter Topology LocexLean LocexJet2 Loc4 Loc4b
open scoped ContDiff

/-- Graph node LOCEX-JET: the complete
source-facing conclusion, in the node's order, under exactly local physical
half-box regularity. The finite clauses have independent derivative budgets;
J-φ retains its reviewed r₂ correction. The smooth clause gives all three paper
recursions and the displayed table, and the final clause chooses rational
polynomials universally before every solution and domain. -/
theorem locexJet_source {K : Set (ℝ × ℝ)} {I : Set ℝ} {Λ : ℝ}
    (_hΛ : Λ ≤ 0) (hK : ContainsCentreStrip K I)
    {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations (radialDomain K) I Λ r W φ F) :
    (∀ l : ℕ,
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ (l+2 : ℕ) r (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ l W (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    ∀ t ∈ I, centreJet (radialDomain K) r (l+2) t =
    derivWithin (derivWithin (centreJet (radialDomain K) r l) I) I t +
    2 * |Λ| * ∑ i ∈ range (l+1), (l.choose i : ℝ)*(centreJet (radialDomain K) r i t*centreJet (radialDomain K) W (l-i) t)) ∧
    (∀ l : ℕ,
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ (l+2 : ℕ) W (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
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
    (∀ l : ℕ,
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ (l+2 : ℕ) r (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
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
      ContDiffOn ℝ 2 r (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ 0 W (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    ∀ t ∈ I, centreJet (radialDomain K) r 2 t = 0) ∧
    ((∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ ∞ r (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ ∞ W (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ ∞ φ (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    (∀ l : ℕ,
    (∀ t ∈ I, centreJet (radialDomain K) r (l+2) t =
    derivWithin (derivWithin (centreJet (radialDomain K) r l) I) I t +
    2 * |Λ| * ∑ i ∈ range (l+1), (l.choose i : ℝ)*(centreJet (radialDomain K) r i t*centreJet (radialDomain K) W (l-i) t)) ∧
    (∀ t ∈ I, centreJet (radialDomain K) W (l+2) t =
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
    (∀ t ∈ I, (l+2 : ℝ)*centreJet (radialDomain K) φ (l+2) t =
    (l+1 : ℝ)*derivWithin (derivWithin (centreJet (radialDomain K) φ l) I) I t -
    ∑ i ∈ range l, ((l+1).choose i : ℝ)*
      (centreJet (radialDomain K) r (l+1-i) t*(centreJet (radialDomain K) φ (i+2) t -
        derivWithin (derivWithin (centreJet (radialDomain K) φ i) I) I t) +
      centreJet (radialDomain K) r (l+2-i) t*centreJet (radialDomain K) φ (i+1) t -
      derivWithin (centreJet (radialDomain K) r (l+1-i)) I t*derivWithin (centreJet (radialDomain K) φ i) I t))) ∧
    (∀ t ∈ I,
    (centreJet (radialDomain K) r 0 t = 0 ∧ centreJet (radialDomain K) r 1 t = 1 ∧
      centreJet (radialDomain K) r 2 t = 0 ∧ centreJet (radialDomain K) r 3 t = 2*|Λ| ∧
      centreJet (radialDomain K) r 4 t = 0) ∧
    (centreJet (radialDomain K) W 0 t = 1 ∧ centreJet (radialDomain K) W 1 t = 0 ∧
      centreJet (radialDomain K) W 2 t = derivWithin F I t ^ 2 + 2*|Λ|) ∧
    (centreJet (radialDomain K) φ 0 t = F t ∧ centreJet (radialDomain K) φ 1 t = 0 ∧
      centreJet (radialDomain K) φ 2 t = iteratedDerivWithin 2 F I t / 2 ∧
      centreJet (radialDomain K) φ 3 t = 0 ∧ centreJet (radialDomain K) φ 4 t =
        (3/8 : ℝ)*iteratedDerivWithin 4 F I t - (|Λ|/2)*iteratedDerivWithin 2 F I t))) ∧
    (∀ n : ℕ, ∃ pR pW pP : MvPolynomial ℕ ℚ,
      (∀ k ∈ pR.vars, k ≤ n) ∧ (∀ k ∈ pW.vars, k ≤ n) ∧
      (∀ k ∈ pP.vars, k ≤ n) ∧
      ∀ {K : Set (ℝ × ℝ)} {I : Set ℝ} (_hI : IsOpen I)
        {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
        (_h : CentreJetEquations (radialDomain K) I Λ r W φ F)
        (_hr : ∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ ∞ r (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) (_hW : ∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ ∞ W (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε))))
        (_hφ : ∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ ∞ φ (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))),
        (∀ t ∈ I, centreJet (radialDomain K) r n t =
          MvPolynomial.eval₂ (algebraMap ℚ ℝ)
            (fun k => if k = 0 then |Λ| else iteratedDerivWithin k F I t) pR) ∧
        (∀ t ∈ I, centreJet (radialDomain K) W n t =
          MvPolynomial.eval₂ (algebraMap ℚ ℝ)
            (fun k => if k = 0 then |Λ| else iteratedDerivWithin k F I t) pW) ∧
        (0 < n → ∀ t ∈ I, centreJet (radialDomain K) φ n t =
          MvPolynomial.eval₂ (algebraMap ℚ ℝ)
            (fun k => if k = 0 then |Λ| else iteratedDerivWithin k F I t) pP)) := by
  refine ⟨locexJet_radius_local hK.interval_open h,
    locexJet_lapse_local hK.interval_open h,
    locexJet_scalar_local hK.interval_open h,
    locexJet_radius_two_local hK.interval_open h,?_,locexJet_polynomial_local⟩
  intro hr hW hφ
  exact ⟨locexJet_smooth_local hK.interval_open h hr hW hφ,
    locexJet_low_local hK.interval_open h hr hW hφ⟩

/-- Graph node LOCEX-JET: the same
explicit source conclusions from the original locally bounded-below width
hypothesis, with regularity assumed only on local physical half-boxes. -/
theorem locexJet_source_of_width {K : Set (ℝ × ℝ)} {I : Set ℝ} {Λ : ℝ}
    (hΛ : Λ ≤ 0) (hI : IsOpen I) (width : ℝ → ℝ)
    (hlower : ∀ t ∈ I, ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[I] t, c ≤ width s)
    (hsub : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < width p.2 → p.2 ∈ I → p ∈ K)
    {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations (radialDomain K) I Λ r W φ F) :
    (∀ l : ℕ,
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ (l+2 : ℕ) r (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ l W (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    ∀ t ∈ I, centreJet (radialDomain K) r (l+2) t =
    derivWithin (derivWithin (centreJet (radialDomain K) r l) I) I t +
    2 * |Λ| * ∑ i ∈ range (l+1), (l.choose i : ℝ)*(centreJet (radialDomain K) r i t*centreJet (radialDomain K) W (l-i) t)) ∧
    (∀ l : ℕ,
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ (l+2 : ℕ) W (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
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
    (∀ l : ℕ,
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ (l+2 : ℕ) r (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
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
      ContDiffOn ℝ 2 r (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ 0 W (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    ∀ t ∈ I, centreJet (radialDomain K) r 2 t = 0) ∧
    ((∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ ∞ r (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ ∞ W (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    (∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ ∞ φ (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) →
    (∀ l : ℕ,
    (∀ t ∈ I, centreJet (radialDomain K) r (l+2) t =
    derivWithin (derivWithin (centreJet (radialDomain K) r l) I) I t +
    2 * |Λ| * ∑ i ∈ range (l+1), (l.choose i : ℝ)*(centreJet (radialDomain K) r i t*centreJet (radialDomain K) W (l-i) t)) ∧
    (∀ t ∈ I, centreJet (radialDomain K) W (l+2) t =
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
    (∀ t ∈ I, (l+2 : ℝ)*centreJet (radialDomain K) φ (l+2) t =
    (l+1 : ℝ)*derivWithin (derivWithin (centreJet (radialDomain K) φ l) I) I t -
    ∑ i ∈ range l, ((l+1).choose i : ℝ)*
      (centreJet (radialDomain K) r (l+1-i) t*(centreJet (radialDomain K) φ (i+2) t -
        derivWithin (derivWithin (centreJet (radialDomain K) φ i) I) I t) +
      centreJet (radialDomain K) r (l+2-i) t*centreJet (radialDomain K) φ (i+1) t -
      derivWithin (centreJet (radialDomain K) r (l+1-i)) I t*derivWithin (centreJet (radialDomain K) φ i) I t))) ∧
    (∀ t ∈ I,
    (centreJet (radialDomain K) r 0 t = 0 ∧ centreJet (radialDomain K) r 1 t = 1 ∧
      centreJet (radialDomain K) r 2 t = 0 ∧ centreJet (radialDomain K) r 3 t = 2*|Λ| ∧
      centreJet (radialDomain K) r 4 t = 0) ∧
    (centreJet (radialDomain K) W 0 t = 1 ∧ centreJet (radialDomain K) W 1 t = 0 ∧
      centreJet (radialDomain K) W 2 t = derivWithin F I t ^ 2 + 2*|Λ|) ∧
    (centreJet (radialDomain K) φ 0 t = F t ∧ centreJet (radialDomain K) φ 1 t = 0 ∧
      centreJet (radialDomain K) φ 2 t = iteratedDerivWithin 2 F I t / 2 ∧
      centreJet (radialDomain K) φ 3 t = 0 ∧ centreJet (radialDomain K) φ 4 t =
        (3/8 : ℝ)*iteratedDerivWithin 4 F I t - (|Λ|/2)*iteratedDerivWithin 2 F I t))) ∧
    (∀ n : ℕ, ∃ pR pW pP : MvPolynomial ℕ ℚ,
      (∀ k ∈ pR.vars, k ≤ n) ∧ (∀ k ∈ pW.vars, k ≤ n) ∧
      (∀ k ∈ pP.vars, k ≤ n) ∧
      ∀ {K : Set (ℝ × ℝ)} {I : Set ℝ} (_hI : IsOpen I)
        {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
        (_h : CentreJetEquations (radialDomain K) I Λ r W φ F)
        (_hr : ∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ ∞ r (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))) (_hW : ∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ ∞ W (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε))))
        (_hφ : ∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)) ⊆ radialDomain K ∧
      ContDiffOn ℝ ∞ φ (radialDomain (Iio ε ×ˢ Ioo (t-ε) (t+ε)))),
        (∀ t ∈ I, centreJet (radialDomain K) r n t =
          MvPolynomial.eval₂ (algebraMap ℚ ℝ)
            (fun k => if k = 0 then |Λ| else iteratedDerivWithin k F I t) pR) ∧
        (∀ t ∈ I, centreJet (radialDomain K) W n t =
          MvPolynomial.eval₂ (algebraMap ℚ ℝ)
            (fun k => if k = 0 then |Λ| else iteratedDerivWithin k F I t) pW) ∧
        (0 < n → ∀ t ∈ I, centreJet (radialDomain K) φ n t =
          MvPolynomial.eval₂ (algebraMap ℚ ℝ)
            (fun k => if k = 0 then |Λ| else iteratedDerivWithin k F I t) pP)) := by
  exact locexJet_source hΛ (locexJet_containsCentreStrip_of_width hI width hlower hsub) h

end CriticalCollapse.LocexJet3
