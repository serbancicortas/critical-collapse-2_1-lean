module

public import CriticalCollapse.Proofs.LocexJet2.GeneralK

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Finset LocexLean

/-- Trace form of J-W, arXiv v1 L.912–914.
Every temporal derivative is an actual within-interval derivative of a centre trace.
The sums use the actual multinomial coefficients of the source. -/
def LapseJetMultinomialRecursion (D : Set (ℝ × ℝ)) (I : Set ℝ) (Λ : ℝ) (W φ : ℝ × ℝ → ℝ) (l : ℕ) : Prop :=
  ∀ t ∈ I, centreJet D W (l+2) t =
    -(∑ i ∈ range l, (l.choose i : ℝ)*(centreJet D W (l-i) t*centreJet D W (i+2) t)) +
    (∑ i ∈ range (l+1), (l.choose i : ℝ)*
      (centreJet D W (l-i) t*derivWithin (derivWithin (centreJet D W i) I) I t +
      centreJet D W (l-i+1) t*centreJet D W (i+1) t -
      derivWithin (centreJet D W (l-i)) I t*derivWithin (centreJet D W i) I t)) +
    (∑ i ∈ range (l+1), ∑ j ∈ range (l-i+1), ∑ k ∈ range (i+1),
      ((({l-i-j,j} : Multiset ℕ)+{i-k,k}).multinomial : ℝ)*
        (centreJet D W (l-i-j) t*centreJet D W j t*
          (derivWithin (centreJet D φ (i-k)) I t*derivWithin (centreJet D φ k) I t -
            centreJet D φ (i-k+1) t*centreJet D φ (k+1) t))) +
    2 * |Λ| * (∑ i ∈ range (l+1), ∑ j ∈ range (l-i+1),
      ((({l-i-j,j} : Multiset ℕ)+{i}).multinomial : ℝ)*
        (centreJet D W (l-i-j) t*centreJet D W j t*centreJet D W i t))

/-- Graph node LOCEX-JET, J-W (arXiv v1 L.912–914):
the iterated-binomial trace formula equals the literal multinomial formula,
including the difference of the two scalar products inside the four-factor sum. -/
theorem locexJet_lapse_multinomial_of_trace {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {Λ : ℝ} {W φ : ℝ × ℝ → ℝ} {l : ℕ} (h : LapseJetTraceRecursion D I Λ W φ l) :
    LapseJetMultinomialRecursion D I Λ W φ l := by
  intro t ht
  have he := h t ht
  rw [locexJet_product_four_multinomial,locexJet_product_four_multinomial,
    locexJet_product_three_multinomial] at he
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,mul_assoc] at he ⊢
  linear_combination he

/-- Graph node LOCEX-JET, J-W (arXiv v1 L.912–914):
the full general-K lapse formula with actual multinomial coefficients, at exactly
W C^(l+2) and φ C^(l+1). -/
theorem locexJet_lapse_multinomial_generalK {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hK : ContainsCentreStrip K I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations K I Λ r W φ F) (l : ℕ)
    (hW : ContDiffOn ℝ (l+2 : ℕ) W K) (hφ : ContDiffOn ℝ (l+1 : ℕ) φ K) :
    LapseJetMultinomialRecursion (radialDomain K) I Λ W φ l :=
  locexJet_lapse_multinomial_of_trace (locexJet_lapse_generalK hK h l hW hφ)

end CriticalCollapse.LocexJet2
