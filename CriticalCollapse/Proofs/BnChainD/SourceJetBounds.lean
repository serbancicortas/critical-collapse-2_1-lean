module

public import CriticalCollapse.Proofs.BnChainC.BoundCompletion
public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.BnChainD.C21Parameter

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set GGGou2 GtCt14

/-- Graph node BNC-05#compactness:
the literal ten-term canonical sum of BN-05f bounds every ordered
coordinate jet through order three. Mixed orders commute within
the closed source carrier, so no separate all-word bound is needed. -/
theorem bnc05_jetDist_of_canonical_sum {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {Ω r φ : ℝ × ℝ → ℝ} {C : ℝ}
    (hΩ : ContDiffOn ℝ 3 Ω D) (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hsum : ∀ p ∈ D,
      (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
        (|((partialU D)^[i] ((partialV D)^[j] Ω)) p|+
         |((partialU D)^[i] ((partialV D)^[j] r)) p|+
         |((partialU D)^[i] ((partialV D)^[j] φ)) p|)) ≤ C) :
    JetDist 3 D Ω (fun _ => 0) C ∧ JetDist 3 D r (fun _ => 0) C ∧
      JetDist 3 D φ (fun _ => 0) C := by
  have canonical (i j : ℕ) (hij : i+j ≤ 3) (p : ℝ × ℝ) (hp : p ∈ D) :
      |((partialU D)^[i] ((partialV D)^[j] Ω)) p|+
      |((partialU D)^[i] ((partialV D)^[j] r)) p|+
      |((partialU D)^[i] ((partialV D)^[j] φ)) p| ≤ C := by
    have hi : i ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
    have hj : j ∈ Finset.range (4-i) := Finset.mem_range.mpr (by omega)
    let T := fun (i j : ℕ) => |((partialU D)^[i] ((partialV D)^[j] Ω)) p|+
      |((partialU D)^[i] ((partialV D)^[j] r)) p|+
      |((partialU D)^[i] ((partialV D)^[j] φ)) p|
    have hn (i j : ℕ) : 0 ≤ T i j := by dsimp [T]; positivity
    have hjBound : T i j ≤ ∑ k ∈ Finset.range (4-i), T i k :=
      Finset.single_le_sum (fun k _ => hn i k) hj
    have hiBound : (∑ k ∈ Finset.range (4-i), T i k) ≤
        ∑ l ∈ Finset.range 4, ∑ k ∈ Finset.range (4-l), T l k :=
      Finset.single_le_sum (f := fun l => ∑ k ∈ Finset.range (4-l), T l k)
        (fun l _ => Finset.sum_nonneg (fun k _ => hn l k)) hi
    exact hjBound.trans (hiBound.trans (hsum p hp))
  have words (w : List Bool) (hw : w.length ≤ 3) (p : ℝ × ℝ) (hp : p ∈ D) :
      |wordPartial D w Ω p| ≤ C ∧ |wordPartial D w r p| ≤ C ∧ |wordPartial D w φ p| ≤ C := by
    rw [wordPartial_eq_canonical hD hcl w hΩ hw hp,
      wordPartial_eq_canonical hD hcl w hr hw hp,wordPartial_eq_canonical hD hcl w hφ hw hp]
    have hh := canonical (w.count true) (w.count false) (by rw [word_counts]; exact hw) p hp
    have h1 := abs_nonneg (((partialU D)^[w.count true] ((partialV D)^[w.count false] Ω)) p)
    have h2 := abs_nonneg (((partialU D)^[w.count true] ((partialV D)^[w.count false] r)) p)
    have h3 := abs_nonneg (((partialU D)^[w.count true] ((partialV D)^[w.count false] φ)) p)
    exact ⟨by linarith,by linarith,by linarith⟩
  exact ⟨GtCore148.gt22_jetDist_of_words 3 (fun w hw p hp => (words w hw p hp).1),
    GtCore148.gt22_jetDist_of_words 3 (fun w hw p hp => (words w hw p hp).2.1),
    GtCore148.gt22_jetDist_of_words 3 (fun w hw p hp => (words w hw p hp).2.2)⟩

end CriticalCollapse.BnChainD
