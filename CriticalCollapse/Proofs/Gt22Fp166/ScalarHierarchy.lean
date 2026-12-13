module

public import CriticalCollapse.Proofs.GtCore148.HigherPatch
public import CriticalCollapse.Proofs.GtCore148.HigherLinear
public import CriticalCollapse.Proofs.Gt36Q.Gluing

@[expose] public section
namespace CriticalCollapse.Gt22Fp166
open Set GtCore148 GGGou2 Gt36Q.Gluing Ode4

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.739–740):
the actual scalar forcing satisfies the highest-pure-jet linear bound on a
closed rectangle. The coefficient precedes the rectangle and solution; its
only inputs are lower radius/scalar jets, controlled mixed scalar jets,
and the positive radius gap. The highest pure jet is not an input bound. -/
theorem gt22_scalarSource_linear_rectangle (n : ℕ) (r₀ C : ℝ)
    (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hn : 1 ≤ n) :
    ∃ M ≥ 0, ∀ (k : ℕ) (Λ u₀ u₁ v₀ v₁ : ℝ), u₀ < u₁ → v₀ < v₁ →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
      IsDoubleNullSolution k Λ Q Ω r φ → n+1 ≤ k →
      (∀ p ∈ Q, r₀ ≤ r p) →
      (∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ Q, |wordPartial Q w r p| ≤ C) →
      (∀ w : List Bool, w.length ≤ n → ∀ p ∈ Q, |wordPartial Q w φ p| ≤ C) →
      (∀ w : List Bool, w.length ≤ n+1 → 0 < w.count true → 0 < w.count false →
        ∀ p ∈ Q, |wordPartial Q w φ p| ≤ C) →
      ∀ p ∈ Q, |((partialU Q)^[n] (bn08PhiSource Q r φ)) p| ≤
        M*(1+|((partialU Q)^[n+1] φ) p|) := by
  obtain ⟨M,hM,hlinear⟩ := gt22_scalarHierarchy_linear_bound n r₀ C hr₀ hC
  refine ⟨M,hM,?_⟩
  intro k Λ u₀ u₁ v₀ v₁ hu hv Ω r φ Q hs hnk hr br bp bm p hp
  have hpos : ∀ q ∈ Q, 0 < r q := fun q hq => hr₀.trans_le (hr q hq)
  have heF := (gt20_sources hs hpos).2.2.2.1
  have wU (i : ℕ) (f : ℝ × ℝ → ℝ) :
      wordPartial Q (List.replicate i true) f = ((partialU Q)^[i] f) := by
    simpa only [Loc4b.pd,ite_true] using gt22_word_replicate Q i true f
  have wUV (i : ℕ) (f : ℝ × ℝ → ℝ) :
      wordPartial Q (List.replicate i true ++ [false]) f =
        ((partialU Q)^[i] (partialV Q f)) := by
    rw [gt22_word_append,wU]
    rfl
  have wUU (i : ℕ) (f : ℝ × ℝ → ℝ) :
      wordPartial Q (List.replicate (i+1) true) f =
        ((partialU Q)^[i] (partialU Q f)) := by
    rw [wU,Function.iterate_succ_apply]
  have hb : ∀ i ≤ n,
      |((partialU Q)^[i] r) p| ≤ C ∧
      |((partialU Q)^[i] (partialU Q r)) p| ≤ C ∧
      |((partialU Q)^[i] (partialV Q r)) p| ≤ C ∧
      |((partialU Q)^[i] (partialV Q φ)) p| ≤ C := by
    intro i hi
    refine ⟨?_,?_,?_,?_⟩
    · rw [← wU]; exact br _ (by simpa using (show i ≤ n+1 by omega)) p hp
    · rw [← wUU]; exact br _ (by simpa using Nat.succ_le_succ hi) p hp
    · rw [← wUV]; exact br _ (by simpa using Nat.succ_le_succ hi) p hp
    · rw [← wUV]
      by_cases hin : i < n
      · exact bp _ (by simp; omega) p hp
      · by_cases hi0 : i=0
        · subst i
          exact bp _ (by simp; omega) p hp
        · apply bm _ (by simpa using Nat.succ_le_succ hi) _ _ p hp
          all_goals simp <;> omega
  have hlo : ∀ i < n,
      |((partialU Q)^[i] (partialU Q φ)) p| ≤ C ∧
      |((partialU Q)^[i] (bn08PhiSource Q r φ)) p| ≤ C := by
    intro i hi
    constructor
    · rw [← wUU]; exact bp _ (by simp; omega) p hp
    · have he := iterate_partialU_congr i heF hp
      rw [← he]
      have hw : wordPartial Q (List.replicate (i+1) true ++ [false]) φ =
          ((partialU Q)^[i] (partialU Q (partialV Q φ))) := by
        rw [wUV,Function.iterate_succ_apply]
      rw [← hw]
      apply bm _ (by simp; omega) _ _ p hp
      all_goals simp
  have hhier := gt20_scalar_hierarchy (I := Icc u₀ u₁) (J := Icc v₀ v₁)
    ordConnected_Icc ⟨u₀,⟨le_rfl,hu.le⟩,u₁,⟨hu.le,le_rfl⟩,hu.ne⟩ hs hpos hnk hp
  have h := hlinear
    (fun i => ((partialU Q)^[i] r) p)
    (fun i => ((partialU Q)^[i] (partialU Q r)) p)
    (fun i => ((partialU Q)^[i] (partialV Q r)) p)
    (fun i => ((partialU Q)^[i] (partialU Q φ)) p)
    (fun i => ((partialU Q)^[i] (partialV Q φ)) p)
    (fun i => ((partialU Q)^[i] (bn08PhiSource Q r φ)) p)
    (hr p hp) hb hlo (by simpa only [normalJetProduct] using hhier)
  simpa only [Function.iterate_succ_apply] using h

end CriticalCollapse.Gt22Fp166
