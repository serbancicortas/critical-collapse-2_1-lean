module

public import CriticalCollapse.Proofs.Gcc258.BncCalculus

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique

/-- Graph node BNC09-01S(c): radial and
time-containing bounds control every ordered third coordinate derivative,
with all changes of derivative ordering proved on the closed domain. -/
theorem bnc0901S_thirdWords {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) {B : ℝ}
    (hr : ∀ p ∈ D, |partialU D (partialU D (partialU D f)) p| ≤ B)
    (ht : ∀ p ∈ D, ∀ a b : Bool, |pd D a (pd D b (partialV D f)) p| ≤ B) :
    ∀ p ∈ D, ∀ a b c : Bool, |pd D a (pd D b (pd D c f)) p| ≤ B := by
  intro p hp a b c
  cases c
  · exact ht p hp a b
  · cases b
    · change |pd D a (partialV D (pd D true f)) p| ≤ B
      rw [pd_congr a (bnc0901S_time_pd hu hcl (hf.of_le (by norm_num)) true) hp]
      exact ht p hp a true
    · cases a
      · change |partialV D (pd D true (pd D true f)) p| ≤ B
        rw [bnc0901S_time_pd2 hu hcl hf true true hp]
        exact ht p hp true true
      · exact hr p hp

/-- Graph node BNC09-01S(c): radial and
time-containing bounds control every ordered fourth radius derivative. -/
theorem bnc0901S_fourthWords {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 4 f D) {B : ℝ}
    (hr : ∀ p ∈ D, |partialU D (partialU D (partialU D (partialU D f))) p| ≤ B)
    (ht : ∀ p ∈ D, ∀ a b c : Bool, |pd D a (pd D b (pd D c (partialV D f))) p| ≤ B) :
    ∀ p ∈ D, ∀ a b c d : Bool, |pd D a (pd D b (pd D c (pd D d f))) p| ≤ B := by
  intro p hp a b c d
  cases d
  · exact ht p hp a b c
  · cases c
    · change |pd D a (pd D b (partialV D (pd D true f))) p| ≤ B
      rw [pd_congr a (pd_congr b (bnc0901S_time_pd hu hcl (hf.of_le (by norm_num)) true)) hp]
      exact ht p hp a b true
    · cases b
      · change |pd D a (partialV D (pd D true (pd D true f))) p| ≤ B
        rw [pd_congr a (bnc0901S_time_pd2 hu hcl (hf.of_le (by norm_num)) true true) hp]
        exact ht p hp a true true
      · cases a
        · change |partialV D (pd D true (pd D true (pd D true f))) p| ≤ B
          rw [bnc0901S_time_pd3 hu hcl hf true true true hp]
          exact ht p hp true true true
        · exact hr p hp

end CriticalCollapse.Gcc258
