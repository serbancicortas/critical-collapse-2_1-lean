module

public import CriticalCollapse.Proofs.Loc4Tame157.Norms

@[expose] public section
namespace CriticalCollapse.Loc4Tame157
open Set Finset Loc4 Loc4b Loc4D3 _root_.CriticalCollapse.Inv

/-- Graph node LOC4-TAME: a product with a top-order
factor in its left input has only one exceptional endpoint in the Leibniz sum. -/
theorem orderNorm_mul_top_left {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {j : ℕ} {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ j f D) (hg : ContDiffOn ℝ j g D) {A B U V : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hflo : ∀ a b, a + b < j → ∀ p ∈ D, |(partialU D)^[a] ((partialV D)^[b] f) p| ≤ A)
    (hftop : ∀ a b, a + b = j → ∀ p ∈ D, |(partialU D)^[a] ((partialV D)^[b] f) p| ≤ U)
    (hgall : ∀ a b, a + b ≤ j → ∀ p ∈ D, |(partialU D)^[a] ((partialV D)^[b] g) p| ≤ B)
    (hgzero : ∀ p ∈ D, |g p| ≤ V) :
    fieldOrderNorm j D (fun p => f p * g p) ≤ U * V + 2 ^ j * A * B := by
  let Af : ℕ → ℝ := fun i => if i = j then U else A
  let Bg : ℕ → ℝ := fun i => if i = 0 then V else B
  have h := orderNorm_mul_le hu hcl hf hg Af Bg
    (fun i => by dsimp [Af]; split <;> assumption)
    (fun i => by dsimp [Bg]; split <;> assumption)
    (fun a b hab p hp => by
      dsimp [Af]
      split
      · exact hftop a b (by assumption) p hp
      · exact hflo a b (by omega) p hp)
    (fun a b hab p hp => by
      dsimp [Bg]
      split
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        simpa [ha, hb] using hgzero p hp
      · exact hgall a b hab p hp)
  rw [sum_range_succ] at h
  have he : (j.choose j : ℝ) * Af j * Bg (j - j) = U * V := by simp [Af, Bg]
  rw [he] at h
  have hsum : ∑ i ∈ range j, (j.choose i : ℝ) * Af i * Bg (j - i) ≤ 2 ^ j * A * B := by
    calc _ ≤ ∑ i ∈ range j, (j.choose i : ℝ) * A * B := by
          apply sum_le_sum
          intro i hi
          have hi' : i < j := mem_range.mp hi
          simp [Af, Bg, show i ≠ j by omega, show j - i ≠ 0 by omega]
      _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) * A * B := by
          rw [sum_range_succ]
          exact le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [← sum_mul, ← sum_mul, choose_sum_real]
  linarith

/-- Graph node LOC4-TAME: a product of two
first derivatives has exactly two top-order endpoints. -/
theorem orderNorm_mul_top_both {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {j : ℕ} (hj : 1 ≤ j) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ j f D) (hg : ContDiffOn ℝ j g D) {L T : ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hflo : ∀ a b, a + b < j → ∀ p ∈ D, |(partialU D)^[a] ((partialV D)^[b] f) p| ≤ L)
    (hglo : ∀ a b, a + b < j → ∀ p ∈ D, |(partialU D)^[a] ((partialV D)^[b] g) p| ≤ L)
    (hftop : ∀ a b, a + b = j → ∀ p ∈ D, |(partialU D)^[a] ((partialV D)^[b] f) p| ≤ T)
    (hgtop : ∀ a b, a + b = j → ∀ p ∈ D, |(partialU D)^[a] ((partialV D)^[b] g) p| ≤ T) :
    fieldOrderNorm j D (fun p => f p * g p) ≤ 2 * L * T + 2 ^ j * L ^ 2 := by
  let A : ℕ → ℝ := fun i => if i = j then T else L
  have h := orderNorm_mul_le hu hcl hf hg A A
    (fun i => by dsimp [A]; split <;> assumption)
    (fun i => by dsimp [A]; split <;> assumption)
    (fun a b hab p hp => by
      dsimp [A]; split
      · exact hftop a b (by assumption) p hp
      · exact hflo a b (by omega) p hp)
    (fun a b hab p hp => by
      dsimp [A]; split
      · exact hgtop a b (by assumption) p hp
      · exact hglo a b (by omega) p hp)
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ'] at h
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, Nat.choose_zero_right,
    Nat.sub_zero, one_mul] at h
  have hAz : A 0 = L := by simp [A]
  have hAt : A (n + 1) = T := by simp [A]
  rw [hAz, hAt] at h
  have hsum : ∑ i ∈ range n, ((n + 1).choose (i + 1) : ℝ) * A (i + 1) * A (n + 1 - (i + 1)) ≤
      2 ^ (n + 1) * L ^ 2 := by
    have he : ∑ i ∈ range n, ((n + 1).choose (i + 1) : ℝ) * A (i + 1) * A (n + 1 - (i + 1)) =
        (∑ i ∈ range n, ((n + 1).choose (i + 1) : ℝ)) * L ^ 2 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      have h1 : A (i + 1) = L := by dsimp only [A]; rw [ite_eq_right (by omega)]
      have h2 : A (n + 1 - (i + 1)) = L := by dsimp only [A]; rw [ite_eq_right (by omega)]
      rw [h1, h2]
      ring
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg L)
    have hc := choose_sum_real (n + 1)
    rw [sum_range_succ, sum_range_succ'] at hc
    simp only [Nat.choose_self, Nat.cast_one, Nat.choose_zero_right] at hc
    linarith
  nlinarith

end CriticalCollapse.Loc4Tame157
