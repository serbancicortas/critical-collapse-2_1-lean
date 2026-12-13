module

public import CriticalCollapse.Proofs.Loc4D3.Main
public import CriticalCollapse.Proofs.SmallSet2.Loc4S
public import CriticalCollapse.Proofs.GtCt14.FixedPoint

@[expose] public section

namespace CriticalCollapse.Loc4Tame157

open Set Finset Abel Loc4 Loc4b GtCt14 Loc4D3 _root_.CriticalCollapse.Inv

/-- The source top seminorm ⟦X⟧_m := |r|_(m+1)+|ω|_m+|φ|_m
, using the landed exact-order coordinate seminorm. -/
noncomputable def topTripleNorm (m : ℕ) (D : Set (ℝ × ℝ)) (X : Triple) : ℝ :=
  fieldOrderNorm (m + 1) D X.1 + fieldOrderNorm m D X.2.1 + fieldOrderNorm m D X.2.2

/-- The source lower norm 𝔫_m(X) := max(1, ‖r‖_(C^(m+1)), ‖ω‖_(C^m), ‖φ‖_(C^m))
, using the landed maximum C^k norms. -/
noncomputable def lowerTripleNorm (m : ℕ) (D : Set (ℝ × ℝ)) (X : Triple) : ℝ :=
  max 1 (max (fieldCkNorm (m + 1) D X.1) (max (fieldCkNorm m D X.2.1) (fieldCkNorm m D X.2.2)))

/-- Graph node LOC4-TAME: the top triple seminorm is nonnegative. -/
theorem topTripleNorm_nonneg (m : ℕ) (D : Set (ℝ × ℝ)) (X : Triple) :
    0 ≤ topTripleNorm m D X := by
  unfold topTripleNorm
  exact add_nonneg (add_nonneg (fieldOrderNorm_nonneg _ _ _)
    (fieldOrderNorm_nonneg _ _ _)) (fieldOrderNorm_nonneg _ _ _)

/-- Graph node LOC4-TAME: compact-domain C^k regularity bounds
all coordinate derivatives through order k, without an added boundedness premise. -/
theorem bddAbove_fieldCkSet {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f D) : BddAbove (fieldCkSet k D f) := by
  refine ⟨∑ i ∈ range (k + 1), fieldOrderNorm i D f, ?_⟩
  rintro z ⟨n, hn, d, p, hp, rfl⟩
  apply (abs_fieldPartial_le_orderNorm hD hu (hf.of_le (by exact_mod_cast hn)) hp d).trans
  exact single_le_sum (fun i _ => fieldOrderNorm_nonneg i D f) (mem_range.mpr (by omega))

/-- Graph node LOC4-TAME: exact-order seminorms are bounded by
maximum C^k norms at every lower order. -/
theorem orderNorm_le_ckNorm {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {k j : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f D) (hj : j ≤ k) :
    fieldOrderNorm j D f ≤ fieldCkNorm k D f := by
  apply Loc4D2.fieldOrderNorm_le_of_pointwise
  · exact fieldCkNorm_nonneg _ _ _
  · intro d p hp
    exact le_csSup (bddAbove_fieldCkSet hD hu hf) ⟨j, hj, d, p, hp, rfl⟩

/-- Graph node LOC4-TAME: canonical mixed derivatives
are bounded by the exact-order coordinate seminorm. -/
theorem mixed_le_orderNorm {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {a b : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (a + b : ℕ) f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    |(partialU D)^[a] ((partialV D)^[b] f) p| ≤ fieldOrderNorm (a + b) D f := by
  obtain ⟨d, _, he⟩ := mixed_word hu a b hf
  rw [← he hp]
  exact abs_fieldPartial_le_orderNorm hD hu hf hp d

/-- Graph node LOC4-TAME: canonical mixed bounds give
the exact-order seminorm, by symmetry of the within-domain derivatives. -/
theorem orderNorm_le_of_mixed {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {j : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ j f D) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b, a + b = j → ∀ p ∈ D, |(partialU D)^[a] ((partialV D)^[b] f) p| ≤ C) :
    fieldOrderNorm j D f ≤ C := by
  apply Loc4D2.fieldOrderNorm_le_of_pointwise j D f C hC
  intro d p hp
  obtain ⟨a, b, hab, _, he⟩ := SmallSet2.loc4S_wordCanonical hu hcl j hf d
  have he' := he hp
  dsimp only at he'
  rw [he']
  exact h a b hab p hp

/-- Graph node LOC4-TAME: the landed Leibniz rule in
exact-order seminorm form, for arbitrary nonnegative derivative bound families. -/
theorem orderNorm_mul_le {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {j : ℕ} {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ j f D) (hg : ContDiffOn ℝ j g D) (A B : ℕ → ℝ)
    (hA0 : ∀ i, 0 ≤ A i) (hB0 : ∀ i, 0 ≤ B i)
    (hA : ∀ a b, a + b ≤ j → ∀ p ∈ D, |(partialU D)^[a] ((partialV D)^[b] f) p| ≤ A (a + b))
    (hB : ∀ a b, a + b ≤ j → ∀ p ∈ D, |(partialU D)^[a] ((partialV D)^[b] g) p| ≤ B (a + b)) :
    fieldOrderNorm j D (fun p => f p * g p) ≤
      ∑ i ∈ range (j + 1), (j.choose i : ℝ) * A i * B (j - i) := by
  apply orderNorm_le_of_mixed hu hcl (hf.mul hg)
  · exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA0 i)) (hB0 _)
  · exact loc4Prod_leibniz hu j hf hg A B hA hB

/-- Graph node LOC4-TAME: the exact-order seminorm is subadditive. -/
theorem orderNorm_add_le {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {j : ℕ} {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ j f D) (hg : ContDiffOn ℝ j g D) :
    fieldOrderNorm j D (fun p => f p + g p) ≤ fieldOrderNorm j D f + fieldOrderNorm j D g := by
  apply Loc4D2.fieldOrderNorm_le_of_pointwise
  · exact add_nonneg (fieldOrderNorm_nonneg _ _ _) (fieldOrderNorm_nonneg _ _ _)
  · intro d p hp
    rw [fieldPartial_add hu hf hg hp d]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_fieldPartial_le_orderNorm hD hu hf hp d) (abs_fieldPartial_le_orderNorm hD hu hg hp d))

/-- Graph node LOC4-TAME: scalar multiplication of the exact-order seminorm. -/
theorem orderNorm_const_mul_le {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {j : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ j f D) (c : ℝ) :
    fieldOrderNorm j D (fun p => c * f p) ≤ |c| * fieldOrderNorm j D f := by
  apply Loc4D2.fieldOrderNorm_le_of_pointwise
  · exact mul_nonneg (abs_nonneg _) (fieldOrderNorm_nonneg _ _ _)
  · intro d p hp
    rw [fieldPartial_const_mul hu hf c hp d, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_fieldPartial_le_orderNorm hD hu hf hp d) (abs_nonneg c)

/-- Graph node LOC4-TAME: a coordinate derivative
shifts the order of its source seminorm by one. -/
theorem orderNorm_pd_le {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {j : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (j + 1 : ℕ) f D) (e : Bool) :
    fieldOrderNorm j D (pd D e f) ≤ fieldOrderNorm (j + 1) D f := by
  apply Loc4D2.fieldOrderNorm_le_of_pointwise
  · exact fieldOrderNorm_nonneg _ _ _
  · intro d p hp
    have he' : fieldPartial j D (pd D e f) p d =
        fieldPartial (j + 1) D f p (Fin.snoc d (if e then 0 else 1)) := by
      cases e
      · exact fieldPartial_partialV hu hf hp d
      · change fieldPartial j D (partialU D f) p d = _
        rw [partialU_eq_dirD]
        simpa [coordDir] using (fieldPartial_succ_right hu hf hp (Fin.snoc d 0)).symm
    rw [he']
    exact abs_fieldPartial_le_orderNorm hD hu hf hp _

/-- Graph node LOC4-TAME: subtraction costs the sum
of the exact-order seminorms. -/
theorem orderNorm_sub_le {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {j : ℕ} {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ j f D) (hg : ContDiffOn ℝ j g D) :
    fieldOrderNorm j D (fun p => f p - g p) ≤ fieldOrderNorm j D f + fieldOrderNorm j D g := by
  have hn := orderNorm_const_mul_le hD hu hg (-1)
  have ha := orderNorm_add_le hD hu hf (contDiffOn_const.mul hg :
    ContDiffOn ℝ j (fun p => (-1 : ℝ) * g p) D)
  simp only [neg_mul, one_mul, abs_neg, abs_one] at hn ha
  simpa only [sub_eq_add_neg] using ha.trans (add_le_add le_rfl hn)

/-- Graph node LOC4-TAME: constant derivative bounds
in the binomial product estimate sum to 2^j. -/
theorem choose_sum_real (j : ℕ) : ∑ i ∈ range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
  exact_mod_cast Nat.sum_range_choose j

/-- Graph node LOC4-TAME: product estimate when both
factors have uniform lower-order derivative bounds. -/
theorem orderNorm_mul_uniform {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {j : ℕ} {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ j f D) (hg : ContDiffOn ℝ j g D) {A B : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ a b, a + b ≤ j → ∀ p ∈ D, |(partialU D)^[a] ((partialV D)^[b] f) p| ≤ A)
    (hB : ∀ a b, a + b ≤ j → ∀ p ∈ D, |(partialU D)^[a] ((partialV D)^[b] g) p| ≤ B) :
    fieldOrderNorm j D (fun p => f p * g p) ≤ 2 ^ j * A * B := by
  have h := orderNorm_mul_le hu hcl hf hg (fun _ => A) (fun _ => B)
    (fun _ => hA0) (fun _ => hB0) hA hB
  simpa only [← sum_mul, choose_sum_real] using h

end CriticalCollapse.Loc4Tame157
