module

public import CriticalCollapse.Proofs.Loc4Tame157.Main
public import CriticalCollapse.Proofs.Loc4Tame157.InvWidth

@[expose] public section
namespace CriticalCollapse.Loc4Inv163
open Set Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4D3 _root_.CriticalCollapse.Inv

/-- Graph node LOC4-INV: order-0 pointwise bounds give the order-0 seminorm. -/
theorem orderNorm0_le {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {f : ℝ × ℝ → ℝ} {C : ℝ} (hf : ContDiffOn ℝ 0 f D)
    (hC : 0 ≤ C) (h : ∀ p ∈ D, |f p| ≤ C) : fieldOrderNorm 0 D f ≤ C := by
  apply orderNorm_le_of_mixed hu hcl hf hC
  intro a b hab p hp
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
  simpa using h p hp

/-- Graph node LOC4-INV: ordered first derivative bounds give the order-1 seminorm. -/
theorem orderNorm1_le {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {f : ℝ × ℝ → ℝ} {C : ℝ} (hf : ContDiffOn ℝ 1 f D)
    (hC : 0 ≤ C) (h : ∀ p ∈ D, ∀ d : Bool, |pd D d f p| ≤ C) : fieldOrderNorm 1 D f ≤ C := by
  apply orderNorm_le_of_mixed hu hcl hf hC
  intro a b hab p hp
  rcases (by omega : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [pd] using h p hp true
  · simpa [pd] using h p hp false

/-- Graph node LOC4-INV: ordered second derivative bounds give the order-2 seminorm. -/
theorem orderNorm2_le {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {f : ℝ × ℝ → ℝ} {C : ℝ} (hf : ContDiffOn ℝ 2 f D)
    (hC : 0 ≤ C) (h : ∀ p ∈ D, ∀ d₁ d₂ : Bool, |pd D d₁ (pd D d₂ f) p| ≤ C) :
    fieldOrderNorm 2 D f ≤ C := by
  apply orderNorm_le_of_mixed (j := 2) hu hcl (by exact_mod_cast hf) hC
  intro a b hab p hp
  rcases (by omega : (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [pd] using h p hp true true
  · simpa [pd] using h p hp true false
  · simpa [pd] using h p hp false false

/-- Graph node LOC4-INV: ordered third derivative bounds give the order-3 seminorm. -/
theorem orderNorm3_le {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {f : ℝ × ℝ → ℝ} {C : ℝ} (hf : ContDiffOn ℝ 3 f D)
    (hC : 0 ≤ C) (h : ∀ p ∈ D, ∀ d₁ d₂ d₃ : Bool, |pd D d₁ (pd D d₂ (pd D d₃ f)) p| ≤ C) :
    fieldOrderNorm 3 D f ≤ C := by
  apply orderNorm_le_of_mixed (j := 3) hu hcl (by exact_mod_cast hf) hC
  intro a b hab p hp
  rcases (by omega : (a = 3 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 3)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [pd] using h p hp true true true
  · simpa [pd] using h p hp true true false
  · simpa [pd] using h p hp true false false
  · simpa [pd] using h p hp false false false

/-- Graph node LOC4-INV: the maximum C^k norm is bounded by bounds on all
exact-order seminorms through order k. -/
theorem ckNorm_le {D : Set (ℝ × ℝ)} (hc : IsCompact D) (hu : UniqueDiffOn ℝ D) {k : ℕ}
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f D) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n ≤ k, fieldOrderNorm n D f ≤ C) : fieldCkNorm k D f ≤ C := by
  apply Real.sSup_le _ hC
  rintro z ⟨n, hn, d, p, hp, rfl⟩
  exact (abs_fieldPartial_le_orderNorm hc hu (hf.of_le (by exact_mod_cast hn)) hp d).trans (h n hn)

/-- Graph node LOC4-INV: the LOC4-BALL table `𝔫₂(X) ≤ M+1`, repackaged
as exact-order seminorm bounds at orders `≤ 3` for r and `≤ 2` for ω, φ. -/
theorem lowOrder_of_ball {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} {X : Triple} (hδ : 0 < δ)
    (hΛ : Λ < 0) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    (hδ1 : δ ≤ min 1 (Real.sqrt (2 * M))⁻¹) (hX : X ∈ gtCt14Ball Λ t₀ δ F M) :
    (∀ i ≤ 3, fieldOrderNorm i (deltaJ t₀ δ) X.1 ≤ M + 1) ∧
    (∀ i ≤ 2, fieldOrderNorm i (deltaJ t₀ δ) X.2.1 ≤ M + 1) ∧
    (∀ i ≤ 2, fieldOrderNorm i (deltaJ t₀ δ) X.2.2 ≤ M + 1) := by
  have hb := (Loc4Ball156.loc4Ball hΛ hF hM hδ1 hX).2.2.2.2.2.2.2
  obtain ⟨hM1, hr, hω, hφ⟩ := hb
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hcl := subset_closure_interior_deltaJ t₀ hδ
  have hC : 0 ≤ M + 1 := by linarith
  obtain ⟨hr3, hω2, hφ2⟩ := hX.1
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · interval_cases i
    · exact orderNorm0_le hu hcl (hr3.of_le (by norm_num)) hC fun p hp => (hr p hp).1
    · exact orderNorm1_le hu hcl (hr3.of_le (by norm_num)) hC fun p hp => (hr p hp).2.1
    · exact orderNorm2_le hu hcl (hr3.of_le (by norm_num)) hC fun p hp => (hr p hp).2.2.1
    · exact orderNorm3_le hu hcl hr3 hC fun p hp => (hr p hp).2.2.2
  · interval_cases i
    · exact orderNorm0_le hu hcl (hω2.of_le (by norm_num)) hC fun p hp => (hω p hp).1
    · exact orderNorm1_le hu hcl (hω2.of_le (by norm_num)) hC fun p hp => (hω p hp).2.1
    · exact orderNorm2_le hu hcl hω2 hC fun p hp => (hω p hp).2.2
  · interval_cases i
    · exact orderNorm0_le hu hcl (hφ2.of_le (by norm_num)) hC fun p hp => (hφ p hp).1
    · exact orderNorm1_le hu hcl (hφ2.of_le (by norm_num)) hC fun p hp => (hφ p hp).2.1
    · exact orderNorm2_le hu hcl hφ2 hC fun p hp => (hφ p hp).2.2

/-- Graph node LOC4-INV: the lower norm 𝔫_n(X) is bounded by L once
the orders `≤ 3` (r) and `≤ 2` (ω, φ) are, and the top triple seminorms of orders 3..n are. -/
theorem lowerNorm_le {t₀ δ L : ℝ} (hδ : 0 < δ) {n : ℕ} {X : Triple}
    (hr : ContDiffOn ℝ (n + 1 : ℕ) X.1 (deltaJ t₀ δ))
    (hω : ContDiffOn ℝ n X.2.1 (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ n X.2.2 (deltaJ t₀ δ)) (hL1 : 1 ≤ L)
    (hlr : ∀ i ≤ 3, fieldOrderNorm i (deltaJ t₀ δ) X.1 ≤ L)
    (hlω : ∀ i ≤ 2, fieldOrderNorm i (deltaJ t₀ δ) X.2.1 ≤ L)
    (hlφ : ∀ i ≤ 2, fieldOrderNorm i (deltaJ t₀ δ) X.2.2 ≤ L)
    (htop : ∀ i, 3 ≤ i → i ≤ n → topTripleNorm i (deltaJ t₀ δ) X ≤ L) :
    lowerTripleNorm n (deltaJ t₀ δ) X ≤ L := by
  have hc := isCompact_deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hL0 : 0 ≤ L := by linarith
  rw [lowerTripleNorm_le_iff]
  refine ⟨hL1, ckNorm_le hc hu hr hL0 fun i hi => ?_, ckNorm_le hc hu hω hL0 fun i hi => ?_,
    ckNorm_le hc hu hφ hL0 fun i hi => ?_⟩
  · by_cases h3 : i ≤ 3
    · exact hlr i h3
    · have := htop (i - 1) (by omega) (by omega)
      have h2 : i - 1 + 1 = i := by omega
      unfold topTripleNorm at this
      rw [h2] at this
      linarith [fieldOrderNorm_nonneg (i - 1) (deltaJ t₀ δ) X.2.1,
        fieldOrderNorm_nonneg (i - 1) (deltaJ t₀ δ) X.2.2]
  · by_cases h3 : i ≤ 2
    · exact hlω i h3
    · have := htop i (by omega) hi
      unfold topTripleNorm at this
      linarith [fieldOrderNorm_nonneg (i + 1) (deltaJ t₀ δ) X.1,
        fieldOrderNorm_nonneg i (deltaJ t₀ δ) X.2.2]
  · by_cases h3 : i ≤ 2
    · exact hlφ i h3
    · have := htop i (by omega) hi
      unfold topTripleNorm at this
      linarith [fieldOrderNorm_nonneg (i + 1) (deltaJ t₀ δ) X.1,
        fieldOrderNorm_nonneg i (deltaJ t₀ δ) X.2.1]

end CriticalCollapse.Loc4Inv163
