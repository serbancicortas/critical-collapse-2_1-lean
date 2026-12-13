module

public import CriticalCollapse.Proofs.P51x289.Geometry

@[expose] public section
namespace CriticalCollapse.P51x289
open Set

/-- Graph node P51E3 (P51-E3-ROWS L255–268): enlarging a positive
comparison constant preserves both sides of a two-sided row. -/
theorem twoSided_mono {A B t z : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (ht : 0 ≤ t) (h : A⁻¹*t ≤ z ∧ z ≤ A*t) : B⁻¹*t ≤ z ∧ z ≤ B*t :=
  ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hA hAB) ht).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right hAB ht)⟩

/-- Graph node P51E3 (P51-E3-ROWS L51–81, L255–268): direct assembly
of H1–H13 from its five open predecessors. One comparison constant is
chosen before the domain, fields and point; K4 is combined over its finite
source index range. This intermediate exports the quantitative rows;
classical existence of the top mixed jets is exported separately by p51e3Mix. -/
theorem p51e3_rows_of_inputs (n k : ℕ) (κ C_B K₉ K₁₁ K₁₃ : ℝ) (K₄ : ℕ → ℝ)
    (hC_B : 1 ≤ C_B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ uIn V₀ : ℝ, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let D := exterior uIn V₀
    let I := Ico uIn 0
    let w := Elem.b0c n^2+1
    (hP51E3Base : ∀ p ∈ D,
      (C_B⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_B*|Real.log (-p.1)|) ∧
      (C_B⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C_B*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C_B*|p.1|^((j:ℝ)*w)) ∧
      |r p+p.1/2| ≤ C_B*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C_B*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C_B*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C_B*|p.1|^((i:ℝ)*w+1)) ∧
      (C_B⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C_B*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C_B*|p.1|^((j:ℝ)*w))) →
    (hP51E3H4 : ∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |Cm232.mixedV I D j φ p| ≤ K₄ j*|p.1|^((j:ℝ)*w-1)) →
    (hP51E3H9 : ∀ p ∈ D, ∀ i : ℕ, i ≤ k+1 →
      |Cm232.mixedV I D i r p| ≤ K₉*|p.1|^((i:ℝ)*w)) →
    (hP51E3H11 : ∀ p ∈ D,
      |partialU D Ω2 p| ≤ K₁₁*|p.1|^(w-2)) →
    (hP51E3H13 : ∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤ K₁₃*|p.1|^((j:ℝ)*w-1)) →
    ∀ p ∈ D,
      (C⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C*|Real.log (-p.1)|) ∧
      (C⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j φ p| ≤ C*|p.1|^((j:ℝ)*w-1)) ∧
      |r p+p.1/2| ≤ C*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C*|p.1|^((i:ℝ)*w+1)) ∧
      (∀ i : ℕ, i ≤ k+1 → |Cm232.mixedV I D i r p| ≤ C*|p.1|^((i:ℝ)*w)) ∧
      (C⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C*|p.1|^(w-1)) ∧
      |partialU D Ω2 p| ≤ C*|p.1|^(w-2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤ C*|p.1|^((j:ℝ)*w-1)) := by
  let S := ∑ j ∈ Finset.range (k+1), |K₄ j|
  let C := C_B+S+|K₉|+|K₁₁|+|K₁₃|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j hj => abs_nonneg _)
  have hBC : C_B ≤ C := by dsimp [C]; linarith [abs_nonneg K₉,abs_nonneg K₁₁,abs_nonneg K₁₃]
  have h9C : K₉ ≤ C := by dsimp [C]; linarith [le_abs_self K₉,abs_nonneg K₁₁,abs_nonneg K₁₃]
  have h11C : K₁₁ ≤ C := by dsimp [C]; linarith [le_abs_self K₁₁,abs_nonneg K₉,abs_nonneg K₁₃]
  have h13C : K₁₃ ≤ C := by dsimp [C]; linarith [le_abs_self K₁₃,abs_nonneg K₉,abs_nonneg K₁₁]
  have h4C : ∀ j ≤ k, K₄ j ≤ C := by
    intro j hj
    have hjS : |K₄ j| ≤ S := Finset.single_le_sum
      (fun j hj => abs_nonneg (K₄ j)) (Finset.mem_range.mpr (by omega))
    dsimp [C]
    linarith [le_abs_self (K₄ j),abs_nonneg K₉,abs_nonneg K₁₁,abs_nonneg K₁₃]
  refine ⟨C,hC_B.trans hBC,?_⟩
  intro uIn V₀ Ω2 r φ
  dsimp only
  intro hBase h4 h9 h11 h13 p hp
  obtain ⟨h1,h2,h3,h5,h6,h7,h8,h10,h12⟩ := hBase p hp
  refine ⟨twoSided_mono (by linarith) hBC (abs_nonneg _) h1,
    twoSided_mono (by linarith) hBC (by positivity) h2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj hjk
    exact (h3 j hj hjk).trans (by gcongr)
  · intro j hj hjk
    exact (h4 p hp j hj hjk).trans (mul_le_mul_of_nonneg_right (h4C j hjk) (by positivity))
  · exact h5.trans (by gcongr)
  · exact h6.trans (by gcongr)
  · exact h7.trans (by gcongr)
  · intro i hi
    exact (h8 i hi).trans (by gcongr)
  · intro i hi
    exact (h9 p hp i hi).trans (by gcongr)
  · exact twoSided_mono (by linarith) hBC (by positivity) h10
  · exact (h11 p hp).trans (by gcongr)
  · intro j hj hjk
    exact (h12 j hj hjk).trans (by gcongr)
  · intro j hj hjk
    exact (h13 p hp j hj hjk).trans (by gcongr)

end CriticalCollapse.P51x289
