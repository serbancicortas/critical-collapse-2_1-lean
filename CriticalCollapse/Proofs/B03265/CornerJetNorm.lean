module

public import CriticalCollapse.Proofs.Loc4Tame157.Norms

@[expose] public section
namespace CriticalCollapse.B03265
open Set _root_.CriticalCollapse.Inv Loc4Tame157

/-- Graph node BNC09-03, C^k norm assembly:
canonical within-domain coordinate bounds control the actual landed
C^k norm, by the proved symmetry of all coordinate derivative words. -/
theorem bnc0903_ckNorm_of_canonical {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a b : ℕ, a+b ≤ n → ∀ p ∈ D,
      |((partialU D)^[a] ((partialV D)^[b] f)) p| ≤ C) :
    fieldCkNorm n D f ≤ C := by
  apply Real.sSup_le _ hC
  rintro z ⟨j,hj,d,p,hp,rfl⟩
  obtain ⟨a,b,hab,_,he⟩ := SmallSet2.loc4S_wordCanonical hD hcl j
    (hf.of_le (by exact_mod_cast hj)) d
  have he' := he hp
  dsimp only at he'
  rw [he']
  exact hbound a b (by omega) p hp

/-- Graph node BNC09-03, C² norm assembly:
value, first jets and three canonical second jets suffice for the source
closed-domain C² norm. -/
theorem bnc0903_c2Norm_bound {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ p ∈ D, |f p| ≤ C ∧ |partialU D f p| ≤ C ∧ |partialV D f p| ≤ C ∧
      |partialU D (partialU D f) p| ≤ C ∧ |partialU D (partialV D f) p| ≤ C ∧
      |partialV D (partialV D f) p| ≤ C) : fieldCkNorm 2 D f ≤ C := by
  apply bnc0903_ckNorm_of_canonical hD hcl (n := 2) hf hC
  intro a b hab p hp
  change a+b ≤ (2:ℕ) at hab
  have ha : a ≤ (2:ℕ) := by omega
  have hbmax : b ≤ (2:ℕ) := by omega
  have hh := hb p hp
  interval_cases a <;> interval_cases b <;>
    simp_all [Function.iterate_succ_apply',Function.iterate_zero,id_eq]

/-- Graph node BNC09-03, C³ radius norm assembly:
the ten canonical radius jets give the complete closed-domain C³ norm. -/
theorem bnc0903_c3Norm_bound {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ p ∈ D, |f p| ≤ C ∧ |partialU D f p| ≤ C ∧ |partialV D f p| ≤ C ∧
      |partialU D (partialU D f) p| ≤ C ∧ |partialU D (partialV D f) p| ≤ C ∧
      |partialV D (partialV D f) p| ≤ C ∧
      |partialU D (partialU D (partialU D f)) p| ≤ C ∧
      |partialU D (partialU D (partialV D f)) p| ≤ C ∧
      |partialU D (partialV D (partialV D f)) p| ≤ C ∧
      |partialV D (partialV D (partialV D f)) p| ≤ C) : fieldCkNorm 3 D f ≤ C := by
  apply bnc0903_ckNorm_of_canonical hD hcl (n := 3) hf hC
  intro a b hab p hp
  change a+b ≤ (3:ℕ) at hab
  have ha : a ≤ (3:ℕ) := by omega
  have hbmax : b ≤ (3:ℕ) := by omega
  have hh := hb p hp
  interval_cases a <;> interval_cases b <;>
    simp_all [Function.iterate_succ_apply',Function.iterate_zero,id_eq]

end CriticalCollapse.B03265
