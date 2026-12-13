module

public import CriticalCollapse.Proofs.B0ChainA.Hyp51Assembly
public import CriticalCollapse.Proofs.B0ChainA.ExtensionUniqueness

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 B0.Hyp51 Elem

/-- Graph nodes B0-HYP51, B0-JET and B0-SOL (BRANCH-ZERO L.197-220):
ALL H1-H13 transfer between equal source fields on the SAME frozen derivative
domain, including the high V-derivatives of mixed sources. No extra smoothness
or high-jet equality is assumed. -/
theorem hyp51_rows_congr {n : ℕ} {Λ uIn CH : ℝ}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hO : EqOn Ω Ω' (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn))
    (hR : EqOn r r' (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn))
    (hP : EqOn φ φ' (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn))
    (hRows :
      let Dminus := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
      let c := b0c n
      let α := b0alpha n
      let lΩ : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
      (∀ u ∈ Set.Ico uIn 0,
          -- `phi on C0-` (L.1839)
          CH⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧ |φ (u, 0)| ≤ CH * |Real.log (-u)| ∧
          CH⁻¹ * |u|⁻¹ ≤ |partialU Dminus φ (u, 0)| ∧
          |partialU Dminus φ (u, 0)| ≤ CH * |u|⁻¹ ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] φ) (u, 0)| ≤ CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus φ))) (u, 0)| ≤
              CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
          -- `r on C0-` (L.1840)
          |r (u, 0) - -u / 2| ≤ CH * |u| ^ (c ^ 2 + 2) ∧
          |partialU Dminus r (u, 0) + 1 / 2| ≤ CH * |u| ^ (c ^ 2 + 1) ∧
          |partialV Dminus r (u, 0) - (kappaLN n (b0c n) Λ) / 2 * |u| ^ (c ^ 2 + 2)| ≤
            CH * (|(kappaLN n (b0c n) Λ) / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
          -- `der r on C0-` (L.1841)
          (∀ i : ℕ, i ≤ 3 + 1 →
            |((partialV Dminus)^[i] r) (u, 0)| ≤ CH * |u| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
          |partialU Dminus r (u, 0)| ≤ CH ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
            |((partialV Dminus)^[i - 1] (partialU Dminus (partialV Dminus r))) (u, 0)| ≤
              CH * |u| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
          -- `Omega on C0-` (L.1842)
          CH⁻¹ * |u| ^ (c ^ 2) ≤ Ω (u, 0) ∧ Ω (u, 0) ≤ CH * |u| ^ (c ^ 2) ∧
          |partialU Dminus Ω (u, 0)| ≤ CH * |u| ^ (c ^ 2 - 1) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] lΩ) (u, 0)| ≤ CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus lΩ))) (u, 0)| ≤
              CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)))) :
      let Dminus := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
      let c := b0c n
      let α := b0alpha n
      let lΩ : ℝ × ℝ → ℝ := fun p => Real.log (Ω' p)
      (∀ u ∈ Set.Ico uIn 0,
          -- `phi on C0-` (L.1839)
          CH⁻¹ * |Real.log (-u)| ≤ |φ' (u, 0)| ∧ |φ' (u, 0)| ≤ CH * |Real.log (-u)| ∧
          CH⁻¹ * |u|⁻¹ ≤ |partialU Dminus φ' (u, 0)| ∧
          |partialU Dminus φ' (u, 0)| ≤ CH * |u|⁻¹ ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] φ') (u, 0)| ≤ CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus φ'))) (u, 0)| ≤
              CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
          -- `r' on C0-` (L.1840)
          |r' (u, 0) - -u / 2| ≤ CH * |u| ^ (c ^ 2 + 2) ∧
          |partialU Dminus r' (u, 0) + 1 / 2| ≤ CH * |u| ^ (c ^ 2 + 1) ∧
          |partialV Dminus r' (u, 0) - (kappaLN n (b0c n) Λ) / 2 * |u| ^ (c ^ 2 + 2)| ≤
            CH * (|(kappaLN n (b0c n) Λ) / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
          -- `der r' on C0-` (L.1841)
          (∀ i : ℕ, i ≤ 3 + 1 →
            |((partialV Dminus)^[i] r') (u, 0)| ≤ CH * |u| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
          |partialU Dminus r' (u, 0)| ≤ CH ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
            |((partialV Dminus)^[i - 1] (partialU Dminus (partialV Dminus r'))) (u, 0)| ≤
              CH * |u| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
          -- `Omega on C0-` (L.1842)
          CH⁻¹ * |u| ^ (c ^ 2) ≤ Ω' (u, 0) ∧ Ω' (u, 0) ≤ CH * |u| ^ (c ^ 2) ∧
          |partialU Dminus Ω' (u, 0)| ≤ CH * |u| ^ (c ^ 2 - 1) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] lΩ) (u, 0)| ≤ CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus lΩ))) (u, 0)| ≤
              CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) := by
  dsimp only at hRows ⊢
  let D := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
  have eU {f g : ℝ × ℝ → ℝ} (he : EqOn f g D) : EqOn (partialU D f) (partialU D g) D :=
    fun _ hp => DoubleNull.partialU_congr he hp
  have eV {f g : ℝ × ℝ → ℝ} (he : EqOn f g D) : EqOn (partialV D f) (partialV D g) D :=
    fun _ hp => DoubleNull.partialV_congr he hp
  have ePure {f g : ℝ × ℝ → ℝ} (he : EqOn f g D) (j : ℕ) :
      EqOn ((partialV D)^[j] f) ((partialV D)^[j] g) D :=
    Calc.iterate_partialV_congr j he
  have eL : EqOn (fun p => Real.log (Ω p)) (fun p => Real.log (Ω' p)) D :=
    fun _ hp => congrArg Real.log (hO hp)
  intro u hu
  have hp : (u,0) ∈ D := Or.inr ⟨hu.1,hu.2,rfl⟩
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17⟩ := hRows u hu
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [← hP hp] using a1
  · simpa only [← hP hp] using a2
  · rw [← eU hP hp]
    exact a3
  · rw [← eU hP hp]
    exact a4
  · intro j hj hj3
    rw [← ePure hP j hp]
    exact a5 j hj hj3
  · intro j hj hj3
    rw [← ePure (eU (eV hP)) (j-1) hp]
    exact a6 j hj hj3
  · simpa only [← hR hp] using a7
  · rw [← eU hR hp]
    exact a8
  · rw [← eV hR hp]
    exact a9
  · intro i hi
    rw [← ePure hR i hp]
    exact a10 i hi
  · rw [← eU hR hp]
    exact a11
  · intro i hi hi4
    rw [← ePure (eU (eV hR)) (i-1) hp]
    exact a12 i hi hi4
  · simpa only [← hO hp] using a13
  · simpa only [← hO hp] using a14
  · rw [← eU hO hp]
    exact a15
  · intro j hj hj3
    rw [← ePure eL j hp]
    exact a16 j hj hj3
  · intro j hj hj3
    rw [← ePure (eU (eV eL)) (j-1) hp]
    exact a17 j hj hj3

end CriticalCollapse.B0ChainA
