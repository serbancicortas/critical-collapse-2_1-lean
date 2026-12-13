module

public import CriticalCollapse.Proofs.CextO2.Monotonicity
public import CriticalCollapse.Proofs.ZClass.Z4

@[expose] public section

namespace CriticalCollapse.CextO3

open Set ZClass
open scoped ENNReal

/-- Graph node GT-CT-PERS-L, unweighted part of GLUE
: a convex union of three
closed convex pieces has Holder seminorm at most three times the largest
piece seminorm. No finiteness assumption is needed. -/
theorem holderSemi_threePiece {β : ℝ} (hβ : 0 ≤ β)
    (A B C : Set (ℝ × ℝ)) (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (cA : Convex ℝ A) (cB : Convex ℝ B) (cC : Convex ℝ C)
    (cU : Convex ℝ (A ∪ B ∪ C)) (f : ℝ × ℝ → ℝ) :
    holderSemi β (A ∪ B ∪ C) f ≤
      3 * max (holderSemi β A f) (max (holderSemi β B f) (holderSemi β C f)) := by
  let M := max (holderSemi β A f) (max (holderSemi β B f) (holderSemi β C f))
  by_cases hM : M = ⊤
  · change _ ≤ 3 * M
    rw [hM, ENNReal.mul_top (by norm_num)]
    exact le_top
  let m := M.toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have piece (S : Set (ℝ × ℝ)) (hS : holderSemi β S f ≤ M)
      {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S) :
      |f x - f y| ≤ m * zDist x y ^ β := by
    have hfin := ne_top_of_le_ne_top hM hS
    exact (abs_sub_le_holderSemi hfin hx hy).trans
      (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hM hS)
        (Real.rpow_nonneg (zDist_nonneg x y) β))
  have hbnd : holderSemi β (A ∪ B ∪ C) f ≤ ENNReal.ofReal (3*m) := by
    apply holderSemi_le_ofReal
    intro x hx y hy _
    let P := {t : ℝ | t ∈ Icc 0 1 ∧ segPt x y t ∈ A}
    let Q := {t : ℝ | t ∈ Icc 0 1 ∧ segPt x y t ∈ B}
    let S := {t : ℝ | t ∈ Icc 0 1 ∧ segPt x y t ∈ C}
    have hcov : Icc (0:ℝ) 1 ⊆ P ∪ Q ∪ S := by
      intro t ht
      rcases cU.add_smul_sub_mem hx hy ht with (ha | hb) | hc
      · exact Or.inl (Or.inl ⟨ht,ha⟩)
      · exact Or.inl (Or.inr ⟨ht,hb⟩)
      · exact Or.inr ⟨ht,hc⟩
    obtain ⟨t₁,t₂,ht₁,ht₁₂,ht₂,h₁,h₂,h₃⟩ := chain3 P Q S
      (segPt_preimage_closed x y hA) (segPt_preimage_closed x y hB)
      (segPt_preimage_closed x y hC) (segPt_preimage_ordConnected cA)
      (segPt_preimage_ordConnected cB) (segPt_preimage_ordConnected cC)
      (fun _ ht => ht.1) (fun _ ht => ht.1) (fun _ ht => ht.1) hcov
    have seg (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
        (hs : SamePiece P Q S a b) :
        |f (segPt x y a) - f (segPt x y b)| ≤ m * zDist x y ^ β := by
      have hh : |f (segPt x y a) - f (segPt x y b)| ≤
          m * zDist (segPt x y a) (segPt x y b) ^ β := by
        rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact piece A (le_max_left _ _) ha.2 hb.2
        · exact piece B ((le_max_left _ _).trans (le_max_right _ _)) ha.2 hb.2
        · exact piece C ((le_max_right _ _).trans (le_max_right _ _)) ha.2 hb.2
      apply hh.trans
      apply mul_le_mul_of_nonneg_left _ hm
      apply Real.rpow_le_rpow (zDist_nonneg _ _) _ hβ
      rw [zDist_segPt, abs_of_nonneg (sub_nonneg.mpr hab)]
      nlinarith [zDist_nonneg x y]
    have e₁ := seg 0 t₁ le_rfl ht₁ (by linarith) h₁
    have e₂ := seg t₁ t₂ ht₁ ht₁₂ ht₂ h₂
    have e₃ := seg t₂ 1 (by linarith) ht₂ le_rfl h₃
    rw [segPt_zero] at e₁
    rw [segPt_one] at e₃
    have htri₁ := abs_sub_le (f x) (f (segPt x y t₁)) (f y)
    have htri₂ := abs_sub_le (f (segPt x y t₁)) (f (segPt x y t₂)) (f y)
    linarith
  calc _ ≤ ENNReal.ofReal (3*m) := hbnd
    _ = 3*M := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hM]
      norm_num

end CriticalCollapse.CextO3
