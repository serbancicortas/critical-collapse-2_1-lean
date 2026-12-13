module

public import CriticalCollapse.Proofs.Pers259.ConeTrace
public import CriticalCollapse.Proofs.Gc217.HolderTools

@[expose] public section
namespace CriticalCollapse.Pers259
open Set ZClass CextO2
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-open, O3: ordinary
Hölder bounds of one function on overlapping closed intervals glue to a finite bound on their union. -/
theorem holderSemi1_glue {a b c d β : ℝ} {f : ℝ → ℝ}
    (hβ : 0 ≤ β) (hac : a ≤ c) (hcb : c < b) (hbd : b ≤ d)
    (h1 : holderSemi1 β (Icc a b) f < ⊤) (h2 : holderSemi1 β (Icc c d) f < ⊤) :
    holderSemi1 β (Icc a d) f < ⊤ := by
  let H1 := (holderSemi1 β (Icc a b) f).toReal
  let H2 := (holderSemi1 β (Icc c d) f).toReal
  have hH1 : 0 ≤ H1 := ENNReal.toReal_nonneg
  have hH2 : 0 ≤ H2 := ENNReal.toReal_nonneg
  have hpair : ∀ x ∈ Icc a d, ∀ y ∈ Icc a d, x ≤ y →
      |f x-f y| ≤ (H1+H2)*|x-y|^β := by
    intro x hx y hy hxy
    by_cases hyb : y ≤ b
    · exact (Gc217.pair_of_holderSemi1 h1.ne ⟨hx.1,hxy.trans hyb⟩ ⟨hy.1,hyb⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hH2) (Real.rpow_nonneg (abs_nonneg _) _))
    by_cases hcx : c ≤ x
    · exact (Gc217.pair_of_holderSemi1 h2.ne ⟨hcx,hx.2⟩ ⟨hcx.trans hxy,hy.2⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hH1) (Real.rpow_nonneg (abs_nonneg _) _))
    have hxb : x ≤ b := (le_of_not_ge hcx).trans hcb.le
    have hcy : c ≤ y := hcb.le.trans (le_of_not_ge hyb)
    have hmid1 := Gc217.pair_of_holderSemi1 h1.ne ⟨hx.1,hxb⟩ ⟨hac,hcb.le⟩
    have hmid2 := Gc217.pair_of_holderSemi1 h2.ne ⟨le_rfl,hcb.le.trans hbd⟩ ⟨hcy,hy.2⟩
    have hdist1 : |x-c| ≤ |x-y| := by
      rw [abs_of_nonpos (by linarith : x-c ≤ 0),abs_of_nonpos (by linarith : x-y ≤ 0)]
      linarith
    have hdist2 : |c-y| ≤ |x-y| := by
      rw [abs_of_nonpos (by linarith : c-y ≤ 0),abs_of_nonpos (by linarith : x-y ≤ 0)]
      linarith
    calc |f x-f y| ≤ |f x-f c|+|f c-f y| := by
          simpa only [sub_add_sub_cancel] using abs_add_le (f x-f c) (f c-f y)
      _ ≤ H1*|x-c|^β+H2*|c-y|^β := add_le_add hmid1 hmid2
      _ ≤ H1*|x-y|^β+H2*|x-y|^β := add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist1 hβ) hH1)
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist2 hβ) hH2)
      _ = _ := by ring
  apply (holderSemi1_le_of_pair_bound (C := H1+H2) ?_).trans_lt ENNReal.ofReal_lt_top
  intro x hx y hy _
  rcases le_total x y with h | h
  · exact hpair x hx y hy h
  · simpa only [abs_sub_comm] using hpair y hy x hx h

/-- Graph node GT-CT-PERS-L#J-open, O3: restriction
of a Hölder function, with an explicit equality of its restricted presentation. -/
theorem holderSemi1_mono_congr {I J : Set ℝ} {f g : ℝ → ℝ} (hIJ : I ⊆ J)
    (he : EqOn f g I) (β : ℝ) : holderSemi1 β I f ≤ holderSemi1 β J g := by
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => ?_
  rw [he hx,he hy]
  exact le_iSup₂_of_le x (hIJ hx) (le_iSup₂_of_le y (hIJ hy) (le_iSup_of_le hxy le_rfl))

end CriticalCollapse.Pers259
