module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Filter Topology MeasureTheory

/-- Analytic quotient rule for Graph node GT-CONT-N52: on a closed rectangle, a function vanishing on V=0 whose
within-V derivative is jointly continuous has a jointly continuous quotient
extension. Its boundary value is the derivative, including at both corners.
This supplies the two-variable step missing from the older fixed-u helpers;
the actual mixed derivatives must still be extracted from the full inputs. -/
theorem gtContN52_jointQuotient {f g : ℝ × ℝ → ℝ} {a b V0 : ℝ}
    (hab : a ≤ b) (hV0 : 0 < V0)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 V0))
    (hf0 : ∀ u ∈ Icc a b, f (u,0)=0)
    (hder : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (fun W => f (u,W)) (g (u,V)) (Icc 0 V0) V) :
    ∃ q : ℝ × ℝ → ℝ, Continuous q ∧
      (∀ p ∈ Icc a b ×ˢ Icc 0 V0, 0 < p.2 → q p = f p / p.2) ∧
      (∀ u ∈ Icc a b, q (u,0)=g (u,0)) := by
  let clip := fun p : ℝ × ℝ => (min b (max a p.1),min V0 (max 0 p.2))
  have hclip : ∀ p, clip p ∈ Icc a b ×ˢ Icc 0 V0 := by
    intro p
    exact ⟨⟨le_min hab (le_max_left _ _),min_le_left _ _⟩,
      ⟨le_min hV0.le (le_max_left _ _),min_le_left _ _⟩⟩
  have hfix : ∀ p ∈ Icc a b ×ˢ Icc 0 V0, clip p=p := by
    intro p hp
    apply Prod.ext
    · dsimp only [clip]
      rw [max_eq_right hp.1.1,min_eq_right hp.1.2]
    · dsimp only [clip]
      rw [max_eq_right hp.2.1,min_eq_right hp.2.2]
  have hc : Continuous clip := by dsimp [clip]; fun_prop
  let G := g ∘ clip
  have hG : Continuous G := hg.comp_continuous hc hclip
  have hGeq : ∀ p ∈ Icc a b ×ˢ Icc 0 V0, G p=g p := by
    intro p hp
    change g (clip p)=g p
    rw [hfix p hp]
  let q := fun p : ℝ × ℝ => ∫ t in (0:ℝ)..1, G (p.1,t*p.2)
  have hq : Continuous q :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : ℝ × ℝ => fun t : ℝ => G (p.1,t*p.2)) (by fun_prop) 0 1
  refine ⟨q,hq,?_,?_⟩
  · intro p hp hpV
    have hgRow : ContinuousOn (fun V => g (p.1,V)) (Icc 0 V0) :=
      hg.comp (by fun_prop) (fun V hV => ⟨hp.1,hV⟩)
    have hfRow : ContinuousOn (fun V => f (p.1,V)) (Icc 0 V0) :=
      fun V hV => (hder p.1 hp.1 V hV).continuousWithinAt
    have hi : IntervalIntegrable (fun V => g (p.1,V)) volume 0 p.2 :=
      (hgRow.mono (Icc_subset_Icc le_rfl hp.2.2)).intervalIntegrable_of_Icc hpV.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpV.le
      (hfRow.mono (Icc_subset_Icc le_rfl hp.2.2))
      (fun V hV => (hder p.1 hp.1 V ⟨hV.1.le,hV.2.le.trans hp.2.2⟩).hasDerivAt
        (Icc_mem_nhds hV.1 (hV.2.trans_le hp.2.2))) hi
    rw [hf0 p.1 hp.1,sub_zero] at hftc
    have heq : q p = ∫ t in (0:ℝ)..1, g (p.1,t*p.2) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact hGeq _ ⟨hp.1,⟨mul_nonneg ht.1 hpV.le,
        (mul_le_mul_of_nonneg_right ht.2 hpV.le).trans (by simpa using hp.2.2)⟩⟩
    rw [heq,intervalIntegral.integral_comp_mul_right (fun W => g (p.1,W)) hpV.ne']
    simp only [zero_mul,one_mul,smul_eq_mul]
    rw [hftc]
    exact mul_comm _ _ |>.trans (div_eq_mul_inv (f p) p.2).symm
  · intro u hu
    change (∫ t in (0:ℝ)..1, G (u,t*0))=g (u,0)
    simp only [mul_zero,intervalIntegral.integral_const,sub_zero,one_smul]
    exact hGeq _ ⟨hu,⟨le_rfl,hV0.le⟩⟩

end CriticalCollapse.MiscBGA
