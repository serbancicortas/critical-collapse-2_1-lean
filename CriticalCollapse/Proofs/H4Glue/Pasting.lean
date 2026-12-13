module

public import CriticalCollapse.Proofs.Upg277.WeakPasting
public import CriticalCollapse.Proofs.Upg277.SignedHolder
public import CriticalCollapse.Proofs.Upg277.ForwardSource

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory intervalIntegral CextO
open scoped ENNReal

/-- Graph node H4-GLUE#ac-pasting (H4-CHECK L253–260): the separate
Region II and exterior bounds give AC, the pointwise fourth jet as weak
derivative, L2, the sharp finite Lp range, and L-infinity for n at least
five. All conclusions are across zero; no measurability input is needed.
The hypotheses named after the two predecessors retain their one-sided
bounds, with constants chosen before the cone coordinate. -/
theorem h4Glue_acPasting_of_inputs {n : ℕ} {a b : ℝ} {g g4 : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b)
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Icc a b, x ≠ 0 → HasDerivWithinAt g (g4 x) (Icc a b) x)
    (hH4RII : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ico a 0,
      |g4 x| ≤ C*(1+|x|^(forwardHolderExponent n-1)))
    (hH4EXT : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ioc 0 b, |g4 x| ≤ C) :
    AbsolutelyContinuousOnInterval g a b ∧
    (∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ (Icc a b) → ψ a=0 → ψ b=0 →
      (∫ x in a..b, g x*derivWithin ψ (Icc a b) x) =
        -(∫ x in a..b, g4 x*ψ x)) ∧
    MemLp g4 2 (volume.restrict (Icc a b)) ∧
    (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 →
      MemLp g4 (ENNReal.ofReal p) (volume.restrict (Icc a b))) ∧
    (n≠4 → MemLp g4 ⊤ (volume.restrict (Icc a b))) := by
  obtain ⟨Cm,hCm,hm⟩ := hH4RII
  obtain ⟨Cp,hCp,hp⟩ := hH4EXT
  have hC : 0 ≤ Cm+Cp := add_nonneg hCm hCp
  have hmajor : ∀ x ∈ Icc a b, x ≠ 0 →
      |g4 x| ≤ (Cm+Cp)*(1+|x|^(forwardHolderExponent n-1)) := by
    intro x hx hx0
    by_cases hxneg : x < 0
    · exact (hm x ⟨hx.1,hxneg⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCp) (by positivity))
    · have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hxneg) (Ne.symm hx0)
      calc |g4 x| ≤ Cp := hp x ⟨hxpos,hx.2⟩
        _ ≤ Cm+Cp := le_add_of_nonneg_left hCm
        _ ≤ (Cm+Cp)*(1+|x|^(forwardHolderExponent n-1)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (show 1 ≤ 1+|x|^(forwardHolderExponent n-1) by exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)) hC
  have hd' : ∀ x ∈ Ioo a b, x ≠ 0 → HasDerivAt g (g4 x) x :=
    fun x hx hx0 => (hd x ⟨hx.1.le,hx.2.le⟩ hx0).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hsingular : ∀ x ∈ Icc a b, x ≠ 0 →
      |g4 x| ≤ (2*(Cm+Cp))*(1+|x|^(-(9/23:ℝ))) := by
    intro x hx hx0
    have hh := hmajor x hx hx0
    by_cases hn : n=4
    · have he : forwardHolderExponent n-1=-(9/23:ℝ) := by
        simp [forwardHolderExponent,hn]; norm_num
      rw [he] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have he : forwardHolderExponent n-1=0 := by simp [forwardHolderExponent,hn]
      rw [he,Real.rpow_zero] at hh
      calc |g4 x| ≤ 2*(Cm+Cp) := by linarith only [hh]
        _ ≤ (2*(Cm+Cp))*(1+|x|^(-(9/23:ℝ))) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (show 1 ≤ 1+|x|^(-(9/23:ℝ)) by exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)) (by positivity : 0 ≤ 2*(Cm+Cp))
  have hall := Upg277.h4Glue_acPasting_n4 ha hb (by positivity) hg hd' hsingular
  have hL2 := hall.2.2 2 (by norm_num) (by norm_num)
  norm_num only [ENNReal.ofReal_ofNat] at hL2
  refine ⟨hall.1,hall.2.1,hL2,fun _ => hall.2.2,?_⟩
  intro hn
  have hbounded : ∀ x ∈ Icc a b, x ≠ 0 → |g4 x| ≤ 2*(Cm+Cp) := by
    intro x hx hx0
    have hh := hmajor x hx hx0
    have he : forwardHolderExponent n-1=0 := by simp [forwardHolderExponent,hn]
    rw [he,Real.rpow_zero] at hh
    linarith only [hh]
  exact (Upg277.h4Glue_acPasting_bounded ha hb (by positivity) hg hd' hbounded).2.2

/-- Graph node H4-GLUE (H4-CHECK L247–262): the source matched third
jet and separate one-sided estimates also give the Holder bound through
zero. Its exponent is 14/23 for n=4 and one for n at least five. -/
theorem h4Glue_holder_of_inputs {n : ℕ} {a b : ℝ} {g g4 : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b)
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Icc a b, x ≠ 0 → HasDerivWithinAt g (g4 x) (Icc a b) x)
    (hH4RII : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ico a 0,
      |g4 x| ≤ C*(1+|x|^(forwardHolderExponent n-1)))
    (hH4EXT : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ioc 0 b, |g4 x| ≤ C) :
    ∃ K : ℝ, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |g x-g y| ≤ K*|x-y|^forwardHolderExponent n := by
  obtain ⟨Cm,hCm,hm⟩ := hH4RII
  obtain ⟨Cp,hCp,hp⟩ := hH4EXT
  have hα : 0 < forwardHolderExponent n ∧ forwardHolderExponent n ≤ 1 := by
    unfold forwardHolderExponent; split <;> norm_num
  refine ⟨_,Upg277.h4Glue_holder_signed ha hb hα.1 hα.2 (add_nonneg hCm hCp) hg hd ?_⟩
  intro x hx hx0
  by_cases hxneg : x < 0
  · exact (hm x ⟨hx.1,hxneg⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCp) (by positivity))
  · have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hxneg) (Ne.symm hx0)
    calc |g4 x| ≤ Cp := hp x ⟨hxpos,hx.2⟩
      _ ≤ Cm+Cp := le_add_of_nonneg_left hCm
      _ ≤ (Cm+Cp)*(1+|x|^(forwardHolderExponent n-1)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (show 1 ≤ 1+|x|^(forwardHolderExponent n-1) by exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)) (add_nonneg hCm hCp)

/-- Graph node H4-GLUE (H4-CHECK L247–262): direct full conjunction
of matched continuity, one-sided C1, AC, L2/L-infinity and the Holder
estimate, under the explicit physical matching and estimate inputs. -/
theorem h4Glue_of_inputs {n : ℕ} {a b : ℝ} {g g4 : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b)
    (hB0JET : ContinuousOn g (Icc a b))
    (hB0IN41_C1 : ContDiffOn ℝ 1 g (Ico a 0))
    (hB0IN51_C1 : ContDiffOn ℝ 1 g (Icc 0 b))
    (hd : ∀ x ∈ Icc a b, x ≠ 0 → HasDerivWithinAt g (g4 x) (Icc a b) x)
    (hH4RII : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ico a 0,
      |g4 x| ≤ C*(1+|x|^(forwardHolderExponent n-1)))
    (hH4EXT : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ioc 0 b, |g4 x| ≤ C) :
    ContinuousOn g (Icc a b) ∧
    ContDiffOn ℝ 1 g (Ico a 0) ∧ ContDiffOn ℝ 1 g (Icc 0 b) ∧
    AbsolutelyContinuousOnInterval g a b ∧
    MemLp g4 2 (volume.restrict (Icc a b)) ∧
    (n≠4 → MemLp g4 ⊤ (volume.restrict (Icc a b))) ∧
    (∃ K : ℝ, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |g x-g y| ≤ K*|x-y|^forwardHolderExponent n) ∧
    (∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ (Icc a b) → ψ a=0 → ψ b=0 →
      (∫ x in a..b, g x*derivWithin ψ (Icc a b) x) =
        -(∫ x in a..b, g4 x*ψ x)) := by
  have hp := h4Glue_acPasting_of_inputs ha hb hB0JET hd hH4RII hH4EXT
  exact ⟨hB0JET,hB0IN41_C1,hB0IN51_C1,hp.1,hp.2.2.1,hp.2.2.2.2,
    h4Glue_holder_of_inputs ha hb hB0JET hd hH4RII hH4EXT,hp.2.1⟩

end CriticalCollapse.H4Glue
