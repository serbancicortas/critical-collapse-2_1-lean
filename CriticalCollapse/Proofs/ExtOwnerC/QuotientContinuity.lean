module

public import CriticalCollapse.Proofs.Cm232.Calculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P5IMP-DCONT, Lemma C1 quotient step
: a field and its continuous vertical
slice derivative, both zero on V=0, have a continuous quotient f/V
with value zero on the entire bottom edge. Continuity follows from a
continuous integral on the fixed unit interval, including all corners. -/
theorem vanishing_vertical_quotient_continuous {a b T : ℝ}
    (hab : a < b) (hT : 0 < T) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc 0 T))
    (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 T))
    (hd : ∀ u ∈ Icc a b, ∀ v ∈ Icc 0 T,
      HasDerivWithinAt (fun t => f (u,t)) (g (u,v)) (Icc 0 T) v)
    (hf0 : ∀ u ∈ Icc a b, f (u,0) = 0)
    (hg0 : ∀ u ∈ Icc a b, g (u,0) = 0) :
    ContinuousOn (fun p => f p/p.2) (Icc a b ×ˢ Icc 0 T) := by
  let P := fun p : ℝ × ℝ => ((projIcc a b hab.le p.1 : ℝ), (projIcc 0 T hT.le p.2 : ℝ))
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hPmem (p : ℝ × ℝ) : P p ∈ Icc a b ×ˢ Icc 0 T :=
    ⟨(projIcc a b hab.le p.1).property,(projIcc 0 T hT.le p.2).property⟩
  have hPeq (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc 0 T) : P p = p := by
    apply Prod.ext
    · exact congrArg Subtype.val (projIcc_of_mem hab.le hp.1)
    · exact congrArg Subtype.val (projIcc_of_mem hT.le hp.2)
  let G := fun p : ℝ × ℝ => g (P p)
  have hG : Continuous G := hg.comp_continuous hP hPmem
  let A := fun p : ℝ × ℝ => ∫ t in (0:ℝ)..1, G (p.1,p.2*t)
  have hA : Continuous A :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) t => G (p.1,p.2*t)) (μ := MeasureTheory.volume)
      (hG.comp (by fun_prop : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2*p.2)))) 0 1
  apply hA.continuousOn.congr
  intro p hp
  dsimp only [A]
  by_cases hp0 : p.2 = 0
  · have he : ∀ t : ℝ, G (p.1,p.2*t) = 0 := by
      intro t
      have hq : (p.1,0) ∈ Icc a b ×ˢ Icc 0 T := ⟨hp.1,le_rfl,hT.le⟩
      simp only [hp0,zero_mul,G,hPeq (p.1,0) hq,hg0 p.1 hp.1]
    simp_rw [he]
    simp [hp0]
  · have hpv : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm hp0)
    have hsub : Icc (0:ℝ) p.2 ⊆ Icc 0 T := Icc_subset_Icc le_rfl hp.2.2
    have hgc : ContinuousOn (fun t => g (p.1,t)) (Icc 0 p.2) :=
      hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hp.1,hsub ht⟩)
    have hfc : ContinuousOn (fun t => f (p.1,t)) (Icc 0 p.2) :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hp.1,hsub ht⟩)
    have hint : (∫ t in 0..p.2, g (p.1,t)) = f p := by
      have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpv.le hfc
        (fun t ht => ((hd p.1 hp.1 t (hsub ⟨ht.1.le,ht.2.le⟩)).mono hsub).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)) (hgc.intervalIntegrable_of_Icc hpv.le)
      simpa only [hf0 p.1 hp.1,sub_zero] using hh
    have he : (∫ t in (0:ℝ)..1, G (p.1,p.2*t)) = ∫ t in (0:ℝ)..1, g (p.1,p.2*t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
      apply congrArg g
      apply hPeq
      exact ⟨hp.1,mul_nonneg hp.2.1 ht.1,(mul_le_mul_of_nonneg_left ht.2 hp.2.1).trans (by simpa using hp.2.2)⟩
    rw [he,intervalIntegral.integral_comp_mul_left (fun t => g (p.1,t)) hp0]
    simp only [mul_zero,mul_one,smul_eq_mul,hint,div_eq_mul_inv,mul_comm]

/-- Graph node P5IMP-DCONT, normal-jet quotient step
: the C1 conclusion for q1 and q2 follows
from within-domain C1 regularity and the two vanishing jets. -/
theorem normal_vanishing_quotient_continuous {a b T : ℝ}
    (hab : a < b) (hT : 0 < T) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc 0 T))
    (hf0 : ∀ u ∈ Icc a b, f (u,0) = 0)
    (hg0 : ∀ u ∈ Icc a b, partialV (Icc a b ×ˢ Icc 0 T) f (u,0) = 0) :
    ContinuousOn (fun p => f p/p.2) (Icc a b ×ˢ Icc 0 T) := by
  apply vanishing_vertical_quotient_continuous hab hT hf.continuousOn
    (Calc.contDiffOn_partialV ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)) hf).continuousOn
    (fun u hu v hv => Calc.hasDerivWithinAt_slice_partialV hu
      (hf.differentiableOn one_ne_zero (u,v) ⟨hu,hv⟩)) hf0 hg0

end CriticalCollapse.ExtOwnerC
