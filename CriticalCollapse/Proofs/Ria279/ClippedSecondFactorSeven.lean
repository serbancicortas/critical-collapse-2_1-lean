module

public import CriticalCollapse.Proofs.Ria279.ClippedFactorSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt LocRi191

/-- R63B-3-SRC-CLIPPED, RR-63B-STEPS L153–157: second removable
quotient from vanishing centre value and outgoing jet, on Delta only. -/
theorem r63b3srcClipped_factorSecond7 {D : Set (ℝ × ℝ)} {u v seam : ℝ} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : clippedDelta7 u v seam ⊆ D)
    (hz : ∀ t ∈ Icc u (min v seam), f (t,t) = 0 ∧ partialV D f (t,t) = 0) :
    ∃ H : ℝ × ℝ → ℝ, Continuous H ∧
      ∀ p ∈ clippedDelta7 u v seam, f p = (p.2-p.1)^2*H p := by
  obtain ⟨B,hB,hBeq,-⟩ := r63b3srcClipped_factorFirst7 hD
    (contDiffOn_partialV (n := 1) hf hD) hsub (fun t ht => (hz t ht).2)
  let H : ℝ × ℝ → ℝ := fun p => ∫ t in 0..1, t*B (p.1,p.1+(p.2-p.1)*t)
  have hH : Continuous H := by
    have hc : Continuous (fun q : (ℝ × ℝ) × ℝ => q.2*B (q.1.1,q.1.1+(q.1.2-q.1.1)*q.2)) := by
      fun_prop
    have hi := continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun p : ℝ × ℝ => fun t : ℝ => t*B (p.1,p.1+(p.2-p.1)*t))
      (s := Icc (0 : ℝ) 1) hc isCompact_Icc
    simpa only [H, intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
      integral_Icc_eq_integral_Ioc] using hi
  refine ⟨H,hH,?_⟩
  intro p hp
  have hm : MapsTo (fun t => (p.1,t)) (Icc p.1 p.2) D :=
    fun t ht => hsub ⟨hp.1,le_min ht.1 (le_min_iff.mp hp.2.1).2,ht.2.trans hp.2.2⟩
  have hi := intervalIntegral.smul_integral_comp_add_mul
    (f := fun y => partialV D f (p.1,y)) (a := (0:ℝ)) (b := (1:ℝ)) (p.2-p.1) p.1
  simp only [mul_zero,add_zero,mul_one,add_sub_cancel,smul_eq_mul] at hi
  have he : (∫ t in 0..1, partialV D f (p.1,p.1+(p.2-p.1)*t)) =
      (p.2-p.1)*H p := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at ht
    have hgap : 0 ≤ p.2-p.1 := sub_nonneg.mpr (le_min_iff.mp hp.2.1).1
    have hq : (p.1,p.1+(p.2-p.1)*t) ∈ clippedDelta7 u v seam :=
      ⟨hp.1,le_min (by nlinarith [ht.1]) (le_min_iff.mp hp.2.1).2,by nlinarith [ht.2,hp.2.2]⟩
    dsimp only
    rw [hBeq _ hq]
    dsimp only
    ring
  rw [he, Gt18p.integral_partialV (le_min_iff.mp hp.2.1).1 hD (hf.of_le (by norm_num)) hm,
    (hz p.1 ⟨hp.1,le_min ((le_min_iff.mp hp.2.1).1.trans hp.2.2) (le_min_iff.mp hp.2.1).2⟩).1,sub_zero] at hi
  nlinarith [hi]

end CriticalCollapse.Ria279
