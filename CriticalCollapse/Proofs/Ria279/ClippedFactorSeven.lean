module

public import CriticalCollapse.Proofs.Ria279.ClippedGeometrySeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt LocRi191

/-- The source clipped Delta is compact (RR-63B-STEPS L129). -/
theorem r63b3srcClipped_compact7 (u v seam : ℝ) : IsCompact (clippedDelta7 u v seam) := by
  rw [r63b3srcClipped_domain7]
  exact (riaIe_triangle_compact u v).inter_right (isClosed_le continuous_fst continuous_const)

/-- R63B-3-SRC-CLIPPED, source L153–157: removable first quotient
uses only outgoing segments of Delta and within-domain regularity. -/
theorem r63b3srcClipped_factorFirst7 {D : Set (ℝ × ℝ)} {u v seam : ℝ} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    (hsub : clippedDelta7 u v seam ⊆ D) (hz : ∀ t ∈ Icc u (min v seam), f (t,t) = 0) :
    ∃ H : ℝ × ℝ → ℝ, Continuous H ∧
      (∀ p ∈ clippedDelta7 u v seam, f p = (p.2-p.1)*H p) ∧
      (∀ t ∈ Icc u (min v seam), H (t,t) = partialV D f (t,t)) := by
  let T := clippedDelta7 u v seam
  have hT := r63b3srcClipped_compact7 u v seam
  have hvc := (contDiffOn_partialV (n := 0) hf hD).continuousOn.mono hsub
  let F : C(T,ℝ) := ⟨fun p => partialV D f p, hvc.domRestrict⟩
  obtain ⟨G,hG⟩ := F.exists_restrict_eq hT.isClosed
  have hGe : ∀ p ∈ T, G p = partialV D f p := by
    intro p hp
    exact congrArg (fun F : C(T,ℝ) => F ⟨p,hp⟩) hG
  let H : ℝ × ℝ → ℝ := fun p => ∫ t in 0..1, G (p.1,p.1+(p.2-p.1)*t)
  have hH : Continuous H := by
    have hc : Continuous (fun q : (ℝ × ℝ) × ℝ => G (q.1.1,q.1.1+(q.1.2-q.1.1)*q.2)) := by
      fun_prop
    have hi := continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun p : ℝ × ℝ => fun t : ℝ => G (p.1,p.1+(p.2-p.1)*t))
      (s := Icc (0 : ℝ) 1) hc isCompact_Icc
    simpa only [H, intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
      integral_Icc_eq_integral_Ioc] using hi
  refine ⟨H,hH,?_,?_⟩
  · intro p hp
    have hi := intervalIntegral.smul_integral_comp_add_mul (f := fun y => G (p.1,y))
      (a := (0:ℝ)) (b := (1:ℝ)) (p.2-p.1) p.1
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at hi
    change (p.2-p.1)*H p = (∫ t in p.1..p.2, G (p.1,t)) at hi
    rw [hi]
    have hm : MapsTo (fun t => (p.1,t)) (Icc p.1 p.2) D :=
      fun t ht => hsub ⟨hp.1,le_min ht.1 (le_min_iff.mp hp.2.1).2,ht.2.trans hp.2.2⟩
    have he : (∫ t in p.1..p.2, G (p.1,t)) =
        ∫ t in p.1..p.2, partialV D f (p.1,t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (le_min_iff.mp hp.2.1).1] at ht
      exact hGe _ ⟨hp.1,le_min ht.1 (le_min_iff.mp hp.2.1).2,ht.2.trans hp.2.2⟩
    rw [he, Gt18p.integral_partialV (le_min_iff.mp hp.2.1).1 hD hf hm,
      hz p.1 ⟨hp.1,le_min ((le_min_iff.mp hp.2.1).1.trans hp.2.2) (le_min_iff.mp hp.2.1).2⟩,sub_zero]
  · intro t ht
    simp [H, hGe (t,t) ⟨ht.1,le_min le_rfl (ht.2.trans (min_le_right _ _)),ht.2.trans (min_le_left _ _)⟩]

end CriticalCollapse.Ria279
