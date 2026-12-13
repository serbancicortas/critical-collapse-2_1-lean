module

public import CriticalCollapse.Proofs.GtCore148.HigherVolterra
public import CriticalCollapse.Proofs.Bnc04d.ClosedJets

@[expose] public section
namespace CriticalCollapse.B05274
open Set Bnc04b Bnc04c Bnc04d CtxHol GtMisc

/-- Graph node BNC09-05: lapse pure third derivatives
are transported from E1 and E2 with a bounded second forcing derivative.
The right edge E2 is handled by reversing the horizontal integration. -/
theorem bnc0905_lapse_pure_transport {c η E K : ℝ} (hη : 0 < η)
    {f H : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (bncQuadrant c η))
    (hH : ContDiffOn ℝ 2 H (bncQuadrant c η))
    (heq : EqOn (partialU (bncQuadrant c η) (partialV (bncQuadrant c η) f)) H
      (bncQuadrant c η)) (hK : 0 ≤ K)
    (hb : ∀ p ∈ bncQuadrant c η,
      |partialU (bncQuadrant c η) (partialU (bncQuadrant c η) H) p| ≤ K ∧
      |partialV (bncQuadrant c η) (partialV (bncQuadrant c η) H) p| ≤ K)
    (hOut : ∀ u ∈ Icc (c-η) c,
      |partialU (bncQuadrant c η) (partialU (bncQuadrant c η)
        (partialU (bncQuadrant c η) f)) (u,c)| ≤ E)
    (hIn : ∀ v ∈ Icc c (c+η),
      |partialV (bncQuadrant c η) (partialV (bncQuadrant c η)
        (partialV (bncQuadrant c η) f)) (c,v)| ≤ E) :
    ∀ p ∈ bncQuadrant c η,
      |partialU (bncQuadrant c η) (partialU (bncQuadrant c η)
        (partialU (bncQuadrant c η) f)) p| ≤ E+η*K ∧
      |partialV (bncQuadrant c η) (partialV (bncQuadrant c η)
        (partialV (bncQuadrant c η) f)) p| ≤ E+η*K := by
  unfold bncQuadrant at *
  have hu : c-η < c := by linarith
  have hv : c < c+η := by linarith
  have hf2 := hf.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)
  have tU := ctxHol_wave_transportU (u₀ := c-η) (u₁ := c) (v₀ := c) (v₁ := c+η)
    hu.ne hv.ne (n := 2)
    (by simpa [uIcc_of_le hu.le,uIcc_of_le hv.le] using hf)
    (by simpa [uIcc_of_le hu.le,uIcc_of_le hv.le] using hf2)
    (by simpa [uIcc_of_le hu.le,uIcc_of_le hv.le] using hH)
    (by simpa [uIcc_of_le hu.le,uIcc_of_le hv.le] using heq)
  have tV := ctxHol_wave_transportV (u₀ := c) (u₁ := c-η) (v₀ := c) (v₁ := c+η)
    hu.ne.symm hv.ne (n := 2)
    (by simpa [uIcc_of_ge hu.le,uIcc_of_le hv.le] using hf)
    (by simpa [uIcc_of_ge hu.le,uIcc_of_le hv.le] using hf2)
    (by simpa [uIcc_of_ge hu.le,uIcc_of_le hv.le] using hH)
    (by simpa [uIcc_of_ge hu.le,uIcc_of_le hv.le] using heq)
  simp only [uIcc_of_le hu.le,uIcc_of_ge hu.le,uIcc_of_le hv.le,
    Function.iterate_succ_apply',Function.iterate_zero,id_eq] at tU tV
  intro p hp
  have eU := tU (p.1,c) ⟨hp.1,le_rfl,hv.le⟩
  have eV := tV (c,p.2) ⟨⟨hu.le,le_rfl⟩,hp.2⟩
  simp only [intervalIntegral.integral_same,add_zero] at eU eV
  have pU := tU p hp
  have pV := tV p hp
  rw [← eU] at pU
  rw [← eV,intervalIntegral.integral_symm] at pV
  have bU := gt22_integral_abs_le hp.2.1
    (fun t ht => (hb (p.1,t) ⟨hp.1,ht.1,ht.2.trans hp.2.2⟩).1)
  have bV := gt22_integral_abs_le hp.1.2
    (fun t ht => (hb (t,p.2) ⟨⟨hp.1.1.trans ht.1,ht.2⟩,hp.2⟩).2)
  constructor
  · rw [pU]
    apply (abs_add_le _ _).trans
    exact (add_le_add (hOut p.1 hp.1) bU).trans
      (add_le_add (le_refl E) (mul_le_mul_of_nonneg_right (by linarith [hp.2.2] : p.2-c ≤ η) hK))
  · rw [pV]
    have hh := abs_add_le (partialV (bncQuadrant c η) (partialV (bncQuadrant c η)
        (partialV (bncQuadrant c η) f)) (c,p.2))
      (-(∫ t in p.1..c, partialV (bncQuadrant c η) (partialV (bncQuadrant c η) H) (t,p.2)))
    rw [abs_neg] at hh
    exact hh.trans ((add_le_add (hIn p.2 hp.2) bV).trans
      (add_le_add (le_refl E) (mul_le_mul_of_nonneg_right (by linarith [hp.1.1] : c-p.1 ≤ η) hK)))

end CriticalCollapse.B05274
