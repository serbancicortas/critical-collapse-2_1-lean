module

public import CriticalCollapse.Proofs.CtxHol.System
public import CriticalCollapse.Proofs.GtMisc.SliceBounds

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set CtxHol GtMisc

/-- Graph node GT-22#higher-order-induction:
at every order the wave Volterra identities control both pure derivatives
by their appropriate edge values and the preceding pure forcing derivative.
The top solution order is n+1, rather than n+2. This is a transport helper;
the scalar forcing's linear highest-jet estimate is still a separate step. -/
theorem gt22_wave_pure_bounds {u₀ u₁ v₀ v₁ A B : ℝ} {n : ℕ}
    {f H : ℝ × ℝ → ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁) (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ (n+1 : ℕ) f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hH : ContDiffOn ℝ n H (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (heq : EqOn (partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁)
      (partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f)) H (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hB : 0 ≤ B)
    (hb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      |((partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁))^[n] H) p| ≤ B ∧
      |((partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁))^[n] H) p| ≤ B)
    (heU : ∀ u ∈ Icc u₀ u₁,
      |((partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁))^[n+1] f) (u,v₀)| ≤ A)
    (heV : ∀ v ∈ Icc v₀ v₁,
      |((partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁))^[n+1] f) (u₀,v)| ≤ A) :
    ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      |((partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁))^[n+1] f) p| ≤ A+(v₁-v₀)*B ∧
      |((partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁))^[n+1] f) p| ≤ A+(u₁-u₀)*B := by
  have hf2 : ContDiffOn ℝ 2 f (Icc u₀ u₁ ×ˢ Icc v₀ v₁) :=
    hf.of_le (by norm_cast; omega)
  have tU := ctxHol_wave_transportU hu.ne hv.ne
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hf)
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hf2)
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hH)
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using heq)
  have tV := ctxHol_wave_transportV hu.ne hv.ne
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hf)
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hf2)
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hH)
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using heq)
  simp only [uIcc_of_le hu.le,uIcc_of_le hv.le] at tU tV
  intro p hp
  have eU := tU (p.1,v₀) ⟨hp.1,le_rfl,hv.le⟩
  have eV := tV (u₀,p.2) ⟨⟨le_rfl,hu.le⟩,hp.2⟩
  simp only [intervalIntegral.integral_same,add_zero] at eU eV
  have pU := tU p hp
  have pV := tV p hp
  rw [← eU] at pU
  rw [← eV] at pV
  have bU := gt22_integral_abs_le hp.2.1
    (fun t ht => (hb (p.1,t) ⟨hp.1,ht.1,ht.2.trans hp.2.2⟩).1)
  have bV := gt22_integral_abs_le hp.1.1
    (fun t ht => (hb (t,p.2) ⟨⟨ht.1,ht.2.trans hp.1.2⟩,hp.2⟩).2)
  constructor
  · rw [pU]
    exact (abs_add_le _ _).trans ((add_le_add (heU p.1 hp.1) bU).trans
      (add_le_add (le_refl A) (mul_le_mul_of_nonneg_right (sub_le_sub_right hp.2.2 v₀) hB)))
  · rw [pV]
    exact (abs_add_le _ _).trans ((add_le_add (heV p.2 hp.2) bV).trans
      (add_le_add (le_refl A) (mul_le_mul_of_nonneg_right (sub_le_sub_right hp.1.2 u₀) hB)))

end CriticalCollapse.GtCore148
