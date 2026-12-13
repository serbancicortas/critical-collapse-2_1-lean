module

public import CriticalCollapse.Proofs.Gt05b.LocalWave

@[expose] public section

namespace CriticalCollapse.Gt05b

open Set CentreExt DoubleNull

/-- Graph node GT-05#r-factorisation-wave-form:
the frozen development carrier supplies exactly the regular-centre condition used
by the local factorisation theorem. This is a consumer adapter, not an extra premise. -/
theorem gt05_regularCentreOn_of_isDevelopment {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) :
    HasRegularCentreOn Λ D centerLine Ω2 r := by
  have hr := hdev.2.2.2.2.2.2.1
  refine ⟨fun p hp => (hr p hp.1).2.mpr hp.2, ?_, ?_⟩
  · intro p hp
    have hn : r p ≠ 0 := fun he => hp.2 ((hr p hp.1).2.mp he)
    exact lt_of_le_of_ne (hr p hp.1).1 hn.symm
  · intro p hp
    exact hdev.2.2.2.2.2.2.2.1 p hp.1 hp.2

/-- Graph node GT-05#r-factorisation-wave-form,
frozen-model consumer form: every centre point of every development has the
complete centre-local factorisation and wave formula. All s0/ typing is
discharged from the frozen development geometry. -/
theorem gt05_factorisationWaveForm_of_isDevelopment {k : ℕ} {Λ rIn t : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (ht : (t, t) ∈ D) :
    CentreLocalWaveForm k D r φ t := by
  have hsol := hdev.2.2.2.2.2.1
  have hRC := gt05_regularCentreOn_of_isDevelopment hdev
  obtain ⟨U, hU, hEq⟩ := hdev.2.2.1
  have hD : D = U ∩ centreTriangle 0 (2 * rIn) := hEq
  rw [hD] at hsol hRC ht ⊢
  exact gt05_factorisationWaveForm_s0 (show 0 < 2 * rIn by linarith [hdev.1]) hU hsol hRC ht

end CriticalCollapse.Gt05b
