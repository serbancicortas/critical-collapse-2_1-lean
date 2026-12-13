module

public import CriticalCollapse.Proofs.Gt14p.ConstraintsAndRC
public import CriticalCollapse.Proofs.Ode3.BNC0902CenterJets

@[expose] public section

namespace CriticalCollapse.GT14p2

open Set DoubleNull CentreExt

/-- Centre data of, used in GT-14 Step 1 L.509-L514.
Here the radial derivative is `partialV - partialU`; no normalization conclusion is assumed. -/
def CentreData (a b : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc a b,
    r (t,t) = 0 ∧
    partialV (centreTriangle a b) r (t,t) - partialU (centreTriangle a b) r (t,t) = 1 ∧
    Real.log (Ω2 (t,t)) = 0 ∧
    partialV (centreTriangle a b) (fun q => Real.log (Ω2 q)) (t,t) -
      partialU (centreTriangle a b) (fun q => Real.log (Ω2 q)) (t,t) = 0 ∧
    φ (t,t) = F t ∧
    partialV (centreTriangle a b) φ (t,t) - partialU (centreTriangle a b) φ (t,t) = 0

/-- Graph node GT-14p#constraints-and-rc:
the tangential derivative of a constant centre trace vanishes, including both endpoints. -/
theorem gt14p_trace_sum {a b t c : ℝ} {f : ℝ × ℝ → ℝ} (hab : a < b)
    (ht : t ∈ Icc a b) (hf : DifferentiableOn ℝ f (centreTriangle a b))
    (hc : ∀ s ∈ Icc a b, f (s,s) = c) :
    partialU (centreTriangle a b) f (t,t) + partialV (centreTriangle a b) f (t,t) = 0 := by
  have hp : (t,t) ∈ centreTriangle a b := ⟨ht.1, le_rfl, ht.2⟩
  apply Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal (hf _ hp)
  · intro s hs
    exact hc s ⟨hs.1, hs.2.2⟩
  · have he : {s : ℝ | (s,s) ∈ centreTriangle a b} = Icc a b := by
      ext s
      simp [centreTriangle]
    rw [he]
    exact uniqueDiffOn_Icc hab t ht
  · exact uniqueDiffOn_centreTriangle hab _ hp
  · exact hp

/-- Graph node GT-14p#constraints-and-rc:
centre data imply the four first derivative values and `Ω² = 1` on Γ. -/
theorem gt14p_centre_first_jets {a b Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hab : a < b) (h : GT03.IsDoubleNullWaveSystem Λ (centreTriangle a b) Ω2 r φ)
    (hd : CentreData a b Ω2 r φ F) {t : ℝ} (ht : t ∈ Icc a b) :
    partialU (centreTriangle a b) r (t,t) = -(1/2 : ℝ) ∧
    partialV (centreTriangle a b) r (t,t) = (1/2 : ℝ) ∧
    partialU (centreTriangle a b) (fun q => Real.log (Ω2 q)) (t,t) = 0 ∧
    partialV (centreTriangle a b) (fun q => Real.log (Ω2 q)) (t,t) = 0 ∧
    Ω2 (t,t) = 1 := by
  have hp : (t,t) ∈ centreTriangle a b := ⟨ht.1, le_rfl, ht.2⟩
  have hr := gt14p_trace_sum hab ht (h.contDiffOn_r.differentiableOn (by norm_num))
    (fun s hs => (hd s hs).1)
  have hw : ContDiffOn ℝ 2 (fun q => Real.log (Ω2 q)) (centreTriangle a b) :=
    h.contDiffOn_Ω2.log (fun q hq => (h.Ω2_pos q hq).ne')
  have hw0 := gt14p_trace_sum hab ht (hw.differentiableOn (by norm_num))
    (fun s hs => (hd s hs).2.2.1)
  have hdr := (hd t ht).2.1
  have hdw := (hd t ht).2.2.2.1
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  have he := Real.exp_log (h.Ω2_pos _ hp)
  rw [(hd t ht).2.2.1, Real.exp_zero] at he
  exact he.symm

/-- Graph node GT-14p#constraints-and-rc:
the wave radius equation and differentiated centre traces give all second radius jets zero. -/
theorem gt14p_centre_second_jets {a b Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hab : a < b) (h : GT03.IsDoubleNullWaveSystem Λ (centreTriangle a b) Ω2 r φ)
    (hd : CentreData a b Ω2 r φ F) {t : ℝ} (ht : t ∈ Icc a b) :
    partialU (centreTriangle a b) (partialU (centreTriangle a b) r) (t,t) = 0 ∧
    partialU (centreTriangle a b) (partialV (centreTriangle a b) r) (t,t) = 0 ∧
    partialV (centreTriangle a b) (partialU (centreTriangle a b) r) (t,t) = 0 ∧
    partialV (centreTriangle a b) (partialV (centreTriangle a b) r) (t,t) = 0 := by
  have hp : (t,t) ∈ centreTriangle a b := ⟨ht.1, le_rfl, ht.2⟩
  have hr2 : ContDiffOn ℝ 2 r (centreTriangle a b) := h.contDiffOn_r.of_le (by norm_num)
  have hu := gt14p_trace_sum hab ht
    ((contDiffOn_partialU (n := 2) h.contDiffOn_r h.uniqueDiffOn).differentiableOn (by norm_num))
    (fun s hs => (gt14p_centre_first_jets hab h hd hs).1)
  have hv := gt14p_trace_sum hab ht
    ((contDiffOn_partialV (n := 2) h.contDiffOn_r h.uniqueDiffOn).differentiableOn (by norm_num))
    (fun s hs => (gt14p_centre_first_jets hab h hd hs).2.1)
  have huv : partialU (centreTriangle a b) (partialV (centreTriangle a b) r) (t,t) = 0 := by
    have he := (h.wave _ hp).2.1
    rw [(hd t ht).1] at he
    linarith
  have hc := partialU_partialV_comm hr2 h.uniqueDiffOn hp
    (mem_closure_interior_centreTriangle hab hp)
  exact ⟨by linarith, huv, by linarith, by linarith⟩

/-- Graph node GT-14p#constraints-and-rc:
both constraints and the Hawking mass vanish on Γ, derived solely from wave equations and data. -/
theorem gt14p_constraints_and_mass_on_centre {a b Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hab : a < b) (h : GT03.IsDoubleNullWaveSystem Λ (centreTriangle a b) Ω2 r φ)
    (hd : CentreData a b Ω2 r φ F) {t : ℝ} (ht : t ∈ Icc a b) :
    GT03.constraintU (centreTriangle a b) Ω2 r φ (t,t) = 0 ∧
    GT03.constraintV (centreTriangle a b) Ω2 r φ (t,t) = 0 ∧
    hawkingMass Λ (centreTriangle a b) Ω2 r (t,t) = 0 := by
  obtain ⟨hu, hv, hwu, hwv, hΩ⟩ := gt14p_centre_first_jets hab h hd ht
  obtain ⟨huu, _, _, hvv⟩ := gt14p_centre_second_jets hab h hd ht
  refine ⟨?_, ?_, GT14p.gt14p_hawkingMass_zero_at_centre (hd t ht).1 hΩ hu hv⟩
  · simp [GT03.constraintU, huu, hwu, (hd t ht).1]
  · simp [GT03.constraintV, hvv, hwv, (hd t ht).1]

end CriticalCollapse.GT14p2
