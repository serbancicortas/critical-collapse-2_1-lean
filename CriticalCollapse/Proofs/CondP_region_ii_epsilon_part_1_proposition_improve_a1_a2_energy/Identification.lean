module

public import CriticalCollapse.Proofs.Bnc181.Main
public import CriticalCollapse.Proofs.Tr215.RadiusPositivity
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section

namespace CriticalCollapse.Cond

open Set Geom DoubleNull GammaCe

set_option autoImplicit false

private theorem coneLogGammaDerivative {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ t b v : ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hLine : ∀ x ∈ Icc t b, (t, x) ∈ D)
    (hV : 0 < partialV D r (t, v)) (hv : v ∈ Icc t b) :
    HasDerivWithinAt (fun x => Real.log (Ω (t, x) / partialV D r (t, x)))
      (r (t, v) * (partialV D φ (t, v))^2 / partialV D r (t, v)) (Icc t b) v := by
  obtain ⟨_, hUD, hΩ, hr, _, hpos, hEq⟩ := hSol
  let flux := fun p => (Ω p)⁻¹ * partialV D r p
  have hFlux : ContDiffOn ℝ 1 flux D :=
    ((hΩ.of_le (by norm_num)).inv (fun p hp => (hpos p hp).ne')).mul
      (contDiffOn_partialV (n := 1) (hr.of_le (by norm_num)) hUD)
  have hDeriv := trace_hasDerivWithinAt hLine
    (hFlux.differentiableOn one_ne_zero _ (hLine v hv))
  have hRay := (hEq _ (hLine v hv)).2.2.2.2
  change partialV D flux (t, v) =
    -((Ω (t, v))⁻¹ * r (t, v) * (partialV D φ (t, v))^2) at hRay
  rw [hRay] at hDeriv
  have hO := (hpos _ (hLine v hv)).ne'
  have hF : flux (t, v) ≠ 0 := mul_ne_zero (inv_ne_zero hO) hV.ne'
  convert (hDeriv.inv hF).log (inv_ne_zero hF) using 1
  · funext x
    simp [flux, div_eq_mul_inv, mul_comm]
  · simp only [flux, Pi.inv_apply]
    field_simp

/-- The center normalization and common cone radius and scalar identify two
solutions on the mixed domain. The mixed radius equation supplies positive
radius on the whole domain from the cone slope. -/
theorem regionIIEnergy_mixed_eq {a t b Λ : ℝ} {F : ℝ → ℝ}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hat : a < t) (htb : t < b)
    (hSol : IsDoubleNullSolution 2 Λ (kM a t b) Ω r φ)
    (hSol' : IsDoubleNullSolution 2 Λ (kM a t b) Ω' r' φ')
    (hCentre : ∀ x ∈ Icc a t,
      r (x, x) = 0 ∧ partialV (kM a t b) r (x, x) = 1/2 ∧ Ω (x, x) = 1 ∧ φ (x, x) = F x)
    (hCentre' : ∀ x ∈ Icc a t,
      r' (x, x) = 0 ∧ partialV (kM a t b) r' (x, x) = 1/2 ∧ Ω' (x, x) = 1 ∧ φ' (x, x) = F x)
    (hCone : ∀ v ∈ Icc t b, r (t, v) = r' (t, v) ∧ φ (t, v) = φ' (t, v))
    (hConeV : ∀ v ∈ Icc t b, 0 < partialV (kM a t b) r (t, v)) :
    (EqOn Ω Ω' (kM a t b) ∧ EqOn r r' (kM a t b) ∧ EqOn φ φ' (kM a t b)) ∧
      (∀ p ∈ kM a t b, 0 < partialV (kM a t b) r p) := by
  let K := kM a t b
  have hLine (v : ℝ) (hv : v ∈ Icc t b) : (t, v) ∈ K := ⟨hat.le, le_rfl, hv.1, hv.2⟩
  have hRv (v : ℝ) (hv : v ∈ Icc t b) : partialV K r (t, v) = partialV K r' (t, v) := by
    simpa only [one_mul] using partialV_eq_of_scaled_cone_data htb hLine hLine
      (hSol'.2.2.2.1.differentiableOn (by norm_num))
      (hSol.2.2.2.1.differentiableOn (by norm_num)) (c := 1)
      (fun x hx => by simpa only [one_mul] using (hCone x hx).1) hv
  have hPv (v : ℝ) (hv : v ∈ Icc t b) : partialV K φ (t, v) = partialV K φ' (t, v) := by
    simpa only [one_mul] using partialV_eq_of_scaled_cone_data htb hLine hLine
      (hSol'.2.2.2.2.1.differentiableOn (by norm_num))
      (hSol.2.2.2.2.1.differentiableOn (by norm_num)) (c := 1)
      (fun x hx => by simpa only [one_mul] using (hCone x hx).2) hv
  have hSlope : ContinuousOn (fun v => partialV K r (t, v)) (Icc t b) :=
    ((contDiffOn_partialV (n := 1) (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn).comp
      (by fun_prop) hLine
  obtain ⟨v₀, hv₀, hMin⟩ := isCompact_Icc.exists_isMinOn ⟨t, le_rfl, htb.le⟩ hSlope
  have hConeV' v hv : partialV K r (t, v₀) ≤ partialV K r' (t, v) :=
    (hRv v hv) ▸ hMin hv
  have hPos := Tr215.bndPosp_outgoing_pos hSol hΛ.le (hConeV v₀ hv₀)
    (fun p hp hpEq => by
      have hp' := hCentre p.1 ⟨hp.1,hp.2.1⟩
      rw [show p = (p.1,p.1) from Prod.ext rfl hpEq.symm]
      exact ⟨hp'.1,hp'.2.1⟩) (fun v hv => hMin hv)
  have hPos' := Tr215.bndPosp_outgoing_pos hSol' hΛ.le (hConeV v₀ hv₀)
    (fun p hp hpEq => by
      have hp' := hCentre' p.1 ⟨hp.1,hp.2.1⟩
      rw [show p = (p.1,p.1) from Prod.ext rfl hpEq.symm]
      exact ⟨hp'.1,hp'.2.1⟩) hConeV'
  have hRadius {R : ℝ × ℝ → ℝ} (hR : ContDiffOn ℝ 1 R K)
      (hZero : ∀ x ∈ Icc a t, R (x, x) = 0)
      (hD : ∀ p ∈ K, 0 < partialV K R p)
      (p : ℝ × ℝ) (hp : p ∈ K) (hne : p.1 ≠ p.2) : 0 < R p :=
    Bnc181.bnc04_pos_of_partialV_pos hR (hp.2.2.1.lt_of_ne hne)
      (fun x hx => ⟨hp.1, hp.2.1, hx.1, hx.2.trans hp.2.2.2⟩)
      (hZero _ ⟨hp.1, hp.2.1⟩)
      (fun x hx => hD _ ⟨hp.1, hp.2.1, hx.1, hx.2.trans hp.2.2.2⟩)
  let f := fun v => Real.log (Ω (t, v) / partialV K r (t, v))
  let g := fun v => Real.log (Ω' (t, v) / partialV K r' (t, v))
  have df (v : ℝ) (hv : v ∈ Icc t b) : HasDerivWithinAt f
      (r' (t, v) * (partialV K φ' (t, v))^2 / partialV K r' (t, v)) (Icc t b) v := by
    have hh := coneLogGammaDerivative hSol hLine (hPos _ (hLine v hv)) hv
    rw [(hCone v hv).1, hRv v hv, hPv v hv] at hh
    exact hh
  have dg (v : ℝ) (hv : v ∈ Icc t b) : HasDerivWithinAt g
      (r' (t, v) * (partialV K φ' (t, v))^2 / partialV K r' (t, v)) (Icc t b) v :=
    coneLogGammaDerivative hSol' hLine (hPos' _ (hLine v hv)) hv
  have hAt : f t = g t := by
    have hc := hCentre t ⟨hat.le, le_rfl⟩
    have hc' := hCentre' t ⟨hat.le, le_rfl⟩
    simp only [f, g, K, hc.2.1, hc'.2.1, hc.2.2.1, hc'.2.2.1]
  have hLogs : ∀ v ∈ Icc t b, f v = g v :=
    eq_of_has_deriv_right_eq
      (fun v hv => (df v (Ico_subset_Icc_self hv)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hv))
      (fun v hv => (dg v (Ico_subset_Icc_self hv)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hv))
      (fun v hv => (df v hv).continuousWithinAt)
      (fun v hv => (dg v hv).continuousWithinAt) hAt
  have hLapse (v : ℝ) (hv : v ∈ Icc t b) : Ω (t, v) = Ω' (t, v) := by
    have hQuot := Real.log_injOn_pos
      (div_pos (hSol.2.2.2.2.2.1 _ (hLine v hv)) (hPos _ (hLine v hv)))
      (div_pos (hSol'.2.2.2.2.2.1 _ (hLine v hv)) (hPos' _ (hLine v hv))) (hLogs v hv)
    rw [hRv v hv] at hQuot
    exact (div_left_inj' (hPos' _ (hLine v hv)).ne').mp hQuot
  refine ⟨?_, hPos⟩
  exact Bnc181.bnc04p_core hΛ hat htb hSol hSol'
    (hRadius (hSol.2.2.2.1.of_le (by norm_num)) (fun x hx => (hCentre x hx).1) hPos)
    (hRadius (hSol'.2.2.2.1.of_le (by norm_num)) (fun x hx => (hCentre' x hx).1) hPos')
    (fun x hx => (hCentre x hx).1) (fun x hx => (hCentre' x hx).1)
    (fun x hx => (hCentre x hx).2.1) (fun x hx => (hCentre' x hx).2.1)
    (fun x hx => (hCentre x hx).2.2.1) (fun x hx => (hCentre' x hx).2.2.1)
    (fun x hx => (hCentre x hx).2.2.2) (fun x hx => (hCentre' x hx).2.2.2)
    (fun v hv => ⟨hLapse v hv, hCone v hv⟩)

end CriticalCollapse.Cond
