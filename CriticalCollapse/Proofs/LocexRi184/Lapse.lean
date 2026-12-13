module

public import CriticalCollapse.Proofs.LocexRi184.Jets

@[expose] public section

namespace CriticalCollapse.LocexRi184

open Set DoubleNull

/-- Graph node RIA-JET (RI-GAPS-A L133–135): the zero logarithmic lapse jets
under the minimal C¹ lapse hypothesis and the original divergence-form Ray v.
No derivative of the lapse is prescribed on the centre, and C² lapse is not assumed. -/
theorem riaJet_lapseC1 (C : J0c.RegularCentre)
    (hQ1 : ContDiffOn ℝ 1 C.lapse C.D)
    (hone : ∀ s ∈ Icc C.a C.b, C.lapse (s,s) = 1)
    (hRay : ∀ p ∈ C.D,
      partialV C.D (fun q => (C.lapse q)⁻¹ * partialV C.D C.radius q) p =
        -((C.lapse p)⁻¹ * C.radius p * partialV C.D C.scalar p ^ 2))
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    Real.log (C.lapse (s,s)) = 0 ∧
    partialU C.D (fun q => Real.log (C.lapse q)) (s,s) = 0 ∧
    partialV C.D (fun q => Real.log (C.lapse q)) (s,s) = 0 := by
  have hp := C.diagonal hs
  have dq := (hQ1 _ hp).differentiableWithinAt one_ne_zero
  have hne : C.lapse (s,s) ≠ 0 := by rw [hone s hs]; norm_num
  have hinv := (hasFDerivAt_inv' hne).comp_hasFDerivWithinAt (s,s) dq.hasFDerivWithinAt
  have hiV : partialV C.D (fun q => (C.lapse q)⁻¹) (s,s) =
      -(C.lapse (s,s))⁻¹ ^ 2 * partialV C.D C.lapse (s,s) := by
    have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1))
      (hinv.fderivWithin (C.unique _ hp))
    simpa [partialV, Function.comp_def, pow_two, mul_comm, mul_left_comm, mul_assoc] using he
  have he := hRay (s,s) hp
  rw [partialV_mul (f := fun q => (C.lapse q)⁻¹) (g := partialV C.D C.radius)
    (C.unique _ hp) (by simpa only [Function.comp_def] using hinv.differentiableWithinAt)
    (differentiableWithinAt_partialV C.radiusC2 C.unique hp), hiV,
    (J0c.rr63Dc2J0_radiusSecond C hs).2.1, C.radiusZero s hs, C.radiusV s hs, hone s hs] at he
  have hqv : partialV C.D C.lapse (s,s) = 0 := by norm_num at he; linarith
  have hd := J0c.hasDerivWithinAt_diagonal dq (fun t ht => C.diagonal ht)
  have hz : HasDerivWithinAt (fun t => C.lapse (t,t)) 0 (Icc C.a C.b) s :=
    (hasDerivWithinAt_const s (Icc C.a C.b) 1).congr hone (hone s hs)
  have hsum := (uniqueDiffOn_Icc C.hab s hs).eq_deriv _ hd hz
  refine ⟨by rw [hone s hs, Real.log_one], ?_, ?_⟩
  · rw [GT03.partialU_log (C.unique _ hp) dq hne]
    have hqu : partialU C.D C.lapse (s,s) = 0 := by linarith
    rw [hqu, mul_zero]
  · rw [GT03.partialV_log (C.unique _ hp) dq hne, hqv, mul_zero]

/-- Graph node RIA-JET (RI-GAPS-A L133–135): the lapse clause with exactly the
source's C¹ logarithmic-lapse regularity. Positivity is the source metric condition;
exp(log Q)=Q converts this regularity without assuming any global extension. -/
theorem riaJet_lapseLogC1 (C : J0c.RegularCentre)
    (hlog : ContDiffOn ℝ 1 (fun q => Real.log (C.lapse q)) C.D)
    (hpos : ∀ p ∈ C.D, 0 < C.lapse p)
    (hone : ∀ s ∈ Icc C.a C.b, C.lapse (s,s) = 1)
    (hRay : ∀ p ∈ C.D,
      partialV C.D (fun q => (C.lapse q)⁻¹ * partialV C.D C.radius q) p =
        -((C.lapse p)⁻¹ * C.radius p * partialV C.D C.scalar p ^ 2))
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    Real.log (C.lapse (s,s)) = 0 ∧
    partialU C.D (fun q => Real.log (C.lapse q)) (s,s) = 0 ∧
    partialV C.D (fun q => Real.log (C.lapse q)) (s,s) = 0 := by
  have hQ1 : ContDiffOn ℝ 1 C.lapse C.D := hlog.exp.congr
    (fun p hp => (Real.exp_log (hpos p hp)).symm)
  exact riaJet_lapseC1 C hQ1 hone hRay hs

end CriticalCollapse.LocexRi184
