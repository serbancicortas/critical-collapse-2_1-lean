module

public import CriticalCollapse.Proofs.LocexRi184.Jets
public import CriticalCollapse.Proofs.LocexRi184.Directional

@[expose] public section

namespace CriticalCollapse.LocexRi184

open Set DoubleNull

/-- Graph node RIA-JET (RI-GAPS-A L135–136): the third radial radius jet is
-2 Lambda for every real Lambda, including zero. It follows from the radius wave
 equation and the differentiated constant centre gauge, using only C³ radius and C¹ lapse. -/
theorem riaJet_radiusThird (C : J0c.RegularCentre)
    (hr3 : ContDiffOn ℝ 3 C.radius C.D) (hQ1 : ContDiffOn ℝ 1 C.lapse C.D)
    (hone : ∀ s ∈ Icc C.a C.b, C.lapse (s,s) = 1)
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    partialRho C.D (partialRho C.D (partialRho C.D C.radius)) (s,s) = -2 * C.Λ ∧
    partialU C.D (partialU C.D (partialU C.D C.radius)) (s,s) = C.Λ / 4 ∧
    partialU C.D (partialU C.D (partialV C.D C.radius)) (s,s) = -C.Λ / 4 ∧
    partialU C.D (partialV C.D (partialV C.D C.radius)) (s,s) = C.Λ / 4 ∧
    partialV C.D (partialV C.D (partialV C.D C.radius)) (s,s) = -C.Λ / 4 := by
  have hp := C.diagonal hs
  have rU : ContDiffOn ℝ 2 (partialU C.D C.radius) C.D := contDiffOn_partialU (n := 2) hr3 C.unique
  have rV : ContDiffOn ℝ 2 (partialV C.D C.radius) C.D := contDiffOn_partialV (n := 2) hr3 C.unique
  have rUU : ContDiffOn ℝ 1 (partialU C.D (partialU C.D C.radius)) C.D :=
    contDiffOn_partialU (n := 1) rU C.unique
  have rUV : ContDiffOn ℝ 1 (partialU C.D (partialV C.D C.radius)) C.D :=
    contDiffOn_partialU (n := 1) rV C.unique
  have rVV : ContDiffOn ℝ 1 (partialV C.D (partialV C.D C.radius)) C.D :=
    contDiffOn_partialV (n := 1) rV C.unique
  have dq := (hQ1 _ hp).differentiableWithinAt one_ne_zero
  have dr := (hr3 _ hp).differentiableWithinAt (by norm_num)
  have duv := (rUV _ hp).differentiableWithinAt one_ne_zero
  have he : EqOn (fun p => 2 * partialU C.D (partialV C.D C.radius) p)
      (fun p => C.Λ * (C.lapse p * C.radius p)) C.D := by
    intro p hp
    simpa only [mul_assoc] using C.waveRadius p hp
  have hu := partialU_congr he hp
  have hv := partialV_congr he hp
  rw [GT03.partialU_const_mul 2 (C.unique _ hp) duv,
    GT03.partialU_const_mul C.Λ (C.unique _ hp) (dq.fun_mul dr),
    partialU_mul (C.unique _ hp) dq dr, C.radiusZero s hs, hone s hs,
    J0c.rr63Dc2J0_radiusU C hs] at hu
  rw [GT03.partialV_const_mul 2 (C.unique _ hp) duv,
    GT03.partialV_const_mul C.Λ (C.unique _ hp) (dq.fun_mul dr),
    partialV_mul (C.unique _ hp) dq dr, C.radiusZero s hs, hone s hs,
    C.radiusV s hs] at hv
  obtain ⟨hc, _, hcc, hcu⟩ := third_commutations C.unique hr3 hp (C.closureInterior hs)
  rw [hc] at hv
  have diagZero {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f C.D)
      (hz : ∀ t ∈ Icc C.a C.b, f (t,t) = 0) :
      partialU C.D f (s,s) + partialV C.D f (s,s) = 0 := by
    have hd := J0c.hasDerivWithinAt_diagonal ((hf _ hp).differentiableWithinAt one_ne_zero)
      (fun t ht => C.diagonal ht)
    exact (uniqueDiffOn_Icc C.hab s hs).eq_deriv _ hd
      ((hasDerivWithinAt_const s (Icc C.a C.b) 0).congr hz (hz s hs))
  have huu := diagZero rUU (fun t ht => (J0c.rr63Dc2J0_radiusSecond C ht).2.2)
  have hvv := diagZero rVV (fun t ht => (J0c.rr63Dc2J0_radiusSecond C ht).2.1)
  rw [hcu] at huu
  have hA : partialU C.D (partialU C.D (partialU C.D C.radius)) (s,s) = C.Λ / 4 := by linarith
  have hB : partialU C.D (partialU C.D (partialV C.D C.radius)) (s,s) = -C.Λ / 4 := by linarith
  have hC : partialU C.D (partialV C.D (partialV C.D C.radius)) (s,s) = C.Λ / 4 := by linarith
  have hE : partialV C.D (partialV C.D (partialV C.D C.radius)) (s,s) = -C.Λ / 4 := by linarith
  refine ⟨?_, hA, hB, hC, hE⟩
  rw [(directional_third C.unique hr3 hp).1, hc, hcc, hcu,
    (third_commutations C.unique hr3 hp (C.closureInterior hs)).2.1, hA, hB, hC, hE]
  ring

end CriticalCollapse.LocexRi184
