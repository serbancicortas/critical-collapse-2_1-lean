module

public import CriticalCollapse.Proofs.J0c.SecondJet
public import CriticalCollapse.Proofs.GtMisc.Raychaudhuri
public import CriticalCollapse.Proofs.LocPos.Positivity

@[expose] public section

namespace CriticalCollapse.LocexRi184

open Set DoubleNull

/-- Graph node RIA-JET (RI-GAPS-A L82–88, L111–113): the source's full second-order
scalar and radius centre jets, for arbitrary real Lambda and including the endpoints.
The reused carrier contains precisely the two wave equations, the C² fields, centre gauge
and outward tube of Lemma J; derivatives of g are within the closed centre interval. -/
theorem riaJet_secondOrder (C : J0c.RegularCentre) {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    let g₁ := derivWithin C.trace (Icc C.a C.b) s
    let g₂ := derivWithin (derivWithin C.trace (Icc C.a C.b)) (Icc C.a C.b) s
    partialU C.D C.scalar (s,s) = g₁ / 2 ∧
    partialV C.D C.scalar (s,s) = g₁ / 2 ∧
    partialU C.D (partialV C.D C.scalar) (s,s) = g₂ / 8 ∧
    partialU C.D (partialU C.D C.scalar) (s,s) = 3 * g₂ / 8 ∧
    partialV C.D (partialV C.D C.scalar) (s,s) = 3 * g₂ / 8 ∧
    partialU C.D C.radius (s,s) = -1 / 2 ∧
    partialU C.D (partialV C.D C.radius) (s,s) = 0 ∧
    partialU C.D (partialU C.D C.radius) (s,s) = 0 ∧
    partialV C.D (partialV C.D C.radius) (s,s) = 0 := by
  obtain ⟨hru, hruv, hrvv, hruu, hφu, hφv, hφuv, hφvv, hφuu⟩ := J0c.rr63Dc2J0 C hs
  exact ⟨hφu, hφv, hφuv, hφuu, hφvv, hru, hruv, hruu, hrvv⟩

/-- Graph node RIA-JET (RI-GAPS-A L133–135): the lapse has zero first logarithmic
jets on the whole closed centre interval. Ray v, the zero second radius jet and the
constant lapse trace prove this; no lapse-derivative gauge is assumed. -/
theorem riaJet_lapse (C : J0c.RegularCentre)
    (hsol : IsDoubleNullSolution 2 C.Λ C.D C.lapse C.radius C.scalar)
    (hone : ∀ s ∈ Icc C.a C.b, C.lapse (s,s) = 1)
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    Real.log (C.lapse (s,s)) = 0 ∧
    partialU C.D (fun q => Real.log (C.lapse q)) (s,s) = 0 ∧
    partialV C.D (fun q => Real.log (C.lapse q)) (s,s) = 0 := by
  have hp := C.diagonal hs
  have hlog : ContDiffOn ℝ 1 (fun q => Real.log (C.lapse q)) C.D :=
    hsol.2.2.1.of_le (by norm_num) |>.log (fun q hq => (hsol.2.2.2.2.2.1 q hq).ne')
  have hr := (GtMisc.gt22_pureRadius_equations hsol hp).2
  rw [(J0c.rr63Dc2J0_radiusSecond C hs).2.1, C.radiusZero s hs, C.radiusV s hs] at hr
  have hv : partialV C.D (fun q => Real.log (C.lapse q)) (s,s) = 0 := by linarith
  have hd := J0c.hasDerivWithinAt_diagonal
    ((hlog _ hp).differentiableWithinAt (by norm_num)) (fun t ht => C.diagonal ht)
  have hz : HasDerivWithinAt (fun t => Real.log (C.lapse (t,t))) 0 (Icc C.a C.b) s := by
    apply (hasDerivWithinAt_const s (Icc C.a C.b) 0).congr
    · intro t ht; rw [hone t ht, Real.log_one]
    · rw [hone s hs, Real.log_one]
  have he := (uniqueDiffOn_Icc C.hab s hs).eq_deriv _ hd hz
  exact ⟨by rw [hone s hs, Real.log_one], by linarith, hv⟩

end CriticalCollapse.LocexRi184
