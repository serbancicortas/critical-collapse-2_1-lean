module

public import CriticalCollapse.Proofs.RiiOwnerB.OutgoingLapseTrace
public import CriticalCollapse.Proofs.RiiOwnerB.OutgoingSecondChart
public import CriticalCollapse.Proofs.Ria279.LapseParentFive
public import CriticalCollapse.Proofs.GarfEight.Bounds

@[expose] public section

namespace CriticalCollapse.B0ChainARecovery.Prio2

open Set DoubleNull GarfExact

/-- Graph node P:main-proposition-region-ii#lapse-second-derivatives
(arXiv v1 L.1814): the normalized physical logarithm is C2 on its source carrier. -/
theorem renormalized_lapse_contDiff {D : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ}
    (hneg : ∀ p ∈ D, p.2 < 0) (hΩ : ContDiffOn ℝ 2 Ω D)
    (hpos : ∀ p ∈ D, 0 < Ω p) (c N : ℝ) (hN : 0 < N) :
    ContDiffOn ℝ 2 (fun p => Real.log (2*N*|p.2|^(c^2)*Ω p)) D := by
  have ho := hΩ.log (fun p hp => (hpos p hp).ne')
  have hv : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => Real.log (-p.2)) D :=
    contDiffOn_snd.neg.log (fun p hp => neg_ne_zero.mpr (hneg p hp).ne)
  have hcst : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => c^2) D := contDiffOn_const
  have hconst : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => Real.log (2*N)) D := contDiffOn_const
  apply ((ho.add (hcst.mul hv)).add hconst).congr
  intro p hp
  have hy : 0 < |p.2| := abs_pos.mpr (hneg p hp).ne
  rw [Real.log_mul (mul_ne_zero (by positivity : 2*N ≠ 0) (Real.rpow_pos_of_pos hy _).ne') (hpos p hp).ne',
    Real.log_mul (by positivity : 2*N ≠ 0) (Real.rpow_pos_of_pos hy _).ne',Real.log_rpow hy,
    abs_of_neg (hneg p hp)]
  ring

/-- Graph node P:main-proposition-region-ii#lapse-second-derivatives
(arXiv v1 L.1814--1759): exact cancellation of the singular Garfinkle weight
in both outgoing physical derivatives, with all derivatives taken within D. -/
theorem renormalized_lapse_second {D : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hD0 : D ⊆ D0) (hΩ : ContDiffOn ℝ 2 Ω D)
    (hpos : ∀ p ∈ D, 0 < Ω p) (c N : ℝ) (hN : 0 < N) {p : ℝ × ℝ} (hp : p ∈ D) :
    let E := fun q => Real.log (Ω q)-logLapse c q
    partialV D (partialV D (fun q => Real.log (2*N*|q.2|^(c^2)*Ω q))) p =
      partialV D (partialV D E) p - 2*c*phiVV c p := by
  intro E
  have hG : ContDiffOn ℝ 2 (logLapse c) D :=
    ((garfExact_lapse_smooth c).1.mono hD0).of_le (by simp)
  have hE : ContDiffOn ℝ 2 E D := (hΩ.log (fun q hq => (hpos q hq).ne')).sub hG
  have he : EqOn (partialV D (fun q => Real.log (2*N*|q.2|^(c^2)*Ω q)))
      (fun q => partialV D E q - 2*c*phiV c q) D := by
    intro q hq
    rw [RiiOwnerB.renormalized_lapse_partialV hD hD0 (hΩ.differentiableOn (by norm_num)) hpos c N hN hq]
    obtain ⟨ha,hb,_,hbv⟩ := garfExact_roots (hD0 hq)
    have hs := add_pos ha hb
    dsimp only [E,logV,phiV]
    rw [show q.2 = -(b q)^2 by linarith [hbv]]
    field_simp [ha.ne',hb.ne',hs.ne']
    ring
  have hphi := (garfExact_phiV_jet c (hD0 hp)).hasFDerivWithinAt (s := D)
  rw [partialV_congr he hp,
    partialV_sub (hD p hp) (differentiableWithinAt_partialV hE hD hp)
      (hphi.differentiableWithinAt.const_mul (2*c)),
    GT03.partialV_const_mul (2*c) (hD p hp) hphi.differentiableWithinAt,
    partialV_eq_of_hasFDerivWithinAt hphi (hD p hp)]
  simp

/-- Graph node P:main-proposition-region-ii#lapse-second-derivatives
(arXiv v1 L.1814--1759): the physical logarithmic error second derivative is
the actual lapse second derivative minus the explicit Garfinkle jet. -/
theorem log_error_second {D : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hD0 : D ⊆ D0) (hΩ : ContDiffOn ℝ 2 Ω D)
    (hpos : ∀ p ∈ D, 0 < Ω p) (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => Real.log (Ω q)-logLapse c q)) p =
      partialV D (partialV D (fun q => Real.log (Ω q))) p-logVV c p := by
  have hlog := hΩ.log (fun q hq => (hpos q hq).ne')
  have he : EqOn (partialV D (fun q => Real.log (Ω q)-logLapse c q))
      (fun q => partialV D (fun z => Real.log (Ω z)) q-logV c q) D := by
    intro q hq
    rw [partialV_sub (hD q hq) (hlog.differentiableOn (by norm_num) q hq)
      (garfExact_log_jet c (hD0 hq)).differentiableAt.differentiableWithinAt,
      partialV_eq_of_hasFDerivWithinAt (garfExact_log_jet c (hD0 hq)).hasFDerivWithinAt (hD q hq)]
    simp
  rw [partialV_congr he hp,
    partialV_sub (hD p hp) (differentiableWithinAt_partialV hlog hD hp)
      (garfExact_logV_jet c (hD0 hp)).differentiableAt.differentiableWithinAt,
    partialV_eq_of_hasFDerivWithinAt (garfExact_logV_jet c (hD0 hp)).hasFDerivWithinAt (hD p hp)]
  simp

/-- Graph node P:main-proposition-region-ii#lapse-second-derivatives
(arXiv v1 L.1816): identify the exact Garfinkle second jet on the physical carrier. -/
theorem garf_log_second_on {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (hD0 : D ⊆ D0) (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => Real.log (garfinkleOmega2 c q))) p = logVV c p := by
  have he : EqOn (fun q => Real.log (garfinkleOmega2 c q)) (logLapse c) D := by
    intro q hq
    dsimp only
    rw [GarfProv.lapse_eq c (hD0 hq)]
    exact Real.log_exp _
  have hev : EqOn (partialV D (fun q => Real.log (garfinkleOmega2 c q))) (logV c) D := by
    intro q hq
    rw [partialV_congr he hq,
      partialV_eq_of_hasFDerivWithinAt (garfExact_log_jet c (hD0 hq)).hasFDerivWithinAt (hD q hq)]
    simp
  rw [partialV_congr hev hp,
    partialV_eq_of_hasFDerivWithinAt (garfExact_logV_jet c (hD0 hp)).hasFDerivWithinAt (hD p hp)]
  simp

end CriticalCollapse.B0ChainARecovery.Prio2
