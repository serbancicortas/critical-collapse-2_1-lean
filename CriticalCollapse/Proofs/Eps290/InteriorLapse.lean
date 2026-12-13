module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Eps290
open Set MeasureTheory
open scoped ContDiff

/-- Source main-2026-12-04.tex L2311–2317: Raychaudhuri coefficient,
with derivatives within the half-open cone. -/
noncomputable def interiorLapseCoefficient (a eps : ℝ) (r phi : ℝ → ℝ) (v : ℝ) : ℝ :=
  (derivWithin (derivWithin r (Ico a 0)) (Ico a 0) v +
    r v * ((1 - eps) * derivWithin phi (Ico a 0) v)^2) / derivWithin r (Ico a 0) v

/-- Source L2311–2317: normalized logarithm of the squared interior lapse. -/
noncomputable def interiorLogLapse (a : ℝ) (q : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ t in a..v, q t

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#lapse-ode-interior
(L2311–2317): smooth normalized primitive, including the within-cone derivative at the vertex. -/
theorem interiorLogLapse_regular {a : ℝ} (_ha : a < 0) {q : ℝ → ℝ}
    (hq : ContDiffOn ℝ ∞ q (Ico a 0)) :
    ContDiffOn ℝ ∞ (interiorLogLapse a q) (Ico a 0) ∧ interiorLogLapse a q a = 0 ∧
    (∀ v ∈ Ico a 0, HasDerivWithinAt (interiorLogLapse a q) (q v) (Ico a 0) v) := by
  let I := Ico a 0
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Ico a 0
  have hd : ∀ v ∈ I, HasDerivWithinAt (interiorLogLapse a q) (q v) I v := by
    intro v hv
    let b := v / 2
    have hvb : v < b := by dsimp [b]; linarith [hv.2]
    have hb0 : b < 0 := by dsimp [b]; linarith [hv.2]
    let : Fact (v ∈ Icc a b) := ⟨⟨hv.1, hvb.le⟩⟩
    have hc : ContinuousOn q (Icc a b) :=
      hq.continuousOn.mono (fun t ht => ⟨ht.1, ht.2.trans_lt hb0⟩)
    have hi : IntervalIntegrable q volume a v :=
      (hc.mono (by
        intro t ht
        rw [uIcc_of_le hv.1] at ht
        exact ⟨ht.1, ht.2.trans hvb.le⟩)).intervalIntegrable
    have hm := hc.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc v
    have hd := intervalIntegral.integral_hasDerivWithinAt_right hi
      (s := Icc a b) (t := Icc a b) hm (hc v ⟨hv.1, hvb.le⟩)
    have hmem : Icc a b ∈ nhdsWithin v I := by
      rw [mem_nhdsWithin]
      exact ⟨Iio b, isOpen_Iio, hvb, fun t ht => ⟨ht.2.1, ht.1.le⟩⟩
    exact hd.mono_of_mem_nhdsWithin hmem
  refine ⟨?_, by simp [interiorLogLapse], hd⟩
  apply (contDiffOn_infty_iff_derivWithin hI).2
  exact ⟨fun v hv => (hd v hv).differentiableWithinAt,
    hq.congr (fun v hv => (hd v hv).derivWithin (hI v hv))⟩

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#lapse-ode-interior
(L2311–2317): source smoothness and positive outgoing radius derivative imply a smooth coefficient. -/
theorem interiorLapseCoefficient_regular {a : ℝ} (_ha : a < 0) (eps : ℝ)
    {r phi : ℝ → ℝ} (hr : ContDiffOn ℝ ∞ r (Ico a 0))
    (hphi : ContDiffOn ℝ ∞ phi (Ico a 0))
    (hrv : ∀ v ∈ Ico a 0, 0 < derivWithin r (Ico a 0) v) :
    ContDiffOn ℝ ∞ (interiorLapseCoefficient a eps r phi) (Ico a 0) := by
  have hI : UniqueDiffOn ℝ (Ico a 0) := uniqueDiffOn_Ico a 0
  have hd := (contDiffOn_infty_iff_derivWithin hI).1 hr |>.2
  have hdd := (contDiffOn_infty_iff_derivWithin hI).1 hd |>.2
  have hp := (contDiffOn_infty_iff_derivWithin hI).1 hphi |>.2
  exact (hdd.add (hr.mul ((contDiffOn_const.mul hp).pow 2))).div hd
    (fun v hv => (hrv v hv).ne')

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#lapse-ode-interior
(L2311–2317): unique positive squared metric lapse on the half-open cone;
uniqueness is equality on the source domain. -/
theorem lapseOdeInterior_coefficient {a : ℝ} (ha : a < 0) {q : ℝ → ℝ}
    (hq : ContDiffOn ℝ ∞ q (Ico a 0)) :
    ∃ OmegaSq : ℝ → ℝ, ContDiffOn ℝ ∞ OmegaSq (Ico a 0) ∧
      (∀ v ∈ Ico a 0, 0 < OmegaSq v) ∧ OmegaSq a = 1 ∧
      (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (OmegaSq t)) (q v) (Ico a 0) v) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Ico a 0, 0 < other v) → other a = 1 →
        (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (other t)) (q v) (Ico a 0) v) →
          EqOn other OmegaSq (Ico a 0)) := by
  obtain ⟨hL, hLa, hLd⟩ := interiorLogLapse_regular ha hq
  refine ⟨fun v => Real.exp (interiorLogLapse a q v), hL.exp,
    fun v _ => Real.exp_pos _, by simp only [hLa, Real.exp_zero], ?_, ?_⟩
  · simpa only [Real.log_exp] using hLd
  · intro other hpos hbase hder v hv
    have hsub : Icc a v ⊆ Ico a 0 := fun t ht => ⟨ht.1, ht.2.trans_lt hv.2⟩
    have heq : ∀ t ∈ Icc a v, Real.log (other t) = interiorLogLapse a q t := by
      apply eq_of_has_deriv_right_eq (f' := q)
      · intro t ht
        exact (hder t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
          (Ico_mem_nhdsGE_of_mem (hsub (Ico_subset_Icc_self ht)))
      · intro t ht
        exact (hLd t (hsub (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
          (Ico_mem_nhdsGE_of_mem (hsub (Ico_subset_Icc_self ht)))
      · exact fun t ht => ((hder t (hsub ht)).mono hsub).continuousWithinAt
      · exact hL.continuousOn.mono hsub
      · simp [hbase, hLa]
    have he := heq v ⟨hv.1, le_rfl⟩
    simpa only [he] using (Real.exp_log (hpos v hv)).symm

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#lapse-ode-interior
(L2311–2317): source Raychaudhuri quotient, unique smooth positive squared lapse. -/
theorem nonCollapsingDataOnUEpsilonDefinition_lapseOdeInterior
    {a : ℝ} (ha : a < 0) (eps : ℝ) {r phi : ℝ → ℝ}
    (hr : ContDiffOn ℝ ∞ r (Ico a 0)) (hphi : ContDiffOn ℝ ∞ phi (Ico a 0))
    (hrv : ∀ v ∈ Ico a 0, 0 < derivWithin r (Ico a 0) v) :
    ∃ OmegaSq : ℝ → ℝ, ContDiffOn ℝ ∞ OmegaSq (Ico a 0) ∧
      (∀ v ∈ Ico a 0, 0 < OmegaSq v) ∧ OmegaSq a = 1 ∧
      (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (OmegaSq t))
        ((derivWithin (derivWithin r (Ico a 0)) (Ico a 0) v +
          r v * ((1 - eps) * derivWithin phi (Ico a 0) v)^2) / derivWithin r (Ico a 0) v)
            (Ico a 0) v) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Ico a 0, 0 < other v) → other a = 1 →
        (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (other t))
          ((derivWithin (derivWithin r (Ico a 0)) (Ico a 0) v +
            r v * ((1 - eps) * derivWithin phi (Ico a 0) v)^2) / derivWithin r (Ico a 0) v)
              (Ico a 0) v) → EqOn other OmegaSq (Ico a 0)) :=
  lapseOdeInterior_coefficient ha (interiorLapseCoefficient_regular ha eps hr hphi hrv)

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#lapse-ode-interior
(source L2311–2317): the positive metric lapse itself is smooth, equals one
at the vertex, and is unique. This recovers the paper's Omega convention
from the frozen squared-lapse convention. -/
theorem lapseOdeInterior_positiveLapse {a : ℝ} (ha : a < 0) {q : ℝ → ℝ}
    (hq : ContDiffOn ℝ ∞ q (Ico a 0)) :
    ∃ Omega : ℝ → ℝ, ContDiffOn ℝ ∞ Omega (Ico a 0) ∧
      (∀ v ∈ Ico a 0, 0 < Omega v) ∧ Omega a = 1 ∧
      (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log ((Omega t)^2)) (q v) (Ico a 0) v) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Ico a 0, 0 < other v) → other a = 1 →
        (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log ((other t)^2)) (q v) (Ico a 0) v) →
          EqOn other Omega (Ico a 0)) := by
  obtain ⟨O, hreg, hpos, hbase, hode, huniq⟩ := lapseOdeInterior_coefficient ha hq
  have heq : ∀ v ∈ Ico a 0, (Real.sqrt (O v))^2 = O v :=
    fun v hv => Real.sq_sqrt (hpos v hv).le
  refine ⟨fun v => Real.sqrt (O v), hreg.sqrt (fun v hv => (hpos v hv).ne'),
    fun v hv => Real.sqrt_pos.2 (hpos v hv), by simp [hbase], ?_, ?_⟩
  · intro v hv
    exact (hode v hv).congr (fun t ht => congrArg Real.log (heq t ht))
      (congrArg Real.log (heq v hv))
  · intro other hp hb hd v hv
    have hs := huniq (fun t => (other t)^2)
      (fun t ht => sq_pos_of_pos (hp t ht)) (by simp [hb]) hd hv
    have hsq := heq v hv
    have ho := hp v hv
    have hO := Real.sqrt_nonneg (O v)
    nlinarith

end CriticalCollapse.Eps290
