module

public import CriticalCollapse.Proofs.Prio14.ClosedSlopes
public import CriticalCollapse.Proofs.MiscBGB.SourceCharts

@[expose] public section

namespace CriticalCollapse.Prio14
open Set Gt36 BdBondi MiscBGB DoubleNull

/-- Graph node S2-K20, source chart helper (arXiv v1 L.1301,L1706;
BDFAM-CLOSE section 2.6). Equality of fields under an outgoing chart
transfers both frozen first derivatives on the full source domain. -/
theorem outgoing_pullback_partials {D E : Set (ℝ × ℝ)} {I : Set ℝ}
    {chi jac : ℝ → ℝ} {f fe : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hI : MapsTo Prod.snd D I)
    (hmap : MapsTo (fun p : ℝ × ℝ => (p.1, chi p.2)) D E)
    (hchi : ∀ p ∈ D, HasDerivWithinAt chi (jac p.2) I p.2)
    (hf : DifferentiableOn ℝ fe E)
    (heq : EqOn (fun p : ℝ × ℝ => fe (p.1, chi p.2)) f D) :
    ∀ p ∈ D,
      partialU D f p = partialU E fe (p.1, chi p.2) ∧
      partialV D f p = jac p.2 * partialV E fe (p.1, chi p.2) := by
  intro p hp
  have hc := partial_comp_reparam (a := id) (b := chi) (a' := 1)
    (I := univ) (hD p hp) (fun _ _ => mem_univ _) hI hmap
    (hasDerivWithinAt_id p.1 univ) (hchi p hp) (hf _ (hmap hp))
  simpa only [Calc.partialU_congr heq hp, Calc.partialV_congr heq hp,
    id_eq, one_mul] using hc

/-- Graph node S2-K20, source chart helper (arXiv v1 L.954-957).
The outgoing Jacobian cancels in the radial derivative, including on
edges with within-domain derivatives. Only the chart Jacobian must
be nonzero; no change of either solution domain occurs. -/
theorem radial_outgoing_pullback {D E : Set (ℝ × ℝ)} {I : Set ℝ}
    {chi jac : ℝ → ℝ} {r re f fe : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hI : MapsTo Prod.snd D I)
    (hmap : MapsTo (fun p : ℝ × ℝ => (p.1, chi p.2)) D E)
    (hchi : ∀ p ∈ D, HasDerivWithinAt chi (jac p.2) I p.2)
    (hjac : ∀ p ∈ D, jac p.2 ≠ 0)
    (hr : DifferentiableOn ℝ re E) (hf : DifferentiableOn ℝ fe E)
    (hrEq : EqOn (fun p : ℝ × ℝ => re (p.1, chi p.2)) r D)
    (hfEq : EqOn (fun p : ℝ × ℝ => fe (p.1, chi p.2)) f D) :
    EqOn (fun p : ℝ × ℝ => radial E re fe (p.1, chi p.2))
      (radial D r f) D := by
  intro p hp
  have hrp := (outgoing_pullback_partials hD hI hmap hchi hr hrEq p hp).2
  have hfp := (outgoing_pullback_partials hD hI hmap hchi hf hfEq p hp).2
  unfold radial
  rw [hrp, hfp, mul_div_mul_left _ _ (hjac p hp)]

/-- Graph node S2-K20, source chart helper (arXiv v1 L.954-957,L1242).
All eight source Bondi families are invariant under an outgoing chart.
The lapse transforms by its literal Jacobian; incoming scalar and
radius derivatives are derived from the field equalities. -/
theorem kFamily_outgoing_pullback {D E : Set (ℝ × ℝ)} {I : Set ℝ}
    {chi jac : ℝ → ℝ} {O r phi Oe re phie : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hD : UniqueDiffOn ℝ D) (hI : MapsTo Prod.snd D I)
    (hmap : MapsTo (fun p : ℝ × ℝ => (p.1, chi p.2)) D E)
    (hchi : ∀ p ∈ D, HasDerivWithinAt chi (jac p.2) I p.2)
    (hjac : ∀ p ∈ D, jac p.2 ≠ 0)
    (hs : IsDoubleNullSolution 3 Lambda E Oe re phie)
    (hv : ∀ p ∈ E, partialV E re p ≠ 0)
    (hO : ∀ p ∈ D, O p = jac p.2 * Oe (p.1, chi p.2))
    (hr : EqOn (fun p : ℝ × ℝ => re (p.1, chi p.2)) r D)
    (hphi : EqOn (fun p : ℝ × ℝ => phie (p.1, chi p.2)) phi D) :
    ∀ q : KFamily,
      EqOn (fun p : ℝ × ℝ => q.value E Oe re phie (p.1, chi p.2))
        (q.value D O r phi) D := by
  have hE := hs.2.1
  have hr4 : ContDiffOn ℝ 4 re E := hs.2.2.2.1
  have hr3 : ContDiffOn ℝ 3 re E := hr4.of_le (by norm_num)
  have hp3 : ContDiffOn ℝ 3 phie E := hs.2.2.2.2.1
  have hrd : DifferentiableOn ℝ re E := hr4.differentiableOn (by norm_num)
  have hpd : DifferentiableOn ℝ phie E := hp3.differentiableOn (by norm_num)
  have hrp := outgoing_pullback_partials hD hI hmap hchi hrd hr
  have hpp := outgoing_pullback_partials hD hI hmap hchi hpd hphi
  have hGamma : EqOn
      (fun p : ℝ × ℝ => bondiGamma E Oe re (p.1, chi p.2))
      (bondiGamma D O r) D := by
    intro p hp
    unfold bondiGamma
    rw [hO p hp, (hrp p hp).2, mul_div_mul_left _ _ (hjac p hp)]
  have hBar : EqOn
      (fun p : ℝ × ℝ => bondiGammabar E re (p.1, chi p.2))
      (bondiGammabar D r) D := by
    intro p hp
    unfold bondiGammabar
    rw [(hrp p hp).1]
  have hg3 : ContDiffOn ℝ 3 (bondiGamma E Oe re) E :=
    hs.2.2.1.div (contDiffOn_partialV (n := 3) hr4 hE) hv
  have hb3 : ContDiffOn ℝ 3 (bondiGammabar E re) E :=
    contDiffOn_const.mul (contDiffOn_partialU (n := 3) hr4 hE)
  have hg1 := radial_contDiffOn (m := 2) hE hr3 hg3 hv
  have hb1 := radial_contDiffOn (m := 2) hE hr3 hb3 hv
  have hp1 := radial_contDiffOn (m := 2) hE hr3 hp3 hv
  have hGamma1 := radial_outgoing_pullback hD hI hmap hchi hjac hrd
    (hg3.differentiableOn (by norm_num)) hr hGamma
  have hGamma2 := radial_outgoing_pullback hD hI hmap hchi hjac hrd
    (hg1.differentiableOn (by norm_num)) hr hGamma1
  have hBar1 := radial_outgoing_pullback hD hI hmap hchi hjac hrd
    (hb3.differentiableOn (by norm_num)) hr hBar
  have hBar2 := radial_outgoing_pullback hD hI hmap hchi hjac hrd
    (hb1.differentiableOn (by norm_num)) hr hBar1
  have hPhi1 := radial_outgoing_pullback hD hI hmap hchi hjac hrd hpd hr hphi
  have hPhi2 := radial_outgoing_pullback hD hI hmap hchi hjac hrd
    (hp1.differentiableOn (by norm_num)) hr hPhi1
  have hNull : EqOn
      (fun p : ℝ × ℝ => partialU E phie (p.1, chi p.2))
      (partialU D phi) D := fun p hp => (hpp p hp).1.symm
  have hNull1 := radial_outgoing_pullback hD hI hmap hchi hjac hrd
    ((contDiffOn_partialU (n := 2) hp3 hE).differentiableOn (by norm_num)) hr hNull
  intro q
  cases q with
  | gamma i =>
    fin_cases i
    · simpa only [KFamily.value, Function.iterate_zero, id_eq] using hGamma
    · simpa only [KFamily.value, Function.iterate_one] using hGamma1
    · simpa only [KFamily.value, Function.iterate_succ_apply', Function.iterate_zero, id_eq]
        using hGamma2
  | gammabar i =>
    fin_cases i
    · simpa only [KFamily.value, Nat.zero_add, Function.iterate_one] using hBar1
    · simpa only [KFamily.value, Function.iterate_succ_apply', Function.iterate_zero, id_eq]
        using hBar2
  | scalar i =>
    fin_cases i
    · simpa only [KFamily.value, Nat.zero_add, Function.iterate_one] using hPhi1
    · simpa only [KFamily.value, Function.iterate_succ_apply', Function.iterate_zero, id_eq]
        using hPhi2
  | radialNull => exact hNull1

/-- Graph node S2-K20, source chart helper (BDFAM-CLOSE section 2.6).
The outgoing slope of every source family acquires exactly one chart
Jacobian, after all iterated radial and incoming derivatives have been
identified. This includes the Region I matching boundary. -/
theorem kFamily_slope_outgoing_pullback {D E : Set (ℝ × ℝ)} {I : Set ℝ}
    {chi jac : ℝ → ℝ} {O r phi Oe re phie : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hD : UniqueDiffOn ℝ D) (hI : MapsTo Prod.snd D I)
    (hmap : MapsTo (fun p : ℝ × ℝ => (p.1, chi p.2)) D E)
    (hchi : ∀ p ∈ D, HasDerivWithinAt chi (jac p.2) I p.2)
    (hjac : ∀ p ∈ D, jac p.2 ≠ 0)
    (hs : IsDoubleNullSolution 3 Lambda E Oe re phie)
    (hv : ∀ p ∈ E, partialV E re p ≠ 0)
    (hO : ∀ p ∈ D, O p = jac p.2 * Oe (p.1, chi p.2))
    (hr : EqOn (fun p : ℝ × ℝ => re (p.1, chi p.2)) r D)
    (hphi : EqOn (fun p : ℝ × ℝ => phie (p.1, chi p.2)) phi D)
    (q : KFamily) :
    ∀ p ∈ D,
      partialV D (q.value D O r phi) p =
        jac p.2 * partialV E (q.value E Oe re phie) (p.1, chi p.2) := by
  have heq := kFamily_outgoing_pullback hD hI hmap hchi hjac hs hv hO hr hphi q
  have hq := (kFamily_contDiffOn_one hs hv q).differentiableOn one_ne_zero
  intro p hp
  exact (outgoing_pullback_partials hD hI hmap hchi hq heq p hp).2

end CriticalCollapse.Prio14
