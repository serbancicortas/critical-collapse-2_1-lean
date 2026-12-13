module

public import CriticalCollapse.Proofs.BdFam.Families
public import CriticalCollapse.Proofs.BdFam.Calculus

@[expose] public section

namespace CriticalCollapse.BdFam.Source

open Set Gt36 BdBondi MeasureTheory intervalIntegral

/-- Graph node BD-DEC, regularity step (P65-BONDI-DIFFS L.97–99):
one radial derivative loses one classical derivative on the closed chart. -/
theorem radial_regular {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ} {m : ℕ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ (m + 2 : ℕ) r D)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f D)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0) :
    ContDiffOn ℝ m (radial D r f) D := by
  exact (Calc.contDiffOn_partialV hD hf).div
    ((Calc.contDiffOn_partialV hD hr).of_le (by exact_mod_cast Nat.le_succ m)) hv

/-- Graph node BD-DEC, regularity step (P65-BONDI-DIFFS L.97–99):
each actual k-family is C1 on its closed double-null chart, using
only the source classical C3 solution and nonvanishing radial Jacobian. -/
theorem kFamily_regular {D : Set (ℝ × ℝ)}
    {Omega2 r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hv : ∀ p ∈ D, 0 < partialV D r p) (q : KFamily) :
    ContDiffOn ℝ 1 (q.value D Omega2 r phi) D := by
  have hD := hsol.2.1
  have hr4 : ContDiffOn ℝ 4 r D := hsol.2.2.2.1
  have hr3 : ContDiffOn ℝ 3 r D := hr4.of_le (by norm_num)
  have hφ3 : ContDiffOn ℝ 3 phi D := hsol.2.2.2.2.1
  have hg := gt36_forward_regularity hsol hv
  have hv0 : ∀ p ∈ D, partialV D r p ≠ 0 := fun p hp => (hv p hp).ne'
  have hγ2 := radial_regular hD hr4 hg.2.1 hv0
  have hγ1 := radial_regular hD hr3 hγ2 hv0
  have hbar2 := radial_regular hD hr4 hg.2.2.1 hv0
  have hbar1 := radial_regular hD hr3 hbar2 hv0
  have hφ2 := radial_regular hD hr4 hφ3 hv0
  have hφ1 := radial_regular hD hr3 hφ2 hv0
  have hn2 : ContDiffOn ℝ 2 (partialU D phi) D := Calc.contDiffOn_partialU hD hφ3
  have hn1 := radial_regular hD hr3 hn2 hv0
  cases q with
  | gamma i =>
    fin_cases i
    · exact hg.2.1.of_le (by norm_num)
    · exact hγ2.of_le (by norm_num)
    · exact hγ1
  | gammabar j =>
    fin_cases j
    · exact hbar2.of_le (by norm_num)
    · exact hbar1
  | scalar j =>
    fin_cases j
    · exact hφ2.of_le (by norm_num)
    · exact hφ1
  | radialNull => exact hn1

/-- Graph node BD-DEC, slice calculus (P65-BONDI-DIFFS L.99–102):
C1 within a closed chart supplies the correct frozen partialV as the
slice derivative, and supplies integrability. No derivative identification
or integrability is assumed. -/
theorem chart_slice_REG {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {u a b : ℝ}
    (hab : a ≤ b) (hD : UniqueDiffOn ℝ D)
    (hDomain : ∀ x ∈ Icc a b, (u, x) ∈ D)
    (hf : ContDiffOn ℝ 1 f D) :
    ContinuousOn (fun x => f (u, x)) (Icc a b) ∧
      (∀ x ∈ Ioo a b, HasDerivWithinAt (fun y => f (u, y))
        (partialV D f (u, x)) (Ioi x) x) ∧
      IntervalIntegrable (fun x => partialV D f (u, x)) volume a b := by
  have hc : ContinuousOn (fun x => (u, x)) (Icc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  refine ⟨hf.continuousOn.comp hc hDomain, ?_, ?_⟩
  · intro x hx
    have hd := (hf.differentiableOn one_ne_zero (u, x)
      (hDomain x ⟨hx.1.le, hx.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt x
      ((hasDerivWithinAt_const x (Icc a b) u).prodMk (hasDerivWithinAt_id x (Icc a b)))
      hDomain
    have hd' : HasDerivWithinAt (fun y => f (u, y)) (partialV D f (u, x)) (Icc a b) x := hd
    exact (hd'.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
  · have hd : ContDiffOn ℝ 0 (partialV D f) D := Calc.contDiffOn_partialV hD hf
    exact (hd.continuousOn.comp hc hDomain).intervalIntegrable_of_Icc hab

/-- Graph node BD-DEC (P65-BONDI-DIFFS L.97–102), actual-family form:
the full closed-chart C3 solution regularity proves the decomposition
for every listed family in its two independent outgoing coordinates. -/
theorem bdDec_kFamily {D De : Set (ℝ × ℝ)}
    {Omega2 r phi Omega2e re phie : ℝ × ℝ → ℝ}
    {Lambda u ae a be b eps : ℝ}
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hsole : IsDoubleNullSolution 3 Lambda De Omega2e re phie)
    (hv : ∀ p ∈ D, 0 < partialV D r p)
    (hve : ∀ p ∈ De, 0 < partialV De re p)
    (hae : ae ≤ be) (ha : a ≤ b) (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hDomain : ∀ x ∈ Icc a b, (u, x) ∈ D)
    (hDomaine : ∀ x ∈ Icc ae be, (u, x) ∈ De) :
    ∀ q : KFamily,
      |q.value De Omega2e re phie (u, be) - q.scale eps * q.value D Omega2 r phi (u, b)| ≤
      |q.value De Omega2e re phie (u, ae) - q.scale eps * q.value D Omega2 r phi (u, a)| +
      (∫ x in ae..be, |partialV De (q.value De Omega2e re phie) (u, x)|) +
      ∫ x in a..b, |partialV D (q.value D Omega2 r phi) (u, x)| := by
  intro q
  exact BdFam.bdDec_of_inputs hae ha (scale_abs_le_one q heps heps1)
    (chart_slice_REG hae hsole.2.1 hDomaine (kFamily_regular hsole hve q))
    (chart_slice_REG ha hsol.2.1 hDomain (kFamily_regular hsol hv q))

end CriticalCollapse.BdFam.Source
