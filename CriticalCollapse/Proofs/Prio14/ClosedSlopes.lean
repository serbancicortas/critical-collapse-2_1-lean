module

public import CriticalCollapse.Proofs.MiscBGB.Families
public import Mathlib.Topology.Order.ExtrClosure

@[expose] public section

namespace CriticalCollapse.Prio14
open Set Gt36 BdBondi MiscBGB DoubleNull

/-- Graph node S2-K20, regularity helper (BDFAM-CLOSE 147–170).
The radial derivative lowers the classical within-domain regularity by one
where the outgoing radius Jacobian is nonzero. -/
theorem radial_contDiffOn {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ} {m : ℕ∞}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ (m + 1) r D)
    (hf : ContDiffOn ℝ (m + 1) f D)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0) :
    ContDiffOn ℝ m (radial D r f) D := by
  exact (contDiffOn_partialV hf hD).div (contDiffOn_partialV hr hD) hv

/-- Graph node S2-K20, regularity helper (BDFAM-CLOSE 147–170).
All eight source families are C1 in the frozen within-domain convention,
including the twice-radial gamma and radial-null families. -/
theorem kFamily_contDiffOn_one {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0) (q : KFamily) :
    ContDiffOn ℝ 1 (q.value D O r phi) D := by
  have hD := hs.2.1
  have hr4 : ContDiffOn ℝ 4 r D := hs.2.2.2.1
  have hr3 : ContDiffOn ℝ 3 r D := hr4.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hr4.of_le (by norm_num)
  have hO3 : ContDiffOn ℝ 3 O D := hs.2.2.1
  have hp3 : ContDiffOn ℝ 3 phi D := hs.2.2.2.2.1
  have hgamma : ContDiffOn ℝ 3 (bondiGamma D O r) D :=
    hO3.div (contDiffOn_partialV (n := 3) hr4 hD) hv
  have hbar : ContDiffOn ℝ 3 (bondiGammabar D r) D := by
    exact contDiffOn_const.mul (contDiffOn_partialU (n := 3) hr4 hD)
  have hg1 := radial_contDiffOn (m := 2) hD hr3 hgamma hv
  have hg2 := radial_contDiffOn (m := 1) hD hr2 hg1 hv
  have hb1 := radial_contDiffOn (m := 2) hD hr3 hbar hv
  have hb2 := radial_contDiffOn (m := 1) hD hr2 hb1 hv
  have hp1 := radial_contDiffOn (m := 2) hD hr3 hp3 hv
  have hp2 := radial_contDiffOn (m := 1) hD hr2 hp1 hv
  have hn1 := radial_contDiffOn (m := 1) hD hr2
    (contDiffOn_partialU (n := 2) hp3 hD) hv
  cases q with
  | gamma i =>
    fin_cases i
    · exact hgamma.of_le (by norm_num)
    · exact hg1.of_le (by norm_num)
    · exact hg2
  | gammabar i =>
    fin_cases i
    · exact hb1.of_le (by norm_num)
    · exact hb2
  | scalar i =>
    fin_cases i
    · exact hp1.of_le (by norm_num)
    · exact hp2
  | radialNull => exact hn1

/-- Graph node S2-K20, closed-strip regularity (BDFAM-CLOSE 147–170).
The outgoing slopes of every source family are continuous up to the
endpoint, using C3 lapse/scalar, C4 radius and a nonzero radius Jacobian. -/
theorem kFamily_slope_continuousOn {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0) (q : KFamily) :
    ContinuousOn (partialV D (q.value D O r phi)) D := by
  exact (contDiffOn_partialV (n := 0) (kFamily_contDiffOn_one hs hv q) hs.2.1).continuousOn

/-- Graph node S2-K20, passage to the closed strip (BDFAM-CLOSE 147–170).
A weighted family slope estimate on any dense subset extends to its
closure inside the same source solution domain. No change of derivative
domain is made. The exponent may be -12, -20, -100, or -8. -/
theorem kFamily_slope_bound_on_closure {D S : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {Lambda C a : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0) (hSD : S ⊆ D)
    (q : KFamily)
    (hbound : ∀ p ∈ S,
      |partialV D (q.value D O r phi) p| ≤ C * |p.1| ^ a)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpS : p ∈ closure S) (hpu : p.1 ≠ 0) :
    |partialV D (q.value D O r phi) p| ≤ C * |p.1| ^ a := by
  apply ContinuousWithinAt.closure_le hpS
    (((kFamily_slope_continuousOn hs hv q p hp).abs).mono hSD)
    (continuousWithinAt_const.mul
      ((continuous_fst.continuousAt.abs).rpow_const (Or.inl (abs_ne_zero.mpr hpu))).continuousWithinAt)
    hbound

/-- Graph node S2-AT0-E, exact remaining scalar obligation
(BDFAM-CLOSE 113–116). The source wave identity recovers the incoming
scalar derivative from the radial-null family and the controlled first
radial scalar family. This is an identity, not a scalar estimate premise. -/
theorem incoming_scalar_from_radialNull {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hi : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D)
    (hr : r p ≠ 0) (hv : partialV D r p ≠ 0) :
    partialU D phi p =
      -2 * r p * radial D r (partialU D phi) p -
      partialU D r p * radial D r phi p := by
  have hW := BdBondi.bdBondi_nullPhi_w hs hp (hi hp) hr
  unfold radial
  field_simp [hr, hv] at hW ⊢
  nlinarith only [hW]

end CriticalCollapse.Prio14
