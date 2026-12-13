module

public import CriticalCollapse.Proofs.RiiEps.BootstrapCoefficients
public import CriticalCollapse.Proofs.RiiEps.ZerothRadiusTransport

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE section 2.3), actual-field
analytic coefficient argument. The two log bootstrap bounds, approximate
comparisons and first-order N data yield every selected Z0 clause.
Radius and incoming-radius errors are proved from N by the wave equation;
neither is assumed in the interior. This helper does not supply the
unproved full RR-64-B1 graph export or the source chart construction. -/
theorem zeroth_field_coefficients_from_bootstrap
    {a q L A B Cw uIn uEnd wEnd : ℝ} {Omega2 r phi gA rvA : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hA : 0 ≤ A) (hB : 1 ≤ B) (hCw : 0 ≤ Cw)
    (hu : uIn < uEnd) (huEnd : uEnd < 0) (hIn : |uIn| ≤ 1)
    (hw : wEnd < 0) (hW : |wEnd| ≤ 1)
    (hwidth : |wEnd|^(q+1) ≤ Cw*|uEnd|^(a+2))
    (hsol : IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) Omega2 r phi)
    (hpositive : ∀ p ∈ strip uIn uEnd wEnd,
      0 < partialV (strip uIn uEnd wEnd) r p)
    (happrox : ∀ p ∈ strip uIn uEnd wEnd,
      let d := |p.1|^(a+2)+|p.2|^q
      d/B ≤ rvA p ∧ rvA p ≤ B*d ∧
      |p.1|^a/(B*d) ≤ gA p ∧ gA p ≤ B*|p.1|^a/d)
    (hH3 : ∀ p ∈ strip uIn uEnd wEnd,
      |Real.log (bondiGamma (strip uIn uEnd wEnd) Omega2 r p/gA p)| ≤ (1/2 : ℝ))
    (hH4 : ∀ p ∈ strip uIn uEnd wEnd,
      |Real.log (partialV (strip uIn uEnd wEnd) r p/rvA p)| ≤ (1/2 : ℝ))
    (hN : ∀ u ∈ Icc uIn uEnd,
      |r (u,wEnd)-|u|/2| ≤ A*|u|^(a+2) ∧
      |partialU (strip uIn uEnd wEnd) r (u,wEnd)+1/2| ≤ A*|u|^(a+1)) :
    ∀ p ∈ strip uIn uEnd wEnd,
      let d := |p.1|^(a+2)+|p.2|^q
      let g := bondiGamma (strip uIn uEnd wEnd) Omega2 r p
      d/(2*B) ≤ partialV (strip uIn uEnd wEnd) r p ∧
      partialV (strip uIn uEnd wEnd) r p ≤ (2*B)*d ∧
      gA p/2 ≤ g ∧ g ≤ 2*gA p ∧
      |p.1|^a/((2*B)*d) ≤ g ∧ g ≤ (2*B)*|p.1|^a/d ∧
      |p.1|^a/(4*B^2) ≤ Omega2 p ∧ Omega2 p ≤ (4*B^2)*|p.1|^a ∧
      |r p-|p.1|/2| ≤ (A+2*B*(1+Cw))*|p.1|^(a+2) ∧
      |partialU (strip uIn uEnd wEnd) r p+1/2| ≤
        (A+|L| * (4*B^2)*(A+2*B*(1+Cw)+1)/2)*|p.1|^(a+1) := by
  let D := strip uIn uEnd wEnd
  have hB0 : 0 < B := by linarith
  have hU (p : ℝ × ℝ) (hp : p ∈ D) : 0 < |p.1| ∧ |p.1| ≤ 1 := by
    have hpneg : p.1 < 0 := hp.1.2.trans_lt huEnd
    have hInneg : uIn < 0 := hu.trans huEnd
    refine ⟨abs_pos.mpr hpneg.ne,?_⟩
    have hle : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hpneg,abs_of_neg hInneg]
      linarith [hp.1.1]
    exact hle.trans hIn
  have hgeom (p : ℝ × ℝ) (hp : p ∈ D) :=
    bootstrap_geometric_coefficients hB (Real.rpow_pos_of_pos (hU p hp).1 a)
      ((Real.rpow_pos_of_pos (hU p hp).1 (a+2)).trans_le
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg p.2) q))) (hpositive p hp)
      (div_pos (hsol.2.2.2.2.2.1 p hp) (hpositive p hp)) (happrox p hp) (hH3 p hp) (hH4 p hp)
  have hlapse (p : ℝ × ℝ) (hp : p ∈ D) :
      |p.1|^a/(4*B^2) ≤ Omega2 p ∧ Omega2 p ≤ (4*B^2)*|p.1|^a := by
    have hg := hgeom p hp
    have hid : (Omega2 p/partialV (strip uIn uEnd wEnd) r p)*
        partialV (strip uIn uEnd wEnd) r p = Omega2 p :=
      div_mul_cancel₀ _ (hpositive p hp).ne'
    rw [hid] at hg
    exact hg.2.2.2.2.2.2
  have hradius (u : ℝ) (huI : u ∈ Icc uIn uEnd) :
      ∀ w ∈ Icc wEnd 0, |r (u,w)-|u|/2| ≤ (A+2*B*(1+Cw))*|u|^(a+2) := by
    have hp : (u,0) ∈ D := ⟨huI,⟨hw.le,le_rfl⟩⟩
    have hTU : |uEnd| ≤ |u| := by
      rw [abs_of_neg huEnd,abs_of_neg (huI.2.trans_lt huEnd)]
      linarith [huI.2]
    have hwidthU : |wEnd|^(q+1) ≤ Cw*|u|^(a+2) :=
      hwidth.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg uEnd) hTU (by linarith)) hCw)
    have hR : ContDiffOn ℝ 1 (fun w => r (u,w)) (Icc wEnd 0) :=
      (hsol.2.2.2.1.of_le (by norm_num)).comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun _ ht => ⟨huI,ht⟩)
    have hslope : ∀ w ∈ Icc wEnd 0,
        |derivWithin (fun t => r (u,t)) (Icc wEnd 0) w| ≤
          (2*B)*(|u|^(a+2)+|w|^q) := by
      intro w hwI
      have hslice : HasDerivWithinAt (fun t => r (u,t)) (partialV D r (u,w))
          (Icc wEnd 0) w :=
        (hsol.2.2.2.1.differentiableOn (by norm_num) (u,w) ⟨huI,hwI⟩).hasFDerivWithinAt.comp_hasDerivWithinAt w
          (((hasDerivAt_const w u).prodMk (hasDerivAt_id w)).hasDerivWithinAt)
          (fun _ ht => ⟨huI,ht⟩)
      rw [hslice.derivWithin (uniqueDiffOn_Icc hw w hwI),
        abs_of_pos (hpositive (u,w) ⟨huI,hwI⟩)]
      exact (hgeom (u,w) ⟨huI,hwI⟩).2.1
    convert zeroth_radius_from_incoming_edge (hU _ hp).1 hq hw hW hwidthU
      (by positivity : 0 ≤ 2*B) hR (hN u huI).1 hslope using 1 <;> ring
  have hrsize (p : ℝ × ℝ) (hp : p ∈ D) : |r p| ≤ (A+2*B*(1+Cw)+1)*|p.1| := by
    have hpow : |p.1|^(a+2) ≤ |p.1| := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (hU p hp).1 (hU p hp).2
        (show (1 : ℝ) ≤ a+2 by linarith)
    have hmove := (hradius p.1 hp.1 p.2 hp.2).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))
    have hh := abs_sub_le (r p) (|p.1|/2) 0
    rw [sub_zero,sub_zero,abs_of_nonneg (by positivity : 0 ≤ |p.1|/2)] at hh
    nlinarith only [hh,hmove,abs_nonneg p.1]
  intro p hp
  have hru := zeroth_incoming_derivative_from_solution hu hw hp.1 (hU p hp).1 hW
    (by positivity : 0 ≤ 4*B^2) (by positivity : 0 ≤ A+2*B*(1+Cw)+1) hsol
    (fun w hwI => (hlapse (p.1,w) ⟨hp.1,hwI⟩).2)
    (fun w hwI => hrsize (p.1,w) ⟨hp.1,hwI⟩) (hN p.1 hp.1).2 p.2 hp.2
  have hg := hgeom p hp
  exact ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2.1,hg.2.2.2.2.2.1,
    (hlapse p hp).1,(hlapse p hp).2,hradius p.1 hp.1 p.2 hp.2,hru⟩

end CriticalCollapse.RiiEps
