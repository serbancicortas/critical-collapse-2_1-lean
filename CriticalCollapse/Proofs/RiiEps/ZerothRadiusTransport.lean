module

public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.RiiEps.EdgeErrors

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

private theorem zeroth_slice_hasDeriv {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    {u w : ℝ} (hF : DifferentiableWithinAt ℝ F D (u,w)) :
    HasDerivWithinAt (fun t => F (u,t)) (partialV D F (u,w))
      (BondiConv2.fixedUSlice D u) w := by
  exact hF.hasFDerivWithinAt.comp_hasDerivWithinAt w
    (((hasDerivAt_const w u).prodMk (hasDerivAt_id w)).hasDerivWithinAt)
    (fun _ ht => ht)

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE section 2.3(ii)): integrate
the outgoing radius derivative from N. The source width power absorbs
the outgoing-coordinate term without a radius size bootstrap. -/
theorem zeroth_radius_from_incoming_edge {a q U wEnd A C Cw : ℝ} {R : ℝ → ℝ}
    (hU : 0 < U) (hq : 0 ≤ q) (hw : wEnd < 0)
    (hW : |wEnd| ≤ 1) (hpower : |wEnd|^(q+1) ≤ Cw*U^(a+2))
    (hC : 0 ≤ C) (hR : ContDiffOn ℝ 1 R (Icc wEnd 0))
    (hedge : |R wEnd-U/2| ≤ A*U^(a+2))
    (hslope : ∀ w ∈ Icc wEnd 0,
      |derivWithin R (Icc wEnd 0) w| ≤ C*(U^(a+2)+|w|^q)) :
    ∀ w ∈ Icc wEnd 0, |R w-U/2| ≤ (A+C*(1+Cw))*U^(a+2) := by
  have hbound : ∀ w ∈ Icc wEnd 0,
      |derivWithin R (Icc wEnd 0) w| ≤ C*(U^(a+2)+|wEnd|^q) := by
    intro w hwI
    have hww : |w| ≤ |wEnd| := by
      rw [abs_of_nonpos hwI.2,abs_of_neg hw]
      linarith [hwI.1]
    exact (hslope w hwI).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.rpow_le_rpow (abs_nonneg w) hww hq)) hC)
  have hmove (w : ℝ) (hwI : w ∈ Icc wEnd 0) :
      |R w-R wEnd| ≤ C*(1+Cw)*U^(a+2) := by
    have hh := (convex_Icc wEnd 0).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => ((hR t ht).differentiableWithinAt (by norm_num)).hasDerivWithinAt)
      (fun t ht => by simpa only [Real.norm_eq_abs] using hbound t ht)
      (show wEnd ∈ Icc wEnd 0 from ⟨le_rfl,hw.le⟩) hwI
    simp only [Real.norm_eq_abs] at hh
    have hspan : |w-wEnd| ≤ |wEnd| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hwI.1),abs_of_neg hw]
      linarith [hwI.2]
    have hWp : |wEnd|^q*|wEnd| = |wEnd|^(q+1) := by
      rw [Real.rpow_add_one (abs_ne_zero.mpr hw.ne)]
    have ht := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ U^(a+2))
    have hp := hpower
    rw [← hWp] at hp
    calc
      _ ≤ C*(U^(a+2)+|wEnd|^q)*|wEnd| := hh.trans
        (mul_le_mul_of_nonneg_left hspan (by positivity))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left ht hC,
          mul_le_mul_of_nonneg_left hp hC]
  intro w hwI
  calc
    _ ≤ |R w-R wEnd|+|R wEnd-U/2| := abs_sub_le _ _ _
    _ ≤ _ := by linarith [hmove w hwI]

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE section 2.3(iii)): commute
the frozen radius partials and integrate its wave equation from N.
Both the derivative identity and closed-edge derivatives are derived from
the actual classical solution. No mixed derivative estimate is assumed. -/
theorem zeroth_incoming_derivative_from_solution
    {uIn uEnd wEnd u a A C R L : ℝ} {Omega2 r phi : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hw : wEnd < 0) (huI : u ∈ Icc uIn uEnd)
    (hU : 0 < |u|) (hW : |wEnd| ≤ 1) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hsol : IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) Omega2 r phi)
    (hlapse : ∀ w ∈ Icc wEnd 0, Omega2 (u,w) ≤ C*|u|^a)
    (hradius : ∀ w ∈ Icc wEnd 0, |r (u,w)| ≤ R*|u|)
    (hedge : |partialU (strip uIn uEnd wEnd) r (u,wEnd)+1/2| ≤ A*|u|^(a+1)) :
    ∀ w ∈ Icc wEnd 0,
      |partialU (strip uIn uEnd wEnd) r (u,w)+1/2| ≤
        (A+|L| * C*R/2)*|u|^(a+1) := by
  let D := strip uIn uEnd wEnd
  have hclosed : D ⊆ closure (interior D) := by
    dsimp [D,strip]
    rw [interior_prod_eq,interior_Icc,interior_Icc,closure_prod_eq,
      closure_Ioo hu.ne,closure_Ioo hw.ne]
  have hru : ContDiffOn ℝ 3 (partialU D r) D :=
    Calc.contDiffOn_partialU hsol.2.1 hsol.2.2.2.1
  have hrow (w : ℝ) (hwI : w ∈ Icc wEnd 0) :
      |partialV D (partialU D r) (u,w)| ≤ (|L| * C*R/2)*|u|^(a+1) := by
    have hp : (u,w) ∈ D := ⟨huI,hwI⟩
    rw [Calc.partialV_partialU_comm hsol.2.1 hclosed
      (hsol.2.2.2.1.of_le (by norm_num)) hp]
    have heq : partialU D (partialV D r) (u,w) = L*Omega2 (u,w)*r (u,w)/2 := by
      linarith [(hsol.2.2.2.2.2.2 (u,w) hp).2.1]
    rw [heq,abs_div,abs_mul,abs_mul,abs_of_pos (hsol.2.2.2.2.2.1 (u,w) hp)]
    norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hh : |L| * Omega2 (u,w)*|r (u,w)|/2 ≤
        |L| * (C*|u|^a)*(R*|u|)/2 := by gcongr; exact hlapse w hwI; exact hradius w hwI
    have he : |L| * (C*|u|^a)*(R*|u|)/2 = (|L| * C*R/2)*|u|^(a+1) := by
      rw [Real.rpow_add_one hU.ne']
      ring
    exact hh.trans_eq he
  have hd : ∀ w ∈ Icc wEnd 0,
      HasDerivWithinAt (fun t => partialU D r (u,t))
        (partialV D (partialU D r) (u,w)) (Icc wEnd 0) w := by
    intro w hwI
    exact (zeroth_slice_hasDeriv ((hru.differentiableOn (by norm_num)) (u,w)
      ⟨huI,hwI⟩)).mono (fun _ ht => ⟨huI,ht⟩)
  intro w hwI
  change |partialU D r (u,w)+1/2| ≤ _
  have hh := (convex_Icc wEnd 0).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => by simpa only [Real.norm_eq_abs] using hrow t ht)
    (show wEnd ∈ Icc wEnd 0 from ⟨le_rfl,hw.le⟩) hwI
  simp only [Real.norm_eq_abs] at hh
  have hspan : |w-wEnd| ≤ 1 := by
    have hspan : |w-wEnd| ≤ |wEnd| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hwI.1),abs_of_neg hw]
      linarith [hwI.2]
    exact hspan.trans hW
  have hmove := hh.trans (mul_le_mul_of_nonneg_left hspan
    (by positivity : 0 ≤ (|L| * C*R/2)*|u|^(a+1)))
  calc
    _ ≤ |partialU D r (u,w)-partialU D r (u,wEnd)|+
        |partialU D r (u,wEnd)+1/2| := by
      convert abs_add_le (partialU D r (u,w)-partialU D r (u,wEnd))
        (partialU D r (u,wEnd)+1/2) using 1 <;> ring
    _ ≤ _ := by nlinarith only [hmove,hedge]

end CriticalCollapse.RiiEps
