module

public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalar
public import CriticalCollapse.Proofs.Ria279.LapseRectangle
public import CriticalCollapse.Proofs.RiiEps.EdgeErrors

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Filter MeasureTheory DoubleNull

private theorem stripIntegral_continuousOn {uIn uEnd wEnd u : ℝ} {Q : ℝ × ℝ → ℝ}
    (huw : u ∈ Icc uIn uEnd) (hw : wEnd ≤ 0)
    (hQ : ContinuousOn Q (strip uIn uEnd wEnd)) :
    ContinuousOn (fun w => ∫ s in u..uEnd, Q (s,w)) (Icc wEnd 0) := by
  let clampU := fun s : ℝ => max u (min uEnd s)
  let clampW := fun w : ℝ => max wEnd (min 0 w)
  have hclamp : ∀ s w : ℝ, (clampU s,clampW w) ∈ strip uIn uEnd wEnd := by
    intro s w
    exact ⟨⟨huw.1.trans (le_max_left _ _),max_le huw.2 (min_le_left _ _)⟩,
      ⟨le_max_left _ _,max_le hw (min_le_left _ _)⟩⟩
  let f := fun p : ℝ × ℝ => Q (clampU p.1,clampW p.2)
  have hf : Continuous f :=
    hQ.comp_continuous (by dsimp only [clampU,clampW]; fun_prop)
      (fun p => hclamp p.1 p.2)
  have hi : Continuous (fun w : ℝ => ∫ s in u..uEnd, f (s,w)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun w s : ℝ => f (s,w)) (hf.comp continuous_swap) u uEnd
  apply hi.continuousOn.congr
  intro w hwI
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le huw.2] at hs
  change Q (s,w) = Q (clampU s,clampW w)
  rw [show clampU s = s by dsimp [clampU]; rw [min_eq_right hs.2,max_eq_right hs.1],
    show clampW w = w by dsimp [clampW]; rw [min_eq_right hwI.2,max_eq_right hwI.1]]

/-- Graph node STRIP2-G, G4 for the scalar (STRIP2-CLOSE §4.5):
twice commute the weighted scalar transport on the closed strip. The
second commutation differentiates the restarted integral in the interior
of the transverse interval. Continuity gives the identities at both
ends. The solution uses the source C³ scalar regularity. -/
theorem third_scalar_source_representation
    {uIn uEnd wEnd L : ℝ} {Omega2 r phi : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) Omega2 r phi)
    (hr : ∀ p ∈ strip uIn uEnd wEnd, 0 < r p)
    {u w : ℝ} (huI : u ∈ Icc uIn uEnd) (hwI : w ∈ Icc wEnd 0) :
    let D := strip uIn uEnd wEnd
    let F := fun p => Real.sqrt (r p)*partialV D phi p
    let G := fun p => (1/(2*Real.sqrt (r p)))*partialV D r p*partialU D phi p
    partialV D (partialV D F) (u,w) =
      partialV D (partialV D F) (uEnd,w)+
        ∫ s in u..uEnd, partialV D (partialV D G) (s,w) := by
  let D := strip uIn uEnd wEnd
  let J := Icc wEnd 0
  let F := fun p => Real.sqrt (r p)*partialV D phi p
  let G := fun p => (1/(2*Real.sqrt (r p)))*partialV D r p*partialU D phi p
  have hD := hsol.2.1
  have hcl : D ⊆ closure (interior D) := by
    have he : closure (interior D) = D := by
      dsimp only [D,strip]
      rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc hu.ne,
        closure_interior_Icc hw.ne]
    rw [he]
  have hrect : Icc u uEnd ×ˢ J ⊆ D := fun p hp =>
    ⟨⟨huI.1.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hFv : ContDiffOn ℝ 1 (partialV D F) D := by
    apply contDiffOn_partialV (n := 1) _ hD
    exact ((hsol.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).sqrt
      (fun p hp => (hr p hp).ne')).mul
      (contDiffOn_partialV hsol.2.2.2.2.1 hD)
  have hGv : ContDiffOn ℝ 1 (partialV D G) D := by
    apply contDiffOn_partialV (n := 1) _ hD
    have hsq : ContDiffOn ℝ 2 (fun p => Real.sqrt (r p)) D :=
      (hsol.2.2.2.1.of_le (by norm_num)).sqrt (fun p hp => (hr p hp).ne')
    have hquot : ContDiffOn ℝ 2 (fun p => 1/(2*Real.sqrt (r p))) D :=
      contDiffOn_const.div (contDiffOn_const.mul hsq) (fun p hp =>
        mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hr p hp)).ne')
    exact (hquot.mul (contDiffOn_partialV (hsol.2.2.2.1.of_le (by norm_num)) hD)).mul
      (contDiffOn_partialU hsol.2.2.2.2.1 hD)
  have hfirst : EqOn (fun z => partialV D F (u,z))
      (fun z => partialV D F (uEnd,z)+∫ s in u..uEnd, partialV D G (s,z)) J := by
    intro z hz
    have hh := RiiOwnerB.scalarSecond_integral hsol hr huI.2
      (fun s hs => hrect (show (s,z) ∈ Icc u uEnd ×ˢ J from ⟨hs,hz⟩))
      (fun s hs => hcl (hrect (show (s,z) ∈ Icc u uEnd ×ˢ J from ⟨hs,hz⟩)))
    rw [intervalIntegral.integral_symm] at hh
    simpa only [sub_neg_eq_add] using hh
  have hslice (s : ℝ) (hs : s ∈ Icc uIn uEnd) (z : ℝ) (hz : z ∈ Ioo wEnd 0) :
      HasDerivAt (fun y => partialV D F (s,y)) (partialV D (partialV D F) (s,z)) z := by
    have hline : HasDerivWithinAt (fun y : ℝ => (s,y)) ((0 : ℝ),1) J z :=
      (hasDerivWithinAt_const z J s).prodMk (hasDerivWithinAt_id z J)
    have hd := hFv.differentiableOn (by norm_num) (s,z) ⟨hs,⟨hz.1.le,hz.2.le⟩⟩
    have hh := hd.hasFDerivWithinAt.comp_hasDerivWithinAt z hline (fun y hy => ⟨hs,hy⟩)
    exact hh.hasDerivAt (Icc_mem_nhds hz.1 hz.2)
  have hinner : EqOn (fun z => partialV D (partialV D F) (u,z))
      (fun z => partialV D (partialV D F) (uEnd,z)+
        ∫ s in u..uEnd, partialV D (partialV D G) (s,z)) (Ioo wEnd 0) := by
    intro z hz
    have hi := Ria279.ribLapse2_rectangle_integral_derivative huI.2 hz.1 hz.2 hD hGv hrect
    have hright := (hslice uEnd ⟨hu.le,le_rfl⟩ z hz).add hi
    have he := hfirst.eventuallyEq_of_mem (Icc_mem_nhds hz.1 hz.2)
    exact (hslice u huI z hz).unique (hright.congr_of_eventuallyEq he)
  have hFvv := (contDiffOn_partialV (n := 0) hFv hD).continuousOn
  have hGvv := (contDiffOn_partialV (n := 0) hGv hD).continuousOn
  have hsliceC (s : ℝ) (hs : s ∈ Icc uIn uEnd) :
      ContinuousOn (fun z => partialV D (partialV D F) (s,z)) J :=
    hFvv.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨hs,hz⟩)
  have hclosed := hinner.of_subset_closure (hsliceC u huI)
    ((hsliceC uEnd ⟨hu.le,le_rfl⟩).add (stripIntegral_continuousOn huI hw.le hGvv))
    Ioo_subset_Icc_self (by rw [closure_Ioo hw.ne])
  exact hclosed hwI

end CriticalCollapse.RiiEps
