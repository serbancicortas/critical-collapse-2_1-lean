module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.PaperIncomingRange
public import CriticalCollapse.Proofs.Prio4.FirstStripTransportDomains
public import CriticalCollapse.Proofs.LocRi191.Radius

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Geom LocRi191 MeasureTheory

set_option autoImplicit false

/-- The normalized centre fixes the incoming radius derivative throughout
a closed mixed carrier by the radius equation. -/
private theorem mixedIncomingRadiusIdentity
    {a t v Λ : ℝ} (hat : a < t) (htv : t < v)
    {Ω r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ (kM a t v) Ω r φ)
    (hCentre : HasCenterData (kM a t v) F Ω r φ) :
    ∀ u ∈ Icc a t, partialU (kM a t v) r (u,v) + 1 / 2 =
      (Λ / 2) * ∫ w in u..v, Ω (u,w) * r (u,w) := by
  intro u hu
  let D := kM a t v
  have hDiag (s : ℝ) (hs : s ∈ Icc a t) : (s,s) ∈ D :=
    ⟨hs.1,hs.2,le_rfl,hs.2.trans htv.le⟩
  have hAt := hDiag u hu
  have huV := hu.2.trans htv.le
  have hDiffDiag : UniqueDiffWithinAt ℝ {s : ℝ | ((s,s) : ℝ × ℝ) ∈ D} u :=
    (uniqueDiffOn_Icc hat u hu).mono hDiag
  have hU := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    (hSol.2.2.2.1.differentiableOn (by norm_num) _ hAt)
    (fun s hs => (hCentre.1 (s,s) hs).2.mpr rfl) hDiffDiag (hSol.2.1 _ hAt) hAt
  rw [(hCentre.2 (u,u) hAt rfl).1] at hU
  have hR : partialU D r (u,u) = -(1/2 : ℝ) := by linarith
  have hSeg (w : ℝ) (hw : w ∈ uIcc u v) : (u,w) ∈ D := by
    rw [uIcc_of_le huV] at hw
    exact ⟨hu.1,hu.2,hw.1,hw.2⟩
  exact improveA3_partialU_identity hSol hSeg
    (fun w hw => Prio4.firstStrip_mixedCarrier_subset_closureInterior hat htv (hSeg w hw)) hR

/-- With equal terminal radius and the same centre normalization, the
lower seam radius defect is exactly a signed double integral of the
difference of radius times lapse on the closed lower mixed carrier. -/
theorem mainNoncollapsing_lowerSeamRadiusDefect
    {a t v Λ : ℝ} (hat : a < t) (htv : t < v)
    {Ω r φ Ωε rε φε : ℝ × ℝ → ℝ} {F Fε : ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ (kM a t v) Ω r φ)
    (hSolε : IsDoubleNullSolution 2 Λ (kM a t v) Ωε rε φε)
    (hCentre : HasCenterData (kM a t v) F Ω r φ)
    (hCentreε : HasCenterData (kM a t v) Fε Ωε rε φε)
    (hTrace : rε (t,v) = r (t,v)) :
    rε (a,v) - r (a,v) =
      -(Λ / 2) * (∫ u in a..t,
        ∫ w in u..v, (Ωε (u,w) * rε (u,w) - Ω (u,w) * r (u,w))) := by
  let D := kM a t v
  have hEdge (u : ℝ) (hu : u ∈ uIcc a t) : (u,v) ∈ D := by
    rw [uIcc_of_le hat.le] at hu
    exact ⟨hu.1,hu.2,hu.2.trans htv.le,le_rfl⟩
  have hBase := Energy2.integral_partialU_segment hSol.2.1
    (hSol.2.2.2.1.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)) hEdge
  have hPert := Energy2.integral_partialU_segment hSolε.2.1
    (hSolε.2.2.2.1.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)) hEdge
  have hDiff : (∫ u in a..t, partialU D rε (u,v) - partialU D r (u,v)) =
      -(rε (a,v) - r (a,v)) := by
    have hCont (R : ℝ × ℝ → ℝ) (hR : ContDiffOn ℝ 2 R D) :
        IntervalIntegrable (fun u => partialU D R (u,v)) volume a t :=
      ((contDiffOn_partialU (n := 1) hR hSol.2.1).continuousOn.comp
        (by fun_prop) hEdge).intervalIntegrable
    rw [intervalIntegral.integral_sub (hCont rε (hSolε.2.2.2.1.of_le (by norm_num)))
      (hCont r (hSol.2.2.2.1.of_le (by norm_num))), hBase, hPert, hTrace]
    ring
  have hIntegral : (∫ u in a..t, partialU D rε (u,v) - partialU D r (u,v)) =
      (Λ / 2) * (∫ u in a..t, ∫ w in u..v, (Ωε (u,w) * rε (u,w) - Ω (u,w) * r (u,w))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hat.le] at hu
    have hSeg (w : ℝ) (hw : w ∈ uIcc u v) : (u,w) ∈ D := by
      rw [uIcc_of_le (hu.2.trans htv.le)] at hw
      exact ⟨hu.1,hu.2,hw.1,hw.2⟩
    have hCont (O R : ℝ × ℝ → ℝ) (hO : ContinuousOn O D) (hR : ContinuousOn R D) :
        IntervalIntegrable (fun w => O (u,w) * R (u,w)) volume u v :=
      ((hO.mul hR).comp (by fun_prop) hSeg).intervalIntegrable
    dsimp only
    rw [intervalIntegral.integral_sub (hCont Ωε rε hSolε.2.2.1.continuousOn hSolε.2.2.2.1.continuousOn)
      (hCont Ω r hSol.2.2.1.continuousOn hSol.2.2.2.1.continuousOn)]
    linarith only [mixedIncomingRadiusIdentity hat htv hSol hCentre u hu,
      mixedIncomingRadiusIdentity hat htv hSolε hCentreε u hu]
  linarith only [hDiff,hIntegral]

/-- The strict paper-chart margin is equivalent to an upper bound on the
signed integral. The allowed positive error is exactly the background
radius gap divided by the coefficient of the wave equation. -/
theorem mainNoncollapsing_lowerSeamMargin_iff_integral
    {a t v Λ rZero : ℝ} (hat : a < t) (htv : t < v) (hΛ : Λ < 0)
    {Ω r φ Ωε rε φε : ℝ × ℝ → ℝ} {F Fε : ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ (kM a t v) Ω r φ)
    (hSolε : IsDoubleNullSolution 2 Λ (kM a t v) Ωε rε φε)
    (hCentre : HasCenterData (kM a t v) F Ω r φ)
    (hCentreε : HasCenterData (kM a t v) Fε Ωε rε φε)
    (hTrace : rε (t,v) = r (t,v)) :
    rε (a,v) < rZero ↔
      (∫ u in a..t, ∫ w in u..v, (Ωε (u,w) * rε (u,w) - Ω (u,w) * r (u,w))) <
        (rZero - r (a,v)) / (-(Λ / 2)) := by
  have hDefect := mainNoncollapsing_lowerSeamRadiusDefect hat htv hSol hSolε hCentre hCentreε hTrace
  rw [lt_div_iff₀ (show 0 < -(Λ / 2) by linarith), mul_comm, ← hDefect]
  exact (sub_lt_sub_iff_right (r (a,v))).symm

/-- A nonpositive integrated defect suffices for the strict lower M4
endpoint inequality, using the strict background radius gap to zero. -/
theorem mainNoncollapsing_lowerSeamMargin_of_integral
    {a t v Λ rZero : ℝ} (hat : a < t) (htv : t < v) (hΛ : Λ < 0)
    {Ω r φ Ωε rε φε : ℝ × ℝ → ℝ} {F Fε : ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ (kM a t v) Ω r φ)
    (hSolε : IsDoubleNullSolution 2 Λ (kM a t v) Ωε rε φε)
    (hCentre : HasCenterData (kM a t v) F Ω r φ)
    (hCentreε : HasCenterData (kM a t v) Fε Ωε rε φε)
    (hTrace : rε (t,v) = r (t,v)) (hGap : r (a,v) < rZero)
    (hSign : (∫ u in a..t, ∫ w in u..v, (Ωε (u,w) * rε (u,w) - Ω (u,w) * r (u,w))) ≤ 0) :
    rε (a,v) < rZero := by
  have hDefect := mainNoncollapsing_lowerSeamRadiusDefect hat htv hSol hSolε hCentre hCentreε hTrace
  have hNonpos := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ -(Λ / 2) by linarith) hSign
  exact (sub_nonpos.mp (hDefect.symm ▸ hNonpos)).trans_lt hGap

/-- At the actual lower mixed cut, the M4 existence statement is equivalent
to the signed integral bound. Both solution fields are restricted to the same
closed carrier before applying the radius equation. -/
theorem mainNoncollapsing_lowerPartners_iff_integral
    {n : ℕ} (hn : 1 ≤ n) {a t v V₀ Λ : ℝ}
    (hat : a < t) (htv : t < v) (hv : v < 0) (hΛ : Λ < 0) (hV₀ : 0 ≤ V₀)
    {Ωb rb φb Ω r φ Ωε rε φε : ℝ × ℝ → ℝ} {F Fε : ℝ → ℝ}
    (hFull : IsDoubleNullSolution 3 Λ (B0.b0P n a V₀) Ωb rb φb)
    (hSlopeB : ∀ p ∈ B0.b0P n a V₀, 0 < partialV (B0.b0P n a V₀) rb p)
    (hAgreement : EqOn (rb ∘ B0.toUV n) r (B0.b0D a))
    (hPaper : IsDoubleNullSolution 3 Λ (B0.b0D a) Ω r φ)
    (hSolε : IsDoubleNullSolution 3 Λ (kM a t v) Ωε rε φε)
    (hCentre : HasCenterData (B0.b0D a) F Ω r φ)
    (hCentreε : HasCenterData (kM a t v) Fε Ωε rε φε)
    (hSlopeε : ∀ p ∈ kM a t v, 0 < partialV (kM a t v) rε p)
    (hTrace : rε (t,v) = r (t,v)) :
    (∀ w ∈ Icc a v, ∃ w', (a,w') ∈ B0.b0D a ∧ rε (a,w) = r (a,w')) ↔
      (∫ u in a..t, ∫ w in u..v, (Ωε (u,w) * rε (u,w) - Ω (u,w) * r (u,w))) <
        (rb (a,0) - r (a,v)) / (-(Λ / 2)) := by
  have ha : a < 0 := hat.trans (htv.trans hv)
  have hav : a < v := hat.trans htv
  let D := kM a t v
  have hSub : D ⊆ B0.b0D a := fun _ hp => ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt hv⟩
  have hSol := Model2.isDoubleNullSolution_mono hPaper hSub hSolε.2.1
  have hCentre' := hasCenterData_restrict (gtContU_solution_two hPaper) hCentre hSub hSolε.2.1
  have hMap : MapsTo (fun w : ℝ => (a,w)) (Icc a v) D :=
    fun _ hw => ⟨le_rfl,hat.le,hw.1,hw.2⟩
  have hDer (w : ℝ) (hw : w ∈ Icc a v) :=
    Bnc181.hasDerivWithinAt_slice_v (hSolε.2.2.2.1.differentiableOn (by norm_num) _ (hMap hw)) hMap
  have hMono : StrictMonoOn (fun w => rε (a,w)) (Icc a v) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a v)
      (fun w hw => (hDer w hw).continuousWithinAt)
      (fun w hw => (hDer w (interior_subset hw)).mono interior_subset)
      (fun w hw => hSlopeε _ (hMap (interior_subset hw)))
  have hMem := hMap (show a ∈ Icc a v from ⟨le_rfl,hav.le⟩)
  have hBgZero := (hCentre.1 (a,a) (hSub hMem)).2.mpr rfl
  have hPertZero := (hCentreε.1 (a,a) hMem).2.mpr rfl
  exact (mainNoncollapsing_incomingPaperPartners_iff hn ha hav.le hV₀ hFull hSlopeB
    hAgreement hBgZero hPertZero hMono.monotoneOn).trans
      (mainNoncollapsing_lowerSeamMargin_iff_integral hat htv hΛ
        (gtContU_solution_two hSol) (gtContU_solution_two hSolε) hCentre' hCentreε hTrace)

end CriticalCollapse.Cond
