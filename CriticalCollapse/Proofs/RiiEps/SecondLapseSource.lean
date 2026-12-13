module

public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalar
public import CriticalCollapse.Proofs.RiiEps.EdgeErrors

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory DoubleNull

/-- Graph node STRIP2-G, second lapse row L.2715
(STRIP2-CLOSE section 4.4): the exact restarted second logarithmic lapse
transport on the closed physical strip. The differentiated wave source
retains both scalar products and the cosmological term. Commutation and
the lapse derivative identity follow from the actual frozen solution.
This identity does not assert the remaining uniform integral estimate. -/
theorem second_lapse_source_representation
    {uIn uEnd wEnd L : ℝ} {Omega2 r phi : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) Omega2 r phi)
    {u w : ℝ} (huI : u ∈ Icc uIn uEnd) (hwI : w ∈ Icc wEnd 0) :
    let D := strip uIn uEnd wEnd
    partialV D (partialV D (fun p => Real.log (Omega2 p))) (u,w) =
      partialV D (partialV D (fun p => Real.log (Omega2 p))) (uEnd,w)+
        ∫ s in u..uEnd,
          partialU D (partialV D phi) (s,w)*partialV D phi (s,w)+
          partialU D phi (s,w)*partialV D (partialV D phi) (s,w)-
          (L/2)*Omega2 (s,w)*partialV D (fun p => Real.log (Omega2 p)) (s,w) := by
  let D := strip uIn uEnd wEnd
  let logO : ℝ × ℝ → ℝ := fun p => Real.log (Omega2 p)
  let g : ℝ × ℝ → ℝ := fun p => partialU D phi p*partialV D phi p-(L/2)*Omega2 p
  have hcl : D ⊆ closure (interior D) := by
    have he : closure (interior D) = D := by
      dsimp only [D,strip]
      rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc hu.ne,
        closure_interior_Icc hw.ne]
    rw [he]
  have hseg : ∀ s ∈ Icc u uEnd, (s,w) ∈ D :=
    fun s hs => ⟨⟨huI.1.trans hs.1,hs.2⟩,hwI⟩
  have hlog : ContDiffOn ℝ 3 logO D :=
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hPU : ContDiffOn ℝ 2 (partialU D phi) D :=
    contDiffOn_partialU hsol.2.2.2.2.1 hsol.2.1
  have hPV : ContDiffOn ℝ 2 (partialV D phi) D :=
    contDiffOn_partialV hsol.2.2.2.2.1 hsol.2.1
  have hg : ContDiffOn ℝ 1 g D :=
    ((hPU.mul hPV).sub (contDiffOn_const.mul (hsol.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)))).of_le (by norm_num)
  have ht : EqOn (partialU D (partialV D logO)) (fun p => -g p) D := by
    intro p hp
    have hh := (hsol.2.2.2.2.2.2 p hp).2.2.1
    dsimp only [logO,g]
    linarith only [hh]
  have hh := RiiOwnerB.differentiatedTransport_integral hsol.2.1
    (contDiffOn_partialV hlog hsol.2.1) hg ht huI.2 hseg (fun s hs => hcl (hseg s hs))
  rw [intervalIntegral.integral_symm] at hh
  simp only [sub_neg_eq_add] at hh
  dsimp only
  rw [hh]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le huI.2] at hs
  let p : ℝ × ℝ := (s,w)
  have hp : p ∈ D := hseg s hs
  have hdO := (hsol.2.2.1.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have hdU := (hPU.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have hdV := (hPV.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have hdg := (hdU.mul hdV).sub (hdO.const_mul (L/2))
  change HasFDerivWithinAt g _ D p at hdg
  have heLog : partialV D logO p = (Omega2 p)⁻¹*partialV D Omega2 p := by
    have hdlog := hdO.log (hsol.2.2.2.2.2.1 p hp).ne'
    rw [partialV_eq_of_hasFDerivWithinAt hdlog (hsol.2.1 p hp)]
    simp only [partialV,smul_apply,smul_eq_mul]
    rfl
  have heO : partialV D Omega2 p = Omega2 p*partialV D logO p := by
    rw [heLog]
    field_simp [(hsol.2.2.2.2.2.1 p hp).ne']
  change partialV D g p = _
  rw [partialV_eq_of_hasFDerivWithinAt hdg (hsol.2.1 p hp)]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
  change partialU D phi p*partialV D (partialV D phi) p+
    partialV D phi p*partialV D (partialU D phi) p-(L/2)*partialV D Omega2 p = _
  rw [← partialU_partialV_comm (hsol.2.2.2.2.1.of_le (by norm_num)) hsol.2.1 hp (hcl hp),heO]
  ring

end CriticalCollapse.RiiEps
