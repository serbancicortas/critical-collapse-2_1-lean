module

public import CriticalCollapse.Proofs.RiiOwnerB.LapseTransport
public import CriticalCollapse.Proofs.RiiEps.EdgeErrors

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): both exact
restarted square-root scalar transports on the actual closed strip.
The radius condition is a primitive analytic input to this helper.
The wave identities are imported from the landed RiiOwnerB calculus;
closed-edge commutation and both segment containments are proved here. -/
theorem first_scalar_source_representations
    {uIn uEnd wEnd L : ℝ} {Omega2 r phi : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 2 L (strip uIn uEnd wEnd) Omega2 r phi)
    (hr : ∀ p ∈ strip uIn uEnd wEnd, 0 < r p)
    {u w : ℝ} (huI : u ∈ Icc uIn uEnd) (hwI : w ∈ Icc wEnd 0) :
    let D := strip uIn uEnd wEnd
    (Real.sqrt (r (u,w))*partialV D phi (u,w) =
      Real.sqrt (r (uEnd,w))*partialV D phi (uEnd,w)+
        ∫ s in u..uEnd, partialV D r (s,w)*partialU D phi (s,w)/
          (2*Real.sqrt (r (s,w)))) ∧
    (Real.sqrt (r (u,w))*partialU D phi (u,w) =
      Real.sqrt (r (u,wEnd))*partialU D phi (u,wEnd)-
        ∫ t in wEnd..w, partialU D r (u,t)*partialV D phi (u,t)/
          (2*Real.sqrt (r (u,t)))) := by
  let D := strip uIn uEnd wEnd
  have hcl : D ⊆ closure (interior D) := by
    have he : closure (interior D) = D := by
      dsimp only [D,strip]
      rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc hu.ne,
        closure_interior_Icc hw.ne]
    rw [he]
  have hsegU : ∀ s ∈ Icc u uEnd, (s,w) ∈ D :=
    fun s hs => ⟨⟨huI.1.trans hs.1,hs.2⟩,hwI⟩
  have hsegV : ∀ t ∈ Icc wEnd w, (u,t) ∈ D :=
    fun t ht => ⟨huI,⟨ht.1,ht.2.trans hwI.2⟩⟩
  refine ⟨?_,?_⟩
  · have hh := RiiOwnerB.weightedWave_integral hsol huI.2 hsegU
      (fun s hs => hr _ (hsegU s hs))
    rw [intervalIntegral.integral_symm] at hh
    have he : (∫ s in u..uEnd,
        (1/(2*Real.sqrt (r (s,w))))*partialV D r (s,w)*partialU D phi (s,w)) =
        ∫ s in u..uEnd, partialV D r (s,w)*partialU D phi (s,w)/(2*Real.sqrt (r (s,w))) := by
      apply intervalIntegral.integral_congr
      intro s hs
      ring
    rw [he] at hh
    simpa only [sub_neg_eq_add] using hh
  · have hR : ContDiffOn ℝ 1 (fun p => Real.sqrt (r p)) D :=
      (hsol.2.2.2.1.of_le (by norm_num)).sqrt (fun p hp => (hr p hp).ne')
    have hP : ContDiffOn ℝ 1 (partialU D phi) D :=
      DoubleNull.contDiffOn_partialU hsol.2.2.2.2.1 hsol.2.1
    have hh := RiiOwnerB.partialV_integral hsol.2.1 (hR.mul hP) hwI.1 hsegV
    have he : (∫ t in wEnd..w,
        partialV D (fun p => Real.sqrt (r p)*partialU D phi p) (u,t)) =
        -(∫ t in wEnd..w,
          partialU D r (u,t)*partialV D phi (u,t)/(2*Real.sqrt (r (u,t)))) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hwI.1] at ht
      exact RiiOwnerB.weightedWave_partialV hsol (hsegV t ht)
        (hcl (hsegV t ht)) (hr _ (hsegV t ht))
    rw [he] at hh
    simpa only [sub_eq_add_neg] using hh

end CriticalCollapse.RiiEps
