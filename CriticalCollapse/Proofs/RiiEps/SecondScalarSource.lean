module

public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalarIntegrand
public import CriticalCollapse.Proofs.RiiOwnerB.OutgoingSecondChart
public import CriticalCollapse.Proofs.RiiEps.EdgeErrors

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory

/-- Graph node STRIP2-G, G3 (STRIP2-CLOSE section 4.4): the exact
restarted second scalar transport on the closed physical strip, with
all three differentiated source terms and the outgoing datum retained.
Both closed edges, including the zero seam, use within-domain partials.
This analytic identity uses the actual frozen solution equations. -/
theorem second_scalar_source_representation
    {uIn uEnd wEnd L : ℝ} {Omega2 r phi : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) Omega2 r phi)
    (hr : ∀ p ∈ strip uIn uEnd wEnd, 0 < r p)
    {u w : ℝ} (huI : u ∈ Icc uIn uEnd) (hwI : w ∈ Icc wEnd 0) :
    let D := strip uIn uEnd wEnd
    partialV D (fun p => Real.sqrt (r p)*partialV D phi p) (u,w) =
      partialV D (fun p => Real.sqrt (r p)*partialV D phi p) (uEnd,w)+
        ∫ s in u..uEnd,
          -(partialV D r (s,w)^2*partialU D phi (s,w))/
              (4*r (s,w)*Real.sqrt (r (s,w)))+
          partialV D (partialV D r) (s,w)*partialU D phi (s,w)/
              (2*Real.sqrt (r (s,w)))+
          partialV D r (s,w)*partialU D (partialV D phi) (s,w)/
              (2*Real.sqrt (r (s,w))) := by
  let D := strip uIn uEnd wEnd
  have hcl : D ⊆ closure (interior D) := by
    have he : closure (interior D) = D := by
      dsimp only [D,strip]
      rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc hu.ne,
        closure_interior_Icc hw.ne]
    rw [he]
  have hseg : ∀ s ∈ Icc u uEnd, (s,w) ∈ D :=
    fun s hs => ⟨⟨huI.1.trans hs.1,hs.2⟩,hwI⟩
  have hsol2 : IsDoubleNullSolution 2 L D Omega2 r phi :=
    ⟨by norm_num,hsol.2.1,hsol.2.2.1.of_le (by norm_num),
      hsol.2.2.2.1.of_le (by norm_num),hsol.2.2.2.2.1.of_le (by norm_num),
      hsol.2.2.2.2.2⟩
  have hh := RiiOwnerB.scalarSecond_integral hsol hr huI.2 hseg
    (fun s hs => hcl (hseg s hs))
  rw [intervalIntegral.integral_symm] at hh
  simp only [sub_neg_eq_add] at hh
  dsimp only
  rw [hh]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le huI.2] at hs
  exact RiiOwnerB.secondScalar_integrand_expansion hsol2 (hseg s hs)
    (hcl (hseg s hs)) (hr _ (hseg s hs))

end CriticalCollapse.RiiEps
