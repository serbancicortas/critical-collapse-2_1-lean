module

public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Proofs.RiiEps.EdgeErrors

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36

/-- Graph node RIIE2-M (STRIP2-CLOSE §§2.1–2.3 and L.2686):
the H3 and H4 logarithmic ratios agree in the original and renormalized
charts. The diagonal radius identity follows from the ordinary chain
rule within the closed outgoing interval, even at its endpoints. -/
theorem strip_bootstrap_rechart {L a uIn uEnd VEnd V u J : ℝ}
    {w : ℝ → ℝ} {O r Onew rnew : ℝ × ℝ → ℝ}
    (hVE : VEnd < 0) (hV : V ∈ Icc VEnd 0) (hu : u ∈ Icc uIn uEnd)
    (hw : MapsTo w (Icc VEnd 0) (Icc (w VEnd) 0))
    (hd : HasDerivWithinAt w J (Icc VEnd 0) V) (hJ : 0 < J)
    (hr : DifferentiableOn ℝ r (strip uIn uEnd VEnd))
    (hrnew : DifferentiableOn ℝ rnew (strip uIn uEnd (w VEnd)))
    (htrace : ∀ p ∈ strip uIn uEnd VEnd, rnew (p.1,w p.2) = r p)
    (hlapse : ∀ s ∈ Icc uIn uEnd, Onew (s,w V) = O (s,V)/J) :
    let D := strip uIn uEnd VEnd
    let Dnew := strip uIn uEnd (w VEnd)
    let g := bondiGamma D O r
    let gnew := bondiGamma Dnew Onew rnew
    let R := partialV D r
    let Rnew := partialV Dnew rnew
    Real.log (gnew (u,w V)/gammaApprox L a uEnd gnew (u,w V)) =
      Real.log (g (u,V)/gammaApprox L a uEnd g (u,V)) ∧
    Real.log (Rnew (u,w V)/radiusVApprox L a uEnd gnew Rnew (u,w V)) =
      Real.log (R (u,V)/radiusVApprox L a uEnd g R (u,V)) := by
  dsimp only
  let D := strip uIn uEnd VEnd
  let Dnew := strip uIn uEnd (w VEnd)
  let R := partialV D r
  let Rnew := partialV Dnew rnew
  let g := bondiGamma D O r
  let gnew := bondiGamma Dnew Onew rnew
  have hR (s : ℝ) (hs : s ∈ Icc uIn uEnd) : Rnew (s,w V) = R (s,V)/J := by
    have hD (t : ℝ) (ht : t ∈ Icc VEnd 0) : (s,t) ∈ D := ⟨hs,ht⟩
    have hDnew (t : ℝ) (ht : t ∈ Icc VEnd 0) : (s,w t) ∈ Dnew := ⟨hs,hw ht⟩
    have horig := (hr _ (hD V hV)).hasFDerivWithinAt.comp_hasDerivWithinAt V
      ((hasDerivWithinAt_const V (Icc VEnd 0) s).prodMk
        (hasDerivAt_id V).hasDerivWithinAt) hD
    have hnew := (hrnew _ (hDnew V hV)).hasFDerivWithinAt.comp_hasDerivWithinAt V
      ((hasDerivWithinAt_const V (Icc VEnd 0) s).prodMk hd) hDnew
    have hderiv := (uniqueDiffOn_Icc hVE V hV).eq_deriv _ hnew
      (horig.congr (fun t ht => htrace (s,t) (hD t ht)) (htrace (s,V) (hD V hV)))
    rw [show (0,J) = J • ((0,1) : ℝ × ℝ) by simp] at hderiv
    apply (eq_div_iff hJ.ne').mpr
    simpa only [D,Dnew,R,Rnew,partialV,ContinuousLinearMap.map_smul,smul_eq_mul,mul_comm]
      using hderiv
  have hg (s : ℝ) (hs : s ∈ Icc uIn uEnd) : gnew (s,w V) = g (s,V) := by
    change Onew (s,w V)/Rnew (s,w V) = O (s,V)/R (s,V)
    rw [hlapse s hs,hR s hs,div_div_div_cancel_right₀ hJ.ne']
  have hEnd : uEnd ∈ Icc uIn uEnd := ⟨hu.1.trans hu.2,le_rfl⟩
  have hga : gammaApprox L a uEnd gnew (u,w V) = gammaApprox L a uEnd g (u,V) := by
    simp only [gammaApprox,invGammaApprox,hg uEnd hEnd]
  have hra : radiusVApprox L a uEnd gnew Rnew (u,w V) =
      radiusVApprox L a uEnd g R (u,V)/J := by
    simp only [radiusVApprox,hga,hR uEnd hEnd,hg uEnd hEnd,div_eq_mul_inv]
    ring
  change Real.log (gnew (u,w V)/gammaApprox L a uEnd gnew (u,w V)) =
    Real.log (g (u,V)/gammaApprox L a uEnd g (u,V)) ∧
    Real.log (Rnew (u,w V)/radiusVApprox L a uEnd gnew Rnew (u,w V)) =
    Real.log (R (u,V)/radiusVApprox L a uEnd g R (u,V))
  rw [hg u hu,hga,hR u hu,hra,div_div_div_cancel_right₀ hJ.ne']
  exact ⟨rfl,rfl⟩

end CriticalCollapse.RiiEps
