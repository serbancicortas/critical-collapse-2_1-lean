module

public import CriticalCollapse.Proofs.DoubleNull.Diffeo
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set MeasureTheory intervalIntegral DoubleNull

/-- The outgoing coordinate of arXiv v1 L.2745: its integrand is
`[2 |u_epsilon|^(c^2) / gamma(u_epsilon,v(V))]^(epsilon(2-epsilon))`.
The lower integration endpoint is exactly zero. -/
noncomputable def stripOutgoingCoordinate (uE c eps : ℝ) (gamma : ℝ → ℝ)
    (V : ℝ) : ℝ :=
  ∫ z in 0..V, (2 * |uE| ^ (c ^ 2) / gamma z) ^ (eps * (2 - eps))

/-- Paper L2686: the source outgoing coordinate fixes zero, directly
from its defining integral. -/
theorem stripOutgoingCoordinate_zero (uE c eps : ℝ) (gamma : ℝ → ℝ) :
    stripOutgoingCoordinate uE c eps gamma 0 = 0 := by
  simp [stripOutgoingCoordinate]

/-- Paper L2686: the inverse of the actual source coordinate fixes zero.
Injectivity is the chart property; no independent inverse-at-zero identity
is assumed. -/
theorem stripOutgoingCoordinate_inverse_zero {uE c eps : ℝ} {gamma : ℝ → ℝ}
    {I : Set ℝ} (h0 : (0 : ℝ) ∈ I)
    (hinj : InjOn (stripOutgoingCoordinate uE c eps gamma) I) :
    Function.invFunOn (stripOutgoingCoordinate uE c eps gamma) I 0 = 0 := by
  have h := hinj.leftInvOn_invFunOn h0
  simpa only [stripOutgoingCoordinate_zero] using h

/-- Paper L2686 and STRIP2-CLOSE section 4: a reparametrization of the
outgoing coordinate leaves the frozen partialU unchanged, including at
the boundary. Domains and differentiability are within-domain throughout. -/
theorem partialU_outgoing_pullback {D E : Set (ℝ × ℝ)} {I : Set ℝ}
    {chi : ℝ → ℝ} {chi' : ℝ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hE : UniqueDiffWithinAt ℝ E p) (hI : MapsTo Prod.snd E I)
    (hmap : MapsTo (fun q : ℝ × ℝ => (q.1, chi q.2)) E D)
    (hchi : HasDerivWithinAt chi chi' I p.2)
    (hf : DifferentiableWithinAt ℝ f D (p.1, chi p.2)) :
    partialU E (fun q => f (q.1, chi q.2)) p = partialU D f (p.1, chi p.2) := by
  have h := partial_comp_reparam (a := id) (b := chi) (a' := 1)
    (I := univ) hE (fun _ _ => mem_univ _) hI hmap
    (hasDerivWithinAt_id p.1 univ) hchi hf
  simpa only [id_eq, one_mul] using h.1

/-- Paper L2686 and the first-strip seam N: the scalar-u transfer
is a consequence of the common source field and the outgoing chart
construction. This applies equally to the radius. -/
theorem outgoing_seam_transfer {D E F : Set (ℝ × ℝ)} {I J : Set ℝ}
    {chi psi : ℝ → ℝ} {chi' psi' u w z : ℝ} {f : ℝ × ℝ → ℝ}
    (hE : UniqueDiffWithinAt ℝ E (u, w))
    (hF : UniqueDiffWithinAt ℝ F (u, z))
    (hI : MapsTo Prod.snd E I) (hJ : MapsTo Prod.snd F J)
    (hmapE : MapsTo (fun q : ℝ × ℝ => (q.1, chi q.2)) E D)
    (hmapF : MapsTo (fun q : ℝ × ℝ => (q.1, psi q.2)) F D)
    (hchi : HasDerivWithinAt chi chi' I w)
    (hpsi : HasDerivWithinAt psi psi' J z)
    (hseam : chi w = psi z)
    (hf : DifferentiableWithinAt ℝ f D (u, chi w)) :
    f (u, chi w) = f (u, psi z) ∧
    partialU E (fun q => f (q.1, chi q.2)) (u, w) =
      partialU F (fun q => f (q.1, psi q.2)) (u, z) := by
  refine ⟨by rw [hseam], ?_⟩
  rw [partialU_outgoing_pullback hE hI hmapE hchi hf]
  have hf' : DifferentiableWithinAt ℝ f D (u, psi z) := by simpa only [hseam] using hf
  rw [partialU_outgoing_pullback hF hJ hmapF hpsi hf', hseam]

/-- Paper L2686: when an increasing source chart maps its lower
endpoint to w_epsilon and fixes zero, its inverse sends the entire
closed outgoing strip interval back to [V_epsilon,0]. -/
theorem outgoing_inverse_range {f fi : ℝ → ℝ} {v w : ℝ}
    (hv : v ≤ 0)
    (hchart : IsIncrDiffeoOn 3 f fi (Icc v 0) (Icc w 0))
    (h0 : f 0 = 0) (hleft : f v = w) :
    fi 0 = 0 ∧ fi w = v ∧ ∀ t ∈ Icc w 0, fi t ∈ Icc v 0 := by
  have hz := hchart.leftInvOn (right_mem_Icc.mpr hv)
  have hl := hchart.leftInvOn (left_mem_Icc.mpr hv)
  rw [h0] at hz
  rw [hleft] at hl
  exact ⟨hz, hl, fun _ ht => hchart.mapsTo_inv ht⟩

end CriticalCollapse.MiscBGB
