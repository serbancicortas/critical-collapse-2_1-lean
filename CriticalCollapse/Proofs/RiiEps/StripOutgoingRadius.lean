module

public import CriticalCollapse.Proofs.RiiEps.StripSourceApproximateWeights
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Elem NCData GammaCe Rrx294 RrChainA RrChainC Gt36

/-- Graph node RIIE2-M (L.2686–2689): the radius wave equation propagates
a positive outgoing Jacobian from the terminal cone backwards on the
closed strip of a solution with nonnegative area radius. -/
theorem strip_radius_partialV_pos {L uIn uEnd wEnd : ℝ}
    {O r phi : ℝ × ℝ → ℝ} (hL : L < 0)
    (hsol : IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) O r phi)
    (hr : ∀ p ∈ strip uIn uEnd wEnd, 0 ≤ r p)
    (hedge : ∀ w ∈ Icc wEnd 0, 0 < partialV (strip uIn uEnd wEnd) r (uEnd,w)) :
    ∀ p ∈ strip uIn uEnd wEnd, 0 < partialV (strip uIn uEnd wEnd) r p := by
  let P := strip uIn uEnd wEnd
  have hV : ContDiffOn ℝ 3 (partialV P r) P :=
    Calc.contDiffOn_partialV hsol.2.1 hsol.2.2.2.1
  rintro ⟨u,w⟩ ⟨hu,hw⟩
  have hmap : MapsTo (fun t : ℝ => (t,w)) (Icc uIn uEnd) P := fun t ht => ⟨ht,hw⟩
  have hderiv (t : ℝ) (ht : t ∈ Icc uIn uEnd) :
      HasDerivWithinAt (fun s => partialV P r (s,w))
        (partialU P (partialV P r) (t,w)) (Icc uIn uEnd) t := by
    unfold partialU
    exact ((hV.differentiableOn (by norm_num)) _ (hmap ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_id t).hasDerivWithinAt.prodMk (hasDerivWithinAt_const t _ w)) hmap
  have hanti : AntitoneOn (fun t => partialV P r (t,w)) (Icc uIn uEnd) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hderiv t ht).continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).mono interior_subset)
    intro t ht
    have hp := hmap (interior_subset ht)
    have hwave := (hsol.2.2.2.2.2.2 (t,w) hp).2.1
    have hsign : L * O (t,w) * r (t,w) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hL.le (hsol.2.2.2.2.2.1 _ hp).le) (hr _ hp)
    linarith only [hwave, hsign]
  exact (hedge w hw).trans_le (hanti hu ⟨hu.1.trans hu.2,le_rfl⟩ hu.2)

/-- Graph node RIIE2-M (L.2686–2687): differentiating the prescribed
radius trace in the renormalized coordinate gives the positive terminal
Jacobian, including at the endpoints of the outgoing interval. -/
theorem strip_prescribed_outgoing_radius_pos (n : ℕ) {L uIn eps V0 : ℝ}
    (he : 0 < eps) (huEnd : uIn ≤ sourceConeCutoff eps) (hV0 : 0 ≤ V0)
    (D : NonCollapsingInteriorData (sourceConeCutoff eps) eps L)
    (E : NonCollapsingExteriorData D (epsilonSeam (b0c n) L eps)
      (epsilonVSeam n (b0c n) L eps) V0) :
    let uEnd := sourceConeCutoff eps
    let VEnd := sourceStripEndpoint n L eps
    let gammaB := fun V => E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)
    let w := sourceRenormalizedCoordinate n eps gammaB
    let P := strip uIn uEnd (w VEnd)
    ∀ r : ℝ × ℝ → ℝ, DifferentiableOn ℝ r P →
    (∀ V ∈ Icc VEnd 0, r (uEnd,w V) = E.radius (uEnd,V)) →
    ∀ z ∈ Icc (w VEnd) 0, 0 < partialV P r (uEnd,z) := by
  intro uEnd VEnd gammaB w P r hr htrace z hz
  have hEnd : epsilonVSeam n (b0c n) L eps = VEnd := by
    simp only [VEnd,epsilonVSeam,epsilonSeam,Eps290.vCurveEps_eq_vCurve,
      NCData.cEps,sourceStripEndpoint,sourceConeCutoff,uEps]
  have hVE : VEnd < 0 := by
    rw [← hEnd]
    exact (rrP_actualVSeamUnit D E he).1
  let I := Icc VEnd 0
  have hto (V : ℝ) (hV : V ∈ I) : V ∈ Icc (epsilonVSeam n (b0c n) L eps) V0 :=
    ⟨by simpa only [hEnd] using hV.1, hV.2.trans hV0⟩
  let jac := fun V => (2*|uEnd|^((b0c n)^2)/gammaB V)^(eps*(2-eps))
  have hw (V : ℝ) (hV : V ∈ I) : HasDerivWithinAt w (jac V) I V :=
    ((renormalizedCoordinate (a := (b0c n)^2) E
      (by simpa only [hEnd] using hVE.le) hV0 (hto V hV)).2.2.2.2).mono (fun v hv => hto v hv)
  obtain ⟨hmono,_⟩ := renormalizedCoordinate_strictMono (a := (b0c n)^2) E
    (by simpa only [hEnd] using hVE.le) hV0
  have hmono' : MonotoneOn w I := fun x hx y hy hxy =>
    hmono.monotoneOn (hto x hx) (hto y hy) hxy
  have hzero : w 0 = 0 := by simp [w,sourceRenormalizedCoordinate]
  have himage : w '' I = Icc (w VEnd) 0 := by
    rw [← hzero]
    have hcont : ContinuousOn w I := fun v hv => (hw v hv).continuousWithinAt
    exact hcont.image_Icc_of_monotoneOn hVE.le hmono'
  obtain ⟨V,hV,rfl⟩ : z ∈ w '' I := by rwa [himage]
  have hmap (v : ℝ) (hv : v ∈ I) : (uEnd,w v) ∈ P :=
    ⟨⟨huEnd,le_rfl⟩,himage ▸ mem_image_of_mem w hv⟩
  have hderiv := (hr _ (hmap V hV)).hasFDerivWithinAt.comp_hasDerivWithinAt V
    ((hasDerivWithinAt_const V I uEnd).prodMk (hw V hV)) hmap
  have hdata := (E.solution.2.2.2.1.differentiableOn (by norm_num) _
    (E.cone V (hto V hV))).hasFDerivWithinAt.comp_hasDerivWithinAt V
    ((hasDerivWithinAt_const V I uEnd).prodMk (hasDerivAt_id V).hasDerivWithinAt)
    (fun v hv => E.cone v (hto v hv))
  have heq := (uniqueDiffOn_Icc hVE V hV).eq_deriv _ hderiv
    (hdata.congr htrace (htrace V hV))
  rw [show (0,jac V) = jac V • ((0,1) : ℝ × ℝ) by simp] at heq
  have hprod : jac V * partialV P r (uEnd,w V) = partialV E.domain E.radius (uEnd,V) := by
    simpa only [partialV,ContinuousLinearMap.map_smul,smul_eq_mul] using heq
  have hjac : 0 < jac V :=
    Real.rpow_pos_of_pos (div_pos
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr (uEps_neg he).ne) _))
      (div_pos (E.solution.2.2.2.2.2.1 _ (E.cone V (hto V hV)))
        (E.dRadius_pos V (hto V hV)))) _
  have hquot : partialV P r (uEnd,w V) = partialV E.domain E.radius (uEnd,V) / jac V :=
    (eq_div_iff hjac.ne').mpr (by rw [mul_comm]; exact hprod)
  rw [hquot]
  exact div_pos (E.dRadius_pos V (hto V hV)) hjac

end CriticalCollapse.RiiEps
