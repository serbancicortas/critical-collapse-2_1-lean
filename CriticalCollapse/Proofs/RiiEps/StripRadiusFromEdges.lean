module

public import CriticalCollapse.Proofs.RiiEps.StripOutgoingRadius

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- For STRIP2-Z0 and RIIE2-M (STRIP2-CLOSE §2.3), positive incoming radius
and positive terminal radius derivative imply positive radius and positive
outgoing radius derivative on the closed strip. A last nonpositive radius
would lie on a slice where the radius is increasing from the incoming edge. -/
theorem strip_radius_pos_from_edges {L uIn uEnd wEnd : ℝ}
    {O r phi : ℝ × ℝ → ℝ} (hL : L < 0)
    (hsol : IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) O r phi)
    (hN : ∀ u ∈ Icc uIn uEnd, 0 < r (u,wEnd))
    (hC : ∀ w ∈ Icc wEnd 0, 0 < partialV (strip uIn uEnd wEnd) r (uEnd,w)) :
    ∀ p ∈ strip uIn uEnd wEnd,
      r (p.1,wEnd) ≤ r p ∧ 0 < r p ∧ 0 < partialV (strip uIn uEnd wEnd) r p := by
  let D := strip uIn uEnd wEnd
  have hreg := hsol.2.2.2.1
  have hvreg := Calc.contDiffOn_partialV hsol.2.1 hreg
  have hrmono (u : ℝ) (hu : u ∈ Icc uIn uEnd)
      (hpos : ∀ w ∈ Icc wEnd 0, 0 ≤ partialV D r (u,w)) :
      MonotoneOn (fun w => r (u,w)) (Icc wEnd 0) := by
    have hder (w : ℝ) (hw : w ∈ Icc wEnd 0) :
        HasDerivWithinAt (fun s => r (u,s)) (partialV D r (u,w)) (Icc wEnd 0) w :=
      ((hreg.differentiableOn (by norm_num)) (u,w) ⟨hu,hw⟩).hasFDerivWithinAt.comp_hasDerivWithinAt w
        ((hasDerivWithinAt_const w _ u).prodMk (hasDerivAt_id w).hasDerivWithinAt)
        (fun _ hs => ⟨hu,hs⟩)
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun w hw => (hder w hw).continuousWithinAt)
      (fun w hw => (hder w (interior_subset hw)).mono interior_subset)
      (fun w hw => hpos w (interior_subset hw))
  have hrpos : ∀ p ∈ D, 0 < r p := by
    by_contra! hbad
    let B := D ∩ r ⁻¹' Iic (0 : ℝ)
    have hBn : B.Nonempty := by
      obtain ⟨p,hp,hrp⟩ := hbad
      exact ⟨p,hp,hrp⟩
    have hDcompact : IsCompact D := isCompact_Icc.prod isCompact_Icc
    have hBclosed : IsClosed B :=
      hreg.continuousOn.preimage_isClosed_of_isClosed hDcompact.isClosed isClosed_Iic
    have hBcompact : IsCompact B :=
      hDcompact.of_isClosed_subset hBclosed inter_subset_left
    obtain ⟨⟨u,w⟩,⟨⟨hu,hw⟩,huw⟩,hmax⟩ :=
      hBcompact.exists_isMaxOn hBn continuous_fst.continuousOn
    have hvpos (v : ℝ) (hv : v ∈ Icc wEnd 0) : 0 < partialV D r (u,v) := by
      have hmap : MapsTo (fun t : ℝ => (t,v)) (Icc u uEnd) D :=
        fun _ ht => ⟨⟨hu.1.trans ht.1,ht.2⟩,hv⟩
      have hder (t : ℝ) (ht : t ∈ Icc u uEnd) :
          HasDerivWithinAt (fun s => partialV D r (s,v))
            (partialU D (partialV D r) (t,v)) (Icc u uEnd) t := by
        unfold partialU
        exact ((hvreg.differentiableOn (by norm_num)) (t,v) (hmap ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
          ((hasDerivAt_id t).hasDerivWithinAt.prodMk (hasDerivWithinAt_const t _ v)) hmap
      have hanti : AntitoneOn (fun t => partialV D r (t,v)) (Icc u uEnd) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (fun t ht => (hder t ht).continuousWithinAt)
          (fun t ht => (hder t (interior_subset ht)).mono interior_subset)
        intro t ht
        have htD := hmap (interior_subset ht)
        have hut : u < t := (show t ∈ Ioo u uEnd by
          simpa only [interior_Icc] using ht).1
        have hrt : 0 < r (t,v) := by
          by_contra! hrt
          exact (not_lt_of_ge (hmax (show (t,v) ∈ B from ⟨htD,hrt⟩))) hut
        have hwave := (hsol.2.2.2.2.2.2 (t,v) htD).2.1
        have hsign : L * O (t,v) * r (t,v) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hL.le (hsol.2.2.2.2.2.1 _ htD).le) hrt.le
        linarith only [hwave,hsign]
      exact (hC v hv).trans_le (hanti ⟨le_rfl,hu.2⟩ ⟨hu.2,le_rfl⟩ hu.2)
    have hle := hrmono u hu (fun v hv => (hvpos v hv).le)
      ⟨le_rfl,hw.1.trans hw.2⟩ hw hw.1
    exact (not_lt_of_ge (show r (u,w) ≤ 0 from huw)) ((hN u hu).trans_le hle)
  have hvpos := strip_radius_partialV_pos hL hsol (fun p hp => (hrpos p hp).le) hC
  intro p hp
  exact ⟨hrmono p.1 hp.1 (fun w hw => (hvpos (p.1,w) ⟨hp.1,hw⟩).le)
    ⟨le_rfl,hp.2.1.trans hp.2.2⟩ hp.2 hp.2.1,hrpos p hp,hvpos p hp⟩

/-- For RIIE2-M (STRIP2-CLOSE §2.3), the incoming radius estimate yields
the bulk radius lower bound on shrinking the incoming-cone cutoff.
The cutoff depends on the fixed incoming coefficient and precedes
the cone and terminal data. -/
theorem strip_radius_lower_from_incoming_estimate (A : ℝ) (hA : 0 ≤ A) :
    ∃ U0 > 0, U0 ≤ 1 ∧
      ∀ {a L uIn uEnd wEnd : ℝ} {O r phi : ℝ × ℝ → ℝ},
        0 ≤ a → |uIn| ≤ U0 → uEnd < 0 → L < 0 →
        IsDoubleNullSolution 3 L (strip uIn uEnd wEnd) O r phi →
        (∀ u ∈ Icc uIn uEnd, |r (u,wEnd)-|u|/2| ≤ A*|u|^(a+2)) →
        (∀ w ∈ Icc wEnd 0, 0 < partialV (strip uIn uEnd wEnd) r (uEnd,w)) →
        ∀ p ∈ strip uIn uEnd wEnd,
          |p.1|/4 ≤ r p ∧ 0 < partialV (strip uIn uEnd wEnd) r p := by
  let U0 : ℝ := 1/(4*(A+1))
  have hU0 : 0 < U0 := by dsimp [U0]; positivity
  have hU01 : U0 ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*(A+1))).mpr (by linarith)
  refine ⟨U0,hU0,hU01,?_⟩
  intro a L uIn uEnd wEnd O r phi ha huIn huEnd hL hsol hdatum hC
  have hN (u : ℝ) (hu : u ∈ Icc uIn uEnd) : |u|/4 ≤ r (u,wEnd) := by
    have hu0 : u < 0 := hu.2.trans_lt huEnd
    have huPos : 0 < |u| := abs_pos.mpr hu0.ne
    have huSmall : |u| ≤ U0 := by
      calc
        |u| ≤ |uIn| := by rw [abs_of_neg hu0,abs_of_neg (hu.1.trans_lt hu0)]; linarith [hu.1]
        _ ≤ U0 := huIn
    have hpow : |u|^(a+2) ≤ |u|^2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge huPos (huSmall.trans hU01) (by linarith)
    have hprod : A*|u| ≤ 1/4 := by
      calc
        A*|u| ≤ (A+1)*U0 := mul_le_mul (by linarith) huSmall huPos.le (by positivity)
        _ = 1/4 := by
          dsimp [U0]
          field_simp [show A+1 ≠ 0 by linarith]
    have hquad : A*|u|^2 ≤ |u|/4 := by
      calc
        A*|u|^2 = (A*|u|)*|u| := by ring
        _ ≤ (1/4)*|u| := mul_le_mul_of_nonneg_right hprod huPos.le
        _ = |u|/4 := by ring
    have hdiff := (hdatum u hu).trans ((mul_le_mul_of_nonneg_left hpow hA).trans hquad)
    linarith [(abs_le.mp hdiff).1]
  have h := strip_radius_pos_from_edges hL hsol
    (fun u hu => (div_pos (abs_pos.mpr (hu.2.trans_lt huEnd).ne) (by norm_num)).trans_le
      (hN u hu)) hC
  intro p hp
  exact ⟨(hN p.1 hp.1).trans (h p hp).1, (h p hp).2.2⟩

end CriticalCollapse.RiiEps
