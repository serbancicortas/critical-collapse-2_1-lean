module

public import CriticalCollapse.Proofs.RiiEps.SourceConeGeometry
public import CriticalCollapse.Proofs.RiiEps.RadialOperatorJets
public import CriticalCollapse.Proofs.NCData.Regions

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2 BdBondi

/-- Source L.2561: the first strip in the integer-n background V chart.
The lower edge is the actual perturbed matching curve, and the upper
edge is its value at the source future cutoff u_epsilon. -/
noncomputable def firstStripSourceDomain (n : ℕ) (L uIn eps : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 ≤ sourceConeCutoff eps ∧
    B0.b0Vchart n (vCurve ((1-eps)*Elem.b0c n) L p.1) ≤ p.2 ∧
    p.2 ≤ sourceStripEndpoint n L eps}

/-- Graph node RIIE1-CIN (source L.2389 and L.2561): the displayed
V-domain is exactly the image of the original physical first strip.
The definition introduces no smaller or auxiliary PDE domain. -/
theorem first_strip_source_eq_image {n : ℕ} (hn : 1 ≤ n)
    {L uIn eps : ℝ} (hL : L < 0) :
    firstStripSourceDomain n L uIn eps =
      B0.toUV n '' (NCData.regionIIEps uIn (sourceConeCutoff eps) (Elem.b0c n) L eps ∩
        {p | p.2 ≤ NCData.vCurveEps (Elem.b0c n) L eps (sourceConeCutoff eps)}) := by
  have hcurve (u : ℝ) : NCData.vCurveEps (Elem.b0c n) L eps u =
      vCurve ((1-eps)*Elem.b0c n) L u := by
    simp only [NCData.vCurveEps,NCData.zEps,NCData.cEps,NCData.alphaEps,
      vCurve,zC,alphaC,neg_mul,Real.rpow_eq_pow]
  have hcut : sourceConeCutoff eps < 0 := by
    unfold sourceConeCutoff
    exact neg_neg_of_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hcneg (u : ℝ) (hu : u < 0) :
      vCurve ((1-eps)*Elem.b0c n) L u < 0 := by
    unfold vCurve
    exact neg_neg_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hL.ne) _))
      (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _))
  have hb : sourceStripEndpoint n L eps < 0 := B0.b0Vchart_neg (hcneg _ hcut)
  ext p
  constructor
  · intro hp
    have hpu : p.1 < 0 := hp.2.1.trans_lt hcut
    have hV : p.2 < 0 := hp.2.2.2.trans_lt hb
    have hv : B0.b0vOfV n p.2 < 0 := B0.b0vOfV_neg hV
    have hinv := B0.b0Vchart_b0vOfV hn hV
    refine ⟨(p.1,B0.b0vOfV n p.2),⟨?_,?_⟩,?_⟩
    · refine ⟨hp.1,hp.2.1,?_,hv.le⟩
      rw [hcurve]
      apply (B0.b0Vchart_le_iff hn (hcneg _ hpu) hv).1
      rw [hinv]
      exact hp.2.2.1
    · change B0.b0vOfV n p.2 ≤ NCData.vCurveEps (Elem.b0c n) L eps (sourceConeCutoff eps)
      rw [hcurve]
      apply (B0.b0Vchart_le_iff hn hv (hcneg _ hcut)).1
      rw [hinv]
      exact hp.2.2.2
    · exact Prod.ext rfl hinv
  · rintro ⟨p,⟨hp,hend⟩,rfl⟩
    change p.2 ≤ NCData.vCurveEps (Elem.b0c n) L eps (sourceConeCutoff eps) at hend
    have hu : p.1 < 0 := hp.2.1.trans_lt hcut
    have hv : p.2 < 0 := hend.trans_lt (by simpa only [hcurve] using hcneg _ hcut)
    refine ⟨hp.1,hp.2.1,?_,?_⟩
    · apply (B0.b0Vchart_le_iff hn (hcneg _ hu) hv).2
      simpa only [hcurve] using hp.2.2.1
    · apply (B0.b0Vchart_le_iff hn hv (hcneg _ hcut)).2
      simpa only [hcurve] using hend

/-- Graph node RIIE1-CIN (source L.2561), vertical-section geometry:
every source first-strip section is a closed interval or the empty set. -/
theorem first_strip_source_sections (n : ℕ) (L uIn eps : ℝ) :
    ∀ u : ℝ, (fixedUSlice (firstStripSourceDomain n L uIn eps) u).OrdConnected := by
  intro u
  by_cases hu : uIn ≤ u ∧ u ≤ sourceConeCutoff eps
  · have heq : fixedUSlice (firstStripSourceDomain n L uIn eps) u =
        Icc (B0.b0Vchart n (vCurve ((1-eps)*Elem.b0c n) L u))
          (sourceStripEndpoint n L eps) := by
      ext V
      simp only [fixedUSlice,firstStripSourceDomain,mem_ofPred_eq,mem_Icc]
      tauto
    rw [heq]
    exact ordConnected_Icc
  · have heq : fixedUSlice (firstStripSourceDomain n L uIn eps) u = ∅ := by
      ext V
      simp only [fixedUSlice,firstStripSourceDomain,mem_ofPred_eq,mem_empty_iff_false]
      tauto
    rw [heq]
    exact ordConnected_empty

/-- Graph node RIIE1-CIN (source L.2561), exact incoming source slice.
Its endpoints are the two literal matching-curve values. -/
theorem first_strip_source_incoming_slice {n : ℕ} {L uIn eps : ℝ}
    (hu : uIn ≤ sourceConeCutoff eps) :
    fixedUSlice (firstStripSourceDomain n L uIn eps) uIn =
      Icc (B0.b0Vchart n (vCurve ((1-eps)*Elem.b0c n) L uIn))
        (sourceStripEndpoint n L eps) := by
  ext V
  simp only [fixedUSlice,firstStripSourceDomain,mem_ofPred_eq,mem_Icc,le_refl,true_and,hu]

/-- Graph node RIIE1-CIN (source L.2627 and L.896--898), actual
first-strip Bondi domain and jets. The cone threshold precedes the cone;
the finite epsilon cutoff precedes the solution. The two-dimensional
Bondi inverse, its full incoming radial image, C3 datum, and all radial
operator identities through order three are constructed internally. -/
theorem first_strip_source_bondi_jets (n : ℕ) (hn : 4 ≤ n)
    (L : ℝ) (hL : L < 0) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∃ epsStar > 0, epsStar ≤ 1/16 ∧
      ∀ (eps : ℝ) (Omega2 r phi : ℝ × ℝ → ℝ),
      0 < eps → eps ≤ epsStar →
      let D := firstStripSourceDomain n L uIn eps
      let a := B0.b0Vchart n (vCurve ((1-eps)*Elem.b0c n) L uIn)
      let b := sourceStripEndpoint n L eps
      let JE := fixedUSlice (bondiMap r '' D) uIn
      let fE := fun rho => phi (Function.invFunOn (bondiMap r) D (uIn,rho))
      IsDoubleNullSolution 3 L D Omega2 r phi →
      (∀ p ∈ D, 0 < partialV D r p) →
      a < b ∧ JE = Icc (r (uIn,a)) (r (uIn,b)) ∧
      ContDiffOn ℝ 3 fE JE ∧
      ∀ i : ℕ, i ≤ 3 → ∀ V ∈ Icc a b,
        iteratedDerivWithin i fE JE (r (uIn,V)) =
          ((radial D r)^[i] phi) (uIn,V) := by
  obtain ⟨U0,hU0,hU01,hgeometry⟩ := source_first_cone_geometry n hn L hL
  refine ⟨U0,hU0,hU01,?_⟩
  intro uIn hu0 hu
  obtain ⟨Eg,hEg,hEg16,hgeom⟩ := hgeometry uIn hu0 hu
  obtain ⟨hEc,hcut⟩ := source_cutoff_after_cone hu
  let Ec := Real.log 2/(|Real.log (-uIn)|+1)
  refine ⟨min Eg Ec,lt_min hEg hEc,(min_le_left _ _).trans hEg16,?_⟩
  intro eps Omega2 r phi heps hepsStar D a b JE fE hsol hpos
  have heg : eps ≤ Eg := hepsStar.trans (min_le_left _ _)
  have hec : eps ≤ Ec := hepsStar.trans (min_le_right _ _)
  obtain ⟨huCut,_⟩ := hcut eps heps hec
  obtain ⟨_,hab,_,_⟩ := hgeom eps heps heg
  have hslice : fixedUSlice D uIn = Icc a b := first_strip_source_incoming_slice huCut.le
  have hmap : MapsTo (fun V : ℝ => (uIn,V)) (Icc a b) D := by
    intro V hV
    change V ∈ fixedUSlice D uIn
    rwa [hslice]
  have hR : ContDiffOn ℝ 3 (fun V => r (uIn,V)) (Icc a b) :=
    (hsol.2.2.2.1.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn hmap
  have hF : ContDiffOn ℝ 3 (fun V => phi (uIn,V)) (Icc a b) :=
    hsol.2.2.2.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap
  have hRpos : ∀ V ∈ Icc a b, 0 < derivWithin (fun V => r (uIn,V)) (Icc a b) V := by
    intro V hV
    have he := derivWithin_fixedUSlice_eq_partialV (p := (uIn,V))
      (by simpa only [hslice] using uniqueDiffOn_Icc hab V hV)
      (hsol.2.2.2.1.differentiableOn (by norm_num) _ (hmap hV))
    have he' : derivWithin (fun V => r (uIn,V)) (Icc a b) V = partialV D r (uIn,V) := by
      simpa only [hslice] using he
    rw [he']
    exact hpos _ (hmap hV)
  obtain ⟨_,_,_,hf,hpull⟩ := radial_compact_chart hab hR hF hRpos
  have hmono : StrictMonoOn (fun V => r (uIn,V)) (Icc a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hR.continuousOn
      (fun V hV => ((hR.differentiableOn (by norm_num) V
        (interior_subset hV)).hasDerivWithinAt).mono interior_subset)
      (fun V hV => hRpos V (interior_subset hV))
  have himage : (fun V => r (uIn,V)) '' Icc a b = Icc (r (uIn,a)) (r (uIn,b)) :=
    hR.continuousOn.image_Icc_of_monotoneOn hab.le hmono.monotoneOn
  have hJE : JE = (fun V => r (uIn,V)) '' Icc a b := by
    change fixedUSlice (bondiMap r '' D) uIn = _
    rw [fixed_u_bondi_image,hslice]
  have hinj : InjOn (bondiMap r) D := gt36_injOn
    (first_strip_source_sections n L uIn eps)
    (hsol.2.2.2.1.differentiableOn (by norm_num)) hpos
  have heq := bondi_scalar_slice_eq_radial (phi := phi) hslice hinj
  refine ⟨hab,hJE.trans himage,?_,?_⟩
  · rw [hJE]
    have hf' : ContDiffOn ℝ 3 (radialSliceData r phi uIn a b)
        ((fun V => r (uIn,V)) '' Icc a b) := by
      rw [himage]
      exact hf
    exact hf'.congr heq
  · intro i hi V hV
    rw [bondi_scalar_slice_radial_jets hslice hinj i _ (mem_image_of_mem _ hV)]
    exact radialSliceData_iterated_radial hab hslice hsol.2.1
      hsol.2.2.2.1 hsol.2.2.2.2.1 hpos i hi V hV

end CriticalCollapse.RiiEps
