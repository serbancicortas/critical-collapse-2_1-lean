module

public import CriticalCollapse.Proofs.BnChainC.Development
public import CriticalCollapse.Proofs.BnChainB.GaugeData
public import CriticalCollapse.Proofs.CextO.Forward
public import CriticalCollapse.Proofs.RrChainD.OutgoingTraceUniqueness

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Function DoubleNull CentreExt Geom Gt36Q.Gluing BnChainB

/-- BN-12. Regular centres on both
sides fix the lapse at the seam vertex from the common radius trace.
Raychaudhuri then identifies the lapse along the entire closed seam. -/
theorem bn12_seam_lapse {Λ c b : ℝ} {ΩB rB φB ΩF rF φF : ℝ × ℝ → ℝ}
    (hc : 0 < c) (hcb : c < b)
    (hB : IsDoubleNullSolution 3 Λ (centreLeftPiece 0 c b) ΩB rB φB)
    (hF : IsDoubleNullSolution 3 Λ (centreTriangle c b) ΩF rF φF)
    (hRCB : GluingRegularCentre Λ (centreLeftPiece 0 c b) ΩB rB)
    (hRCF : GluingRegularCentre Λ (centreTriangle c b) ΩF rF)
    (hr : ∀ w ∈ Icc c b, rB (c,w) = rF (c,w))
    (hφ : ∀ w ∈ Icc c b, φB (c,w) = φF (c,w))
    (hpos : ∀ w ∈ Icc c b, 0 < partialV (centreLeftPiece 0 c b) rB (c,w)) :
    ∀ w ∈ Icc c b, ΩB (c,w) = ΩF (c,w) := by
  have hconeB (w : ℝ) (hw : w ∈ Icc c b) :
      (c,w) ∈ centreLeftPiece 0 c b := ⟨⟨hc.le,hw.1,hw.2⟩,by change c ≤ c; rfl⟩
  have hconeF (w : ℝ) (hw : w ∈ Icc c b) :
      (c,w) ∈ centreTriangle c b := ⟨le_rfl,hw.1,hw.2⟩
  have hslope (w : ℝ) (hw : w ∈ Icc c b) :
      partialV (centreLeftPiece 0 c b) rB (c,w) =
        partialV (centreTriangle c b) rF (c,w) := by
    have dB := GammaCe.trace_hasDerivWithinAt hconeB
      (hB.2.2.2.1.differentiableOn (by norm_num) _ (hconeB w hw))
    have dF := GammaCe.trace_hasDerivWithinAt hconeF
      (hF.2.2.2.1.differentiableOn (by norm_num) _ (hconeF w hw))
    have hunique := uniqueDiffOn_Icc hcb w hw
    exact ((dB.congr (fun v hv => (hr v hv).symm) (hr w hw).symm).derivWithin hunique).symm.trans
      (dF.derivWithin hunique)
  have hcc : c ∈ Icc c b := ⟨le_rfl,hcb.le⟩
  obtain ⟨G⟩ := C3xK.bn09_triangular_geometry hc hcb
  have firstB := BPIds2.gt04_centre_firstOrder
    (C3xK.bn09_regularCentre hB hRCB (fun _ hp => hp.1.2.1) G.segmentsL) (hconeB c hcc)
  have firstF := BPIds2.gt04_centre_firstOrder
    (C3xK.bn09_regularCentre hF hRCF (fun _ hp => hp.2.1) G.segmentsR) (hconeF c hcc)
  refine RrChainD.strip2G_outgoingLapse_unique hcb hB hF hconeB hconeF hr hφ ?_ ?_
  · intro w hw
    rw [← hslope w hw]
    exact hpos w hw
  · rw [firstB.2.2.1,firstF.2.2.1,hslope c hcc]

/-- BN-11/BN-12. A common increasing
null coordinate on both axes preserves the regular centre and the
positive outgoing radius derivative under the explicit pullback. -/
private theorem bn12_chart_centre {Λ a b c d : ℝ} {D E : Set (ℝ × ℝ)}
    {G Gi : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (R : IsNullReparam 4 G Gi G Gi (Icc a b) (Icc c d) (Icc a b) (Icc c d) D E)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hRC : GluingRegularCentre Λ D Ω r) :
    let Ωm := fun p : ℝ × ℝ => Ω (Gi p.1,Gi p.2)/
      (derivWithin G (Icc a b) (Gi p.1)*derivWithin G (Icc a b) (Gi p.2))
    let rm := fun p : ℝ × ℝ => r (Gi p.1,Gi p.2)
    GluingRegularCentre Λ E Ωm rm ∧
      ∀ p ∈ E, 0 < partialV D r (Gi p.1,Gi p.2) → 0 < partialV E rm p := by
  intro Ωm rm
  have hmass (q : ℝ × ℝ) (hq : q ∈ D) :
      hawkingMass Λ E Ωm rm (G q.1,G q.2) = hawkingMass Λ D Ω r q ∧
      SignType.sign (partialV E rm (G q.1,G q.2)) = SignType.sign (partialV D r q) := by
    exact hawkingMass_sign_reparam R
      (φ := fun p : ℝ × ℝ => φ (Gi p.1,Gi p.2))
      (fun z hz => by simp only [rm,R.hf.leftInvOn (R.sub hz).1,R.hg.leftInvOn (R.sub hz).2])
      (fun z hz => by simp only [R.hf.leftInvOn (R.sub hz).1,R.hg.leftInvOn (R.sub hz).2])
      (fun z hz => by simp only [Ωm,R.hf.leftInvOn (R.sub hz).1,R.hg.leftInvOn (R.sub hz).2])
      hs hq
  have preimage (p : ℝ × ℝ) (hp : p ∈ E) : (Gi p.1,Gi p.2) ∈ D := (R.mem hp).1
  have imageEq (p : ℝ × ℝ) (hp : p ∈ E) : (G (Gi p.1),G (Gi p.2)) = p := (R.mem hp).2.1
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro t ht
    exact hRC.radiusZero _ (preimage _ ht)
  · intro p hp hlt
    have hpre := preimage p hp
    have hltImage : (G (Gi p.1),G (Gi p.2)).1 < (G (Gi p.1),G (Gi p.2)).2 := by
      rw [imageEq p hp]
      exact hlt
    have hstrict := (R.hf.strictMonoOn.lt_iff_lt (R.sub hpre).1 (R.sub hpre).2).mp hltImage
    exact hRC.radiusPositive _ hpre hstrict
  · intro t ht
    have eq := (hmass _ (preimage _ ht)).1
    rw [imageEq _ ht] at eq
    exact eq.trans (hRC.massZero _ (preimage _ ht))
  · intro p hp hpos
    have eq := (hmass _ (preimage _ hp)).2
    rw [imageEq _ hp, sign_pos hpos] at eq
    exact sign_eq_one_iff.mp eq

/-- BN-12. Start with the backward
solution in its paper polygon and the forward solution in area-radius
gauge on the outgoing cone. The two gauges and the shared cone are
identified before applying BN-09 and restricting the glued solution. -/
theorem bn12_development_from_source_gauges {Λ rIn a e b : ℝ}
    {ΩB rB φB ΩF rF φF : ℝ × ℝ → ℝ}
    (hrIn : 0 < rIn) (hae : a < e) (heb : e < b)
    (hmargin : rIn < rB (a,b))
    (hB : IsDoubleNullSolution 3 Λ (kM a e b) ΩB rB φB)
    (hRCB : GluingRegularCentre Λ (kM a e b) ΩB rB)
    (hpos : ∀ p ∈ kM a e b, 0 < partialV (kM a e b) rB p)
    (hΩa : ΩB (a,a) = 1) (hra : partialV (kM a e b) rB (a,a) = 1/2)
    (hF : IsDoubleNullSolution 3 Λ (centreTriangle 0 (2*rB (e,b))) ΩF rF φF)
    (hRCF : GluingRegularCentre Λ (centreTriangle 0 (2*rB (e,b))) ΩF rF)
    (hFdata : ∀ w ∈ Icc 0 (2*rB (e,b)),
      rF (0,w) = w/2 ∧ φF (0,w) = coneDatum e e b rB φB (w/2)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDevelopment 3 Λ rIn (coneDatum a a b rB φB) (domainOfDependence rIn) Ω r φ := by
  let G := fun x => 2*rB (a,x)
  let Gi := invFunOn G (Icc a b)
  let g := fun x => 2*rB (e,x)
  let gi := invFunOn g (Icc e b)
  let H := G ∘ gi
  let Hi := g ∘ Gi
  let B := 2*rB (a,b)
  let L := 2*rB (e,b)
  let c := G e
  have ha : (a,a) ∈ kM a e b := ⟨le_rfl,hae.le,le_rfl,(hae.trans heb).le⟩
  have hcone (t : ℝ) (ht : t ∈ Icc a e) (x : ℝ) (hx : x ∈ Icc t b) :
      (t,x) ∈ kM a e b := ⟨ht.1,ht.2,hx.1,hx.2⟩
  have hchart (t : ℝ) (ht : t ∈ Icc a e) (htb : t < b) :
      IsIncrDiffeoOn 4 (fun x => 2*rB (t,x)) (invFunOn (fun x => 2*rB (t,x)) (Icc t b))
        (Icc t b) (Icc 0 (2*rB (t,b))) := by
    have htrace := hB.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) (hcone t ht)
    have hrp (x : ℝ) (hx : x ∈ Icc t b) :
        0 < derivWithin (fun y => rB (t,y)) (Icc t b) x := by
      rw [(GammaCe.trace_hasDerivWithinAt (hcone t ht)
        (hB.2.2.2.1.differentiableOn (by norm_num) _ (hcone t ht x hx))).derivWithin
          (uniqueDiffOn_Icc htb x hx)]
      exact hpos _ (hcone t ht x hx)
    exact (bn11_model_gauge htb htrace hrp (hRCB.radiusZero t
      (hcone t ht t ⟨le_rfl,htb.le⟩))).1
  have hg : IsIncrDiffeoOn 4 g gi (Icc e b) (Icc 0 L) :=
    hchart e ⟨hae.le,le_rfl⟩ heb
  have heI : e ∈ Ico a b := ⟨hae.le,heb⟩
  have heI' : e ∈ Icc a b := ⟨hae.le,heb.le⟩
  obtain ⟨hG,hGa,imageB,solB,_,dataB,_⟩ :=
    bn11_backward_data hae heb hrIn hmargin.le hB hpos (hRCB.radiusZero _ ha) hΩa hra
  have hcb : c < B := hG.strictMonoOn heI' ⟨(hae.trans heb).le,le_rfl⟩ heb
  have hc : 0 < c := by
    have h := hG.strictMonoOn ⟨le_rfl,(hae.trans heb).le⟩ heI' hae
    change G a < c at h
    change G a = 0 at hGa
    rwa [hGa] at h
  have triangle_eq (t T : ℝ) : kM t T T = centreTriangle t T := by
    ext p
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.2.1.trans h.2.2,h.2⟩⟩
  obtain ⟨hH,_,hH0,_,imageF,solF⟩ :=
    bn11_forward_polygon hG hg heI (by rwa [triangle_eq] : IsDoubleNullSolution 3 Λ
      (kM 0 L L) ΩF rF φF)
  have back_eq : kM 0 c B = centreLeftPiece 0 c B := by
    ext p
    exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
  rw [back_eq] at imageB solB
  rw [triangle_eq,triangle_eq] at imageF
  rw [triangle_eq] at solF
  have chartB : IsNullReparam 4 G Gi G Gi (Icc a b) (Icc 0 B) (Icc a b) (Icc 0 B)
      (kM a e b) (centreLeftPiece 0 c B) :=
    ⟨hG,hG,fun _ hp => ⟨⟨hp.1,hp.2.1.trans heb.le⟩,⟨hp.1.trans hp.2.2.1,hp.2.2.2⟩⟩,
      imageB.symm⟩
  have chartF : IsNullReparam 4 H Hi H Hi (Icc 0 L) (Icc c B) (Icc 0 L) (Icc c B)
      (centreTriangle 0 L) (centreTriangle c B) :=
    ⟨hH,hH,fun _ hp => ⟨⟨hp.1,hp.2.1.trans hp.2.2⟩,⟨hp.1.trans hp.2.1,hp.2.2⟩⟩,imageF.symm⟩
  obtain ⟨rcB,posB⟩ := bn12_chart_centre chartB hB hRCB
  obtain ⟨rcF,_⟩ := bn12_chart_centre chartF hF hRCF
  have hGiC : Gi c = e := hG.leftInvOn heI'
  have hHiC : Hi c = 0 := by
    have hL : 0 ≤ L := by
      have h := hg.mapsTo (show e ∈ Icc e b from ⟨le_rfl,heb.le⟩)
      exact h.1.trans h.2
    have eq := hH.leftInvOn (show 0 ∈ Icc 0 L from ⟨le_rfl,hL⟩)
    rwa [hH0] at eq
  have gMap (w : ℝ) (hw : w ∈ Icc c B) : Gi w ∈ Icc e b :=
    (bn11_restrict_gauge hG heI).mapsTo_inv hw
  have seam (w : ℝ) (hw : w ∈ Icc c B) :
      rB (Gi c,Gi w) = rF (Hi c,Hi w) ∧ φB (Gi c,Gi w) = φF (Hi c,Hi w) := by
    have hx := gMap w hw
    have hx' : Hi w ∈ Icc 0 L := hg.mapsTo hx
    obtain ⟨hr,hφ⟩ := hFdata (Hi w) hx'
    rw [hGiC,hHiC,hr,hφ]
    have hxRad : Hi w / 2 = rB (e,Gi w) := by dsimp [Hi,g]; ring
    rw [hxRad]
    have hInj : InjOn (fun x => rB (e,x)) (Icc e b) := by
      intro x hx y hy hxy
      apply hg.strictMonoOn.injOn hx hy
      change 2*rB (e,x) = 2*rB (e,y)
      exact congrArg (2 * ·) hxy
    rw [coneDatum,hInj.leftInvOn_invFunOn hx]
    exact ⟨rfl,rfl⟩
  have lapse := bn12_seam_lapse hc hcb solB solF rcB rcF
    (fun w hw => (seam w hw).1) (fun w hw => (seam w hw).2)
    (fun w hw => by
      have hmem : (c,w) ∈ centreLeftPiece 0 c B :=
        ⟨⟨hc.le,hw.1,hw.2⟩,by change c ≤ c; rfl⟩
      exact posB _ hmem (hpos _ (chartB.mem hmem).1))
  obtain ⟨Ω,r,φ,_,_,_,_,_,_,hdev⟩ := bn12_glued_development hrIn hc hcb
    (show 2*rIn < B by dsimp [B]; linarith) solB solF rcB rcF lapse
    (fun w hw => (seam w hw).1) (fun w hw => (seam w hw).2) dataB
  exact ⟨Ω,r,φ,hdev⟩

/-- BN-12. The forward model-gauge
development on the full cone can be supplied in its original C2 class
together with the complete C3-FWD regularity conclusion. Restriction
and centre mass transfer take place on the actual finite cut. -/
theorem bn12_development_from_forward_class {Λ rIn R a e b : ℝ}
    {ΩB rB φB ΩF rF φF : ℝ × ℝ → ℝ} {dF : ℝ → ℝ}
    (hrIn : 0 < rIn) (hae : a < e) (heb : e < b)
    (hmargin : rIn < rB (a,b)) (hcut : rB (e,b) ≤ R)
    (hB : IsDoubleNullSolution 3 Λ (kM a e b) ΩB rB φB)
    (hRCB : GluingRegularCentre Λ (kM a e b) ΩB rB)
    (hpos : ∀ p ∈ kM a e b, 0 < partialV (kM a e b) rB p)
    (hΩa : ΩB (a,a) = 1) (hra : partialV (kM a e b) rB (a,a) = 1/2)
    (hF : IsDevelopment 2 Λ R dF (domainOfDependence R) ΩF rF φF)
    (hC3Fwd : ContDiffOn ℝ 3 ΩF (domainOfDependence R) ∧
      ContDiffOn ℝ 4 rF (domainOfDependence R) ∧ ContDiffOn ℝ 3 φF (domainOfDependence R))
    (hmatch : EqOn dF (coneDatum e e b rB φB) (Icc 0 (rB (e,b)))) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDevelopment 3 Λ rIn (coneDatum a a b rB φB) (domainOfDependence rIn) Ω r φ := by
  let L := rB (e,b)
  have hL : 0 < L := hRCB.radiusPositive (e,b) ⟨hae.le,le_rfl,heb.le,le_rfl⟩ heb
  have hsol := hF.2.2.2.2.2.1
  have hsol3 : IsDoubleNullSolution 3 Λ (domainOfDependence R) ΩF rF φF :=
    ⟨by norm_num,hsol.2.1,hC3Fwd.1,hC3Fwd.2.1,hC3Fwd.2.2,hsol.2.2.2.2.2⟩
  have hsub : centreTriangle 0 (2*L) ⊆ domainOfDependence R :=
    fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.trans (mul_le_mul_of_nonneg_left hcut (by norm_num))⟩
  have hUD : UniqueDiffOn ℝ (centreTriangle 0 (2*L)) :=
    uniqueDiffOn_centreTriangle (by positivity)
  have hRC : GluingRegularCentre Λ (centreTriangle 0 (2*L)) ΩF rF := by
    refine ⟨?_,?_,?_⟩
    · intro t ht
      exact (hF.2.2.2.2.2.2.1 _ (hsub ht)).2.mpr rfl
    · intro p hp hlt
      obtain ⟨hn,he⟩ := hF.2.2.2.2.2.2.1 _ (hsub hp)
      exact lt_of_le_of_ne hn (fun hz => hlt.ne (he.mp hz.symm))
    · intro t ht
      have hp := hsub ht
      have dr := hsol3.2.2.2.1.differentiableOn (by norm_num) _ hp
      have hu := Model2.partialU_subset hsub hUD ht dr
      have hv := Model2.partialV_subset hsub hUD ht dr
      simpa only [hawkingMass,hu,hv] using hF.2.2.2.2.2.2.2.1 _ hp rfl
  refine bn12_development_from_source_gauges hrIn hae heb hmargin hB hRCB hpos hΩa hra
    (Model2.isDoubleNullSolution_mono hsol3 hsub hUD) hRC ?_
  intro w hw
  have hcone : (0,w) ∈ initialCone R :=
    ⟨rfl,hw.1,hw.2.trans (mul_le_mul_of_nonneg_left hcut (by norm_num))⟩
  obtain ⟨hr,hφ⟩ := hF.2.2.2.2.2.2.2.2 _ hcone
  exact ⟨hr,hφ.trans (hmatch ⟨by linarith [hw.1],by linarith [hw.2]⟩)⟩

/-- BN-12. The Def. 6.1 radius and
scaled scalar traces identify the datum on the common outgoing cone
with the physical forward datum. A point on the cut supplies a
preimage on both closed cone intervals, including their endpoints. -/
theorem bn12_development_of_source_cone {n : ℕ} {Λ rIn a b ε V0 : ℝ}
    {ΩB rB φB ΩF rF φF rbg φbg : ℝ × ℝ → ℝ} {χ : ℝ → ℝ}
    (hrIn : 0 < rIn) (hae : a < Elem.uEps ε) (heb : Elem.uEps ε < b)
    (hmargin : rIn < rB (a,b))
    (hB : IsDoubleNullSolution 3 Λ (kM a (Elem.uEps ε) b) ΩB rB φB)
    (hRCB : GluingRegularCentre Λ (kM a (Elem.uEps ε) b) ΩB rB)
    (hpos : ∀ p ∈ kM a (Elem.uEps ε) b, 0 < partialV (kM a (Elem.uEps ε) b) rB p)
    (hΩa : ΩB (a,a) = 1) (hra : partialV (kM a (Elem.uEps ε) b) rB (a,a) = 1/2)
    (hF : IsDevelopment 2 Λ (CextO.forwardRadius rbg V0 ε) (CextO.forwardDatum n rbg φbg V0 ε)
      (domainOfDependence (CextO.forwardRadius rbg V0 ε)) ΩF rF φF)
    (hC3Fwd : ContDiffOn ℝ 3 ΩF (domainOfDependence (CextO.forwardRadius rbg V0 ε)) ∧
      ContDiffOn ℝ 4 rF (domainOfDependence (CextO.forwardRadius rbg V0 ε)) ∧
      ContDiffOn ℝ 3 φF (domainOfDependence (CextO.forwardRadius rbg V0 ε)))
    (hχ : MapsTo χ (Icc (Elem.uEps ε) b) (CextO.forwardConeInterval n V0 ε))
    (hMono : StrictMonoOn (fun V => rbg (Elem.uEps ε,V)) (CextO.forwardConeInterval n V0 ε))
    (htrace : ∀ x ∈ Icc (Elem.uEps ε) b,
      rB (Elem.uEps ε,x) = rbg (Elem.uEps ε,χ x) ∧
      φB (Elem.uEps ε,x) = (1-ε)*φbg (Elem.uEps ε,χ x)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDevelopment 3 Λ rIn (coneDatum a a b rB φB) (domainOfDependence rIn) Ω r φ := by
  let e := Elem.uEps ε
  let J := CextO.forwardConeInterval n V0 ε
  have hb : b ∈ Icc e b := ⟨heb.le,le_rfl⟩
  have hV0 : V0 ∈ J := ⟨(hχ hb).1.trans (hχ hb).2,le_rfl⟩
  have hcut : rB (e,b) ≤ CextO.forwardRadius rbg V0 ε :=
    (htrace b hb).1.le.trans (hMono.monotoneOn (hχ hb) hV0 (hχ hb).2)
  refine bn12_development_from_forward_class hrIn hae heb hmargin hcut
    hB hRCB hpos hΩa hra hF hC3Fwd ?_
  have hcone (x : ℝ) (hx : x ∈ Icc e b) : (e,x) ∈ kM a e b :=
    ⟨hae.le,le_rfl,hx.1,hx.2⟩
  have hzero : rB (e,e) = 0 := hRCB.radiusZero _ (hcone e ⟨le_rfl,heb.le⟩)
  have hrCont : ContinuousOn (fun x => rB (e,x)) (Icc e b) :=
    hB.2.2.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hcone
  intro ρ hρ
  obtain ⟨x,hx,hxρ⟩ := intermediate_value_Icc heb.le hrCont
    (show ρ ∈ Icc (rB (e,e)) (rB (e,b)) by simpa only [hzero] using hρ)
  let y := invFunOn (fun x => rB (e,x)) (Icc e b) ρ
  have hy : y ∈ Icc e b := invFunOn_mem ⟨x,hx,hxρ⟩
  have hyρ : rB (e,y) = ρ :=
    invFunOn_eq (f := fun z => rB (e,z)) (s := Icc e b) (b := ρ) ⟨x,hx,hxρ⟩
  have hχρ : rbg (e,χ y) = ρ := (htrace y hy).1.symm.trans hyρ
  have hinv := hMono.injOn.leftInvOn_invFunOn (hχ hy)
  change (1-ε)*φbg (e,invFunOn (fun V => rbg (e,V)) J ρ) = φB (e,y)
  rw [← hχρ,hinv]
  exact (htrace y hy).2.symm

end CriticalCollapse.BnChainC
