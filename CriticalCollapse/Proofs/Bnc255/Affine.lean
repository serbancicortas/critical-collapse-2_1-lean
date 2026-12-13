module

public import CriticalCollapse.Proofs.Bnc238.Root

/-!
# BNC09-00: the affine linearized space

Source: L.103–113. All coordinate derivatives
are within the closed triangle, in the `(ρ,t)` convention of Bnc238.
-/

@[expose] public section

namespace CriticalCollapse.Bnc255

open Set Filter Topology Loc4 Loc4b GtCt14 Abel SmallSet2.Unique Bnc238

/-- Graph node BNC09-00: the linearized operator maps
any regular triple with zero radius trace into the source vanishing class `𝒱`.
This includes all of the affine space `𝔅′`. -/
theorem bnc0900_linearImage_classV {Λ t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ} {X Y : Triple}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hY : ContDiffOn ℝ 3 Y.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Y.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Y.2.2 (deltaJ t₀ δ))
    (hYr0 : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → Y.1 (0, t) = 0) :
    linPhi0 Λ t₀ δ X Y ∈ LocBnc149.bnc0900ClassV (deltaJ t₀ δ) := by
  have hu : UniqueDiffOn ℝ (deltaJ t₀ δ) := uniqueDiffOn_deltaJ t₀ hδ
  have hRpos := (SmallSet2.Unique.ctxRepr_radiusFactor hδ hX).2.2
  obtain ⟨hr, hω, hφ, -⟩ := id hX
  obtain ⟨-, s2, s3⟩ := linSources_contDiffOn (Λ := Λ) hδ ⟨hr, hω, hφ⟩ hRpos hY
  -- the radius source is `C²`
  have s1 : ContDiffOn ℝ 2 (linRadiusSource Λ X Y) (deltaJ t₀ δ) :=
    (contDiffOn_const.mul hω.exp).mul
      (((hr.of_le (by norm_num)).mul hY.2.1).add (hY.1.of_le (by norm_num)))
  obtain ⟨c1, w1, z1, -⟩ := gtCtD1_kge1 t₀ hδ 1 (H := linRadiusSource Λ X Y) (by exact_mod_cast s1)
  obtain ⟨c2, -, z2, -⟩ := gtCtD1_kge1 t₀ hδ 0 (H := linLapseSource Λ t₀ δ X Y)
    (by exact_mod_cast s2)
  obtain ⟨-, -, z3⟩ := SideS3.gtCtS0_epd_positiveWidth hδ (g := linScalarSource t₀ δ X Y) s3
  set Dr := sideD (linRadiusSource Λ X Y) with hDr
  have cDr : ContDiffOn ℝ 3 Dr (deltaJ t₀ δ) := by exact_mod_cast c1
  have cDw : ContDiffOn ℝ 2 (sideD (linLapseSource Λ t₀ δ X Y)) (deltaJ t₀ δ) := by
    exact_mod_cast c2
  have hgam : ∀ s ∈ Icc t₀ (t₀ + δ), ((0 : ℝ), s) ∈ sideTriangle t₀ δ := fun s hs =>
    mem_deltaJ_gamma hδ hs
  have hrU : ContDiffOn ℝ 2 (partialU (deltaJ t₀ δ) Dr) (deltaJ t₀ δ) :=
    Calc.contDiffOn_partialU hu cDr
  have hrV : ContDiffOn ℝ 2 (partialV (deltaJ t₀ δ) Dr) (deltaJ t₀ δ) :=
    Calc.contDiffOn_partialV hu cDr
  have hV : ∀ s ∈ Icc t₀ (t₀ + δ), partialV (deltaJ t₀ δ) Dr (0, s) = 0 := fun s hs =>
    partialV_gamma_eq_zero hδ (cDr.differentiableOn (by norm_num)) (c := 0)
      (fun s' hs' => (z1 s' (hgam s' hs')).1) hs
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have htI := gamma_of_mem_deltaJ ht
    have hVU : partialV (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) Dr) (0, t) = 0 :=
      partialV_gamma_eq_zero hδ (hrU.differentiableOn (by norm_num)) (c := 0)
        (fun s' hs' => (z1 s' (hgam s' hs')).2) htI
    have hVV : partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) Dr) (0, t) = 0 :=
      partialV_gamma_eq_zero hδ (hrV.differentiableOn (by norm_num)) (c := 0) hV htI
    have hUV : partialU (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) Dr) (0, t) = 0 := by
      rw [← Calc.partialV_partialU_comm hu (subset_closure_interior_deltaJ t₀ hδ)
        (cDr.of_le (by norm_num)) ht]
      exact hVU
    have hUU : partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) Dr) (0, t) = 0 := by
      have e := w1 _ ht
      have hH : linRadiusSource Λ X Y (0, t) = 0 := by
        have r0 := (classUJ_gamma_jets hδ hX htI).1.1
        have y0 := hYr0 t ht
        simp only [linRadiusSource, r0, y0]; ring
      change partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) Dr) (0, t) -
        partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) Dr) (0, t) = _ at e
      rw [hVV, hH, sub_zero] at e
      exact e
    exact ⟨(z1 t ht).1, (z1 t ht).2, hV t htI, hUU, hUV, hVU, hVV⟩
  · have htI := gamma_of_mem_deltaJ ht
    refine ⟨(z2 t ht).1, (z2 t ht).2, ?_⟩
    exact partialV_gamma_eq_zero hδ (cDw.differentiableOn (by norm_num)) (c := 0)
      (fun s' hs' => (z2 s' (hgam s' hs')).1) htI
  · exact ⟨(z3 t ht).1, (z3 t ht).2.1⟩


/-- Graph node BNC09-00: the difference of two affine
class members lies in the homogeneous vanishing class. -/
theorem bnc0900_bPrime_sub {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) {Y Z : Triple}
    (hY : Y ∈ bnc0900BPrime t₀ δ F) (hZ : Z ∈ bnc0900BPrime t₀ δ F) :
    ((fun p => Y.1 p - Z.1 p, fun p => Y.2.1 p - Z.2.1 p,
      fun p => Y.2.2 p - Z.2.2 p) : Triple) ∈
      LocBnc149.bnc0900ClassV (deltaJ t₀ δ) := by
  let D := deltaJ t₀ δ
  let A := centreA (derivWithin F (Icc t₀ (t₀ + δ)))
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have cy := bPrime_regular hδ hF hY
  have cz := bPrime_regular hδ hF hZ
  have ca : ContDiffOn ℝ 2 A D :=
    (centreA_props hδ (hF.derivWithin (uniqueDiffOn_Icc (by linarith)) (by norm_num))).1
  have sub1 {f g : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ 2 f D)
      (cg : ContDiffOn ℝ 2 g D) (b : Bool) {p : ℝ × ℝ} (hp : p ∈ D) :=
    pd_sub hu b (cf.differentiableOn two_ne_zero) (cg.differentiableOn two_ne_zero) hp
  have sub2 {f g : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ 2 f D)
      (cg : ContDiffOn ℝ 2 g D) (a b : Bool) {p : ℝ × ℝ} (hp : p ∈ D) :=
    pd2_sub hu a b cf cg hp
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have y := hY.2.1 t ht
    have z := hZ.2.1 t ht
    have cr : ContDiffOn ℝ 2 Y.1 D := cy.1.of_le (by norm_num)
    have cs : ContDiffOn ℝ 2 Z.1 D := cz.1.of_le (by norm_num)
    have one : ∀ b, pd D b (fun p => Y.1 p - Z.1 p) (0,t) = 0 := by
      intro b
      have e := sub1 cr cs b ht
      cases b <;> simp only [pd, Bool.false_eq_true, ite_false, ite_true] at e ⊢
      · linarith [y.2.2.1, z.2.2.1]
      · linarith [y.2.1, z.2.1]
    have two : ∀ a b, pd D a (pd D b (fun p => Y.1 p - Z.1 p)) (0,t) = 0 := by
      intro a b
      have e := sub2 cr cs a b ht
      cases a <;> cases b <;>
        simp only [pd, Bool.false_eq_true, ite_false, ite_true] at e ⊢
      · linarith [y.2.2.2.2.2.2, z.2.2.2.2.2.2]
      · linarith [y.2.2.2.2.2.1, z.2.2.2.2.2.1]
      · linarith [y.2.2.2.2.1, z.2.2.2.2.1]
      · linarith [y.2.2.2.1, z.2.2.2.1]
    exact ⟨by dsimp at y z ⊢; linarith [y.1, z.1], one true, one false,
      two true true, two true false, two false true, two false false⟩
  · intro t ht
    have y := hY.2.2.1 t ht
    have z := hZ.2.2.1 t ht
    have one : ∀ b, pd D b (fun p => Y.2.1 p - Z.2.1 p) (0,t) = 0 := by
      intro b
      have e := sub1 cy.2.1 cz.2.1 b ht
      cases b <;> simp only [pd, Bool.false_eq_true, ite_false, ite_true] at e ⊢
      · linarith [y.2.2, z.2.2]
      · linarith [y.2.1, z.2.1]
    exact ⟨by dsimp at y z ⊢; linarith [y.1, z.1], one true, one false⟩
  · intro t ht
    have y := hY.2.2.2 t ht
    have z := hZ.2.2.2 t ht
    have yu := sub1 cy.2.2 ca true ht
    have zu := sub1 cz.2.2 ca true ht
    have yz := sub1 cy.2.2 cz.2.2 true ht
    simp only [pd, ite_true] at yu zu yz
    exact ⟨by dsimp at y z ⊢; linarith [y.1, z.1], by
      change partialU D (fun p => Y.2.2 p - Z.2.2 p) (0,t) = 0
      rw [yz]
      dsimp at y z
      rw [yu] at y
      rw [zu] at z
      linarith [y.2, z.2]⟩

/-- Graph node BNC09-00: the affine space is closed
under uniform convergence of the classical jets. -/
theorem bnc0900_bPrime_closed {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) (Ys : ℕ → Triple) (Y : Triple)
    (hYs : ∀ k, Ys k ∈ bnc0900BPrime t₀ δ F)
    (cr : ContDiffOn ℝ 3 Y.1 (deltaJ t₀ δ))
    (cw : ContDiffOn ℝ 2 Y.2.1 (deltaJ t₀ δ))
    (cf : ContDiffOn ℝ 2 Y.2.2 (deltaJ t₀ δ))
    (hl : TripleJetLimit (deltaJ t₀ δ) Ys Y) : Y ∈ bnc0900BPrime t₀ δ F := by
  let D := deltaJ t₀ δ
  let A := centreA (derivWithin F (Icc t₀ (t₀ + δ)))
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have ca : ContDiffOn ℝ 2 A D :=
    (centreA_props hδ (hF.derivWithin (uniqueDiffOn_Icc (by linarith)) (by norm_num))).1
  have eqlim {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto a atTop (𝓝 b))
      (hz : ∀ k, a k = 0) : b = 0 :=
    tendsto_nhds_unique ha (by rw [show a = fun _ => 0 from funext hz]; exact tendsto_const_nhds)
  refine ⟨⟨cr, cw, cf.sub ca⟩, ?_, ?_, ?_⟩
  · intro t ht
    have g := fun k => (hYs k).2.1 t ht
    exact ⟨eqlim (hl.1.at ht) (fun k => (g k).1),
      eqlim ((hl.1.pd true).at ht) (fun k => (g k).2.1),
      eqlim ((hl.1.pd false).at ht) (fun k => (g k).2.2.1),
      eqlim (((hl.1.pd true).pd true).at ht) (fun k => (g k).2.2.2.1),
      eqlim (((hl.1.pd false).pd true).at ht) (fun k => (g k).2.2.2.2.1),
      eqlim (((hl.1.pd true).pd false).at ht) (fun k => (g k).2.2.2.2.2.1),
      eqlim (((hl.1.pd false).pd false).at ht) (fun k => (g k).2.2.2.2.2.2)⟩
  · intro t ht
    have g := fun k => (hYs k).2.2.1 t ht
    exact ⟨eqlim (hl.2.1.at ht) (fun k => (g k).1),
      eqlim ((hl.2.1.pd true).at ht) (fun k => (g k).2.1),
      eqlim ((hl.2.1.pd false).at ht) (fun k => (g k).2.2)⟩
  · intro t ht
    have g := fun k => (hYs k).2.2.2 t ht
    refine ⟨eqlim ((hl.2.2.at ht).sub tendsto_const_nhds) (fun k => (g k).1), ?_⟩
    rw [partialU_sub hu (cf.differentiableOn two_ne_zero) (ca.differentiableOn two_ne_zero) ht]
    apply eqlim (((hl.2.2.pd true).at ht).sub tendsto_const_nhds)
    intro k
    have ck := (bPrime_regular hδ hF (hYs k)).2.2
    have eqk := partialU_sub hu (ck.differentiableOn two_ne_zero)
      (ca.differentiableOn two_ne_zero) ht
    exact eqk.symm.trans (g k).2

/-- Graph node BNC09-00: the data lift is a member
of the affine space, so that space is nonempty. -/
theorem bnc0900_bPrime_nonempty (t₀ δ : ℝ) (F : ℝ → ℝ) :
    (bnc0900BPrime t₀ δ F).Nonempty := by
  refine ⟨(fun _ => 0, fun _ => 0, centreA (derivWithin F (Icc t₀ (t₀ + δ)))), ?_⟩
  have zu : partialU (deltaJ t₀ δ) (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by
    funext p; simp [partialU]
  have zv : partialV (deltaJ t₀ δ) (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by
    funext p; simp [partialV]
  simp [bnc0900BPrime, LocBnc149.bnc0900ClassV, zu, zv, contDiffOn_const]

/-- Graph node BNC09-00: the linearized affine map
preserves `𝔅′`. -/
theorem bnc0900_psi_maps {Λ t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) {X Y : Triple}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ bnc0900BPrime t₀ δ F) :
    bnc0900Psi Λ t₀ δ F X Y ∈ bnc0900BPrime t₀ δ F := by
  have cy := bPrime_regular hδ hF hY
  have hR := (ctxRepr_radiusFactor hδ hX).2.2
  have reg := linPhi0_regular (Λ := Λ) hδ ⟨hX.1, hX.2.1, hX.2.2.1⟩ hR cy
  have hv := bnc0900_linearImage_classV hδ hX cy (fun t ht => (hY.2.1 t ht).1)
  have e : EqOn (fun p => (bnc0900Psi Λ t₀ δ F X Y).2.2 p -
      centreA (derivWithin F (Icc t₀ (t₀ + δ))) p)
      (linPhi0 Λ t₀ δ X Y).2.2 (deltaJ t₀ δ) := fun p _ => by
    dsimp [bnc0900Psi]; ring
  refine ⟨⟨reg.1, reg.2.1, reg.2.2.congr e⟩, hv.1, hv.2.1, ?_⟩
  intro t ht
  exact ⟨(e ht).trans (hv.2.2 t ht).1,
    (Calc.partialU_congr e ht).trans (hv.2.2 t ht).2⟩

end CriticalCollapse.Bnc255
