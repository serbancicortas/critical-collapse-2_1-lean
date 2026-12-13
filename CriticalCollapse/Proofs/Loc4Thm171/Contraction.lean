module

public import CriticalCollapse.Proofs.Loc4Inv163.Main
public import CriticalCollapse.Proofs.GtCt14e.Main

@[expose] public section
namespace CriticalCollapse.Loc4Thm171
open Set Abel Loc4 Loc4b GtCt14 Loc4Inv163 Loc4Tame157 SideS3 S0R SmallSet2.Unique DsS3 SideS
open _root_.CriticalCollapse.Inv

/-- Graph node LOC4-THM#contraction: the operator
estimates retain the sum of the three top seminorms, before taking a common source constant. -/
theorem loc4Thm_mapTopSum_of_sources {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (_hδ2 : δ ≤ 2)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hMδ : M * δ ^ 2 ≤ 2) {X Y : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hY : Y ∈ gtCt14Ball Λ t₀ δ F M) {a b c e B g : ℝ}
    (ha : ∀ q ∈ deltaJ t₀ δ,
      |partialU (deltaJ t₀ δ) (fun q => radiusSource Λ X q - radiusSource Λ Y q) q| ≤ a ∧
      |partialV (deltaJ t₀ δ) (fun q => radiusSource Λ X q - radiusSource Λ Y q) q| ≤ a)
    (hb : ∀ q ∈ deltaJ t₀ δ, |partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ)
      (fun q => radiusSource Λ X q - radiusSource Λ Y q)) q| ≤ b)
    (hc : ∀ q ∈ deltaJ t₀ δ, |lapseSource Λ t₀ δ X q - lapseSource Λ t₀ δ Y q| ≤ c)
    (he : ∀ q ∈ deltaJ t₀ δ,
      |partialU (deltaJ t₀ δ) (fun q => lapseSource Λ t₀ δ X q - lapseSource Λ t₀ δ Y q) q| ≤ e ∧
      |partialV (deltaJ t₀ δ) (fun q => lapseSource Λ t₀ δ X q - lapseSource Λ t₀ δ Y q) q| ≤ e)
    (hB : ∀ q ∈ deltaJ t₀ δ, |scalarSource t₀ δ X q - scalarSource t₀ δ Y q| ≤ B * q.1)
    (hg : sideC1Norm t₀ δ (fun q => scalarSource t₀ δ X q - scalarSource t₀ δ Y q) ≤ g) :
    topTripleDistance (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) (gtCt14Map Λ t₀ δ F Y) ≤
      (a + δ / 2 * b) + (c + δ / 2 * e) + (2 * B + 2 * g) * (δ / 2) := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨hHrX, hHwX, hNX⟩ := gtCt14_sources_regular hδ hMδ hX
  obtain ⟨hHrY, hHwY, hNY⟩ := gtCt14_sources_regular hδ hMδ hY
  obtain ⟨regX, gamX⟩ := gtCt14Map_ballGamma hδ hF hMδ hX
  obtain ⟨regY, gamY⟩ := gtCt14Map_ballGamma hδ hF hMδ hY
  set ΔHr := fun q => radiusSource Λ X q - radiusSource Λ Y q with hΔHr
  set ΔHw := fun q => lapseSource Λ t₀ δ X q - lapseSource Λ t₀ δ Y q with hΔHw
  set ΔN := fun q => scalarSource t₀ δ X q - scalarSource t₀ δ Y q with hΔN
  have cHr : ContDiffOn ℝ 2 ΔHr D := hHrX.sub hHrY
  have cHw : ContDiffOn ℝ 1 ΔHw D := hHwX.sub hHwY
  have cN : ContDiffOn ℝ 1 ΔN D := hNX.sub hNY
  have hmid : ((δ / 4, t₀ + δ / 2) : ℝ × ℝ) ∈ D :=
    ⟨by positivity, by linarith, by linarith, by linarith⟩
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb _ hmid)
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he _ hmid).1
  have hB0 : 0 ≤ B := by
    have h := (abs_nonneg _).trans (hB _ hmid)
    have : (0 : ℝ) < δ / 4 := by positivity
    exact nonneg_of_mul_nonneg_left h this
  have hg0 : 0 ≤ g := by
    refine le_trans ?_ hg
    exact (abs_nonneg _).trans ((abs_le_sideC0Norm cN.continuousOn hmid).trans (le_max_left _ _))
  have eq1 : EqOn (fun q => (gtCt14Map Λ t₀ δ F X).1 q - (gtCt14Map Λ t₀ δ F Y).1 q)
      (sideD ΔHr) D := by
    intro q hq
    have := sideD_sub hδ (hHrX.of_le (by norm_num)) (hHrY.of_le (by norm_num)) hq
    simp only [gtCt14Map] at this ⊢
    rw [← this]; ring
  have eq2 : EqOn (fun q => (gtCt14Map Λ t₀ δ F X).2.1 q - (gtCt14Map Λ t₀ δ F Y).2.1 q)
      (sideD ΔHw) D := by
    intro q hq
    exact sideD_sub hδ hHwX hHwY hq
  have eq3 : EqOn (fun q => (gtCt14Map Λ t₀ δ F X).2.2 q - (gtCt14Map Λ t₀ δ F Y).2.2 q)
      (sideS ΔN) D := by
    intro q hq
    have := sideS_sub hδ hNX hNY hq
    simp only [gtCt14Map] at this ⊢
    rw [← this]; ring
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha _ hmid).1
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc _ hmid)
  have hr : fieldOrderNorm 3 D
      (fun q => (gtCt14Map Λ t₀ δ F X).1 q - (gtCt14Map Λ t₀ δ F Y).1 q) ≤ a + δ / 2 * b := by
    apply orderNorm3_le hu (subset_closure_interior_deltaJ t₀ hδ) (regX.1.sub regY.1) (by positivity)
    intro p hp d₁ d₂ d₃
    rw [pd3_congr d₁ d₂ d₃ eq1 hp]
    have ht := gtCtD1_thirdOrderBound t₀ hδ 0 (H := ΔHr) (by exact_mod_cast cHr)
      (M₁ := a) (M₂ := b) ha hb hp d₁ d₂ d₃
    exact ht.trans (by nlinarith [mul_le_mul_of_nonneg_right hp.2.1 hb0])
  have hw : fieldOrderNorm 2 D
      (fun q => (gtCt14Map Λ t₀ δ F X).2.1 q - (gtCt14Map Λ t₀ δ F Y).2.1 q) ≤ c + δ / 2 * e := by
    apply orderNorm2_le hu (subset_closure_interior_deltaJ t₀ hδ) (regX.2.1.sub regY.2.1) (by positivity)
    intro p hp d₁ d₂
    rw [pd_congr d₁ (pd_congr d₂ eq2) hp]
    have ht := gtCtD1_secondOrderBound t₀ hδ 0 (H := ΔHw) (by exact_mod_cast cHw)
      (M₀ := c) (M₁ := e) hc he hp
    have hρ : c + p.1 * e ≤ c + δ / 2 * e := by nlinarith [mul_le_mul_of_nonneg_right hp.2.1 he0]
    cases d₁ <;> cases d₂ <;> simp only [pd, Bool.false_eq_true, ite_true, ite_false]
    · exact ht.2.2.2.trans hρ
    · exact ht.2.1.trans hρ
    · exact ht.2.2.1.trans hρ
    · exact ht.1.trans hρ
  have hf : fieldOrderNorm 2 D
      (fun q => (gtCt14Map Λ t₀ δ F X).2.2 q - (gtCt14Map Λ t₀ δ F Y).2.2 q) ≤
        (2 * B + 2 * g) * (δ / 2) := by
    apply orderNorm2_le hu (subset_closure_interior_deltaJ t₀ hδ) (regX.2.2.sub regY.2.2) (by positivity)
    intro p hp d₁ d₂
    rw [pd_congr d₁ (pd_congr d₂ eq3) hp]
    have ht := gtCtS3p_vanishing hδ (g := ΔN) cN hB hp
    have hρ : (2 * B + 2 * sideC1Norm t₀ δ ΔN) * p.1 ≤ (2 * B + 2 * g) * (δ / 2) := by
      calc _ ≤ (2 * B + 2 * g) * p.1 := mul_le_mul_of_nonneg_right (by linarith) hp.1
           _ ≤ _ := mul_le_mul_of_nonneg_left hp.2.1 (by positivity)
    cases d₁ <;> cases d₂ <;> simp only [pd, Bool.false_eq_true, ite_true, ite_false]
    · exact ht.1.trans hρ
    · exact ht.2.2.1.trans hρ
    · exact ht.2.1.trans hρ
    · exact ht.2.2.2.trans hρ
  exact add_le_add (add_le_add hr hw) hf

/-- Graph node LOC4-THM#contraction: common-centre
source differences retain their separate comparison constants. -/
theorem loc4Thm_sourceBounds {Λ t₀ δ M ε : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hε : 0 ≤ ε) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X Y : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hY : Y ∈ gtCt14Ball Λ t₀ δ F M)
    (h : TripleDist (deltaJ t₀ δ) X Y ε) :
    let D := deltaJ t₀ δ
    (∀ p ∈ D, ∀ d, |pd D d (fun q => radiusSource Λ X q - radiusSource Λ Y q) p| ≤
      radiusJetConstant M * ε * (δ / 2)) ∧
    (∀ p ∈ D, ∀ a b, |pd D a (pd D b (fun q => radiusSource Λ X q - radiusSource Λ Y q)) p| ≤
      radiusJetConstant M * ε) ∧
    (∀ p ∈ D, |lapseSource Λ t₀ δ X p - lapseSource Λ t₀ δ Y p| ≤ lapseJetConstant M * ε * (δ / 2)) ∧
    (∀ p ∈ D, ∀ d, |pd D d (fun q => lapseSource Λ t₀ δ X q - lapseSource Λ t₀ δ Y q) p| ≤
      lapseJetConstant M * ε) ∧
    (∀ p ∈ D, |scalarSource t₀ δ X p - scalarSource t₀ δ Y p| ≤ scalarJetConstant M * ε * p.1) ∧
    sideC1Norm t₀ δ (fun q => scalarSource t₀ δ X q - scalarSource t₀ δ Y q) ≤ scalarJetConstant M * ε := by
  intro D
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨h4, _, _, hmd⟩ := ball_small_parameters hδ hδM hM
  have hm : 0 ≤ M := by linarith
  obtain ⟨jr, jw, jn⟩ := sourceDifferenceJets hδ hδM hε hF hF hM hM hX hY h
  obtain ⟨crX, cwX, cnX⟩ := gtCt14_sources_regular hδ hmd hX
  obtain ⟨crY, cwY, cnY⟩ := gtCt14_sources_regular hδ hmd hY
  have dr := jetDist_sub hu crX crY jr
  have dw := jetDist_sub hu cwX cwY jw
  have dn := jetDist_sub hu cnX cnY jn
  have br2 : ∀ p ∈ D, ∀ a b, |pd D a (pd D b
      (fun q => radiusSource Λ X q - radiusSource Λ Y q)) p| ≤ radiusJetConstant M * ε := by
    intro p hp a b
    simpa only [sub_zero] using ((dr.pd_zero b).pd_zero a).zero p hp
  have bw1 : ∀ p ∈ D, ∀ d, |pd D d
      (fun q => lapseSource Λ t₀ δ X q - lapseSource Λ t₀ δ Y q) p| ≤ lapseJetConstant M * ε := by
    intro p hp d
    simpa only [sub_zero] using (dw.pd_zero d).zero p hp
  refine ⟨?_, br2, ?_, bw1, ?_, sideC1Norm_le_of_jetDist hδ dn⟩
  · intro p hp d
    have hz : ∀ t, ((0 : ℝ), t) ∈ D →
        pd D d (fun q => radiusSource Λ X q - radiusSource Λ Y q) (0, t) = 0 := by
      intro t ht
      rw [pd_sub hu d (crX.differentiableOn two_ne_zero) (crY.differentiableOn two_ne_zero) ht]
      dsimp only
      rw [ball_radiusSource_pd_gamma hδ hX d ht, ball_radiusSource_pd_gamma hδ hY d ht, sub_self]
    exact (radial_bound hδ (pd_contDiffOn hu (crX.sub crY) d) hz (fun q hq => br2 q hq true d) hp).trans
      (mul_le_mul_of_nonneg_left hp.2.1 (by dsimp [radiusJetConstant]; positivity))
  · intro p hp
    have hz : ∀ t, ((0 : ℝ), t) ∈ D → lapseSource Λ t₀ δ X (0, t) - lapseSource Λ t₀ δ Y (0, t) = 0 := by
      intro t ht
      rw [ball_lapseSource_gamma hδ hF hX ht, ball_lapseSource_gamma hδ hF hY ht, sub_self]
    exact (radial_bound hδ (cwX.sub cwY) hz (fun q hq => bw1 q hq true) hp).trans
      (mul_le_mul_of_nonneg_left hp.2.1 (by dsimp [lapseJetConstant]; positivity))
  · intro p hp
    apply radial_bound hδ (cnX.sub cnY)
      (fun t ht => by rw [ball_scalarSource_gamma hδ hF hmd hX ht,
        ball_scalarSource_gamma hδ hF hmd hY ht, sub_self]) _ hp
    intro q hq
    simpa [pd] using (dn.pd_zero true).zero q hq

/-- Graph node LOC4-THM#contraction: on the
common-centre ball the exact sum norm controls the full low-order jet distance. -/
theorem loc4Thm_tripleDist_top {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    {X Y : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hY : Y ∈ gtCt14Ball Λ t₀ δ F M) :
    TripleDist (deltaJ t₀ δ) X Y (topTripleDistance (deltaJ t₀ δ) X Y) := by
  let D := deltaJ t₀ δ
  have hc := isCompact_deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have h2 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ p ∈ D, ∀ a b : Bool,
      |pd D a (pd D b f) p| ≤ fieldOrderNorm 2 D f := by
    intro f hf p hp a b
    have ht := mixed_pd_le_orderNorm hc hu (a := 0) (b := 0) (pd_contDiffOn hu hf b) a hp
    exact ht.trans (orderNorm_pd_le hc hu hf b)
  have h3 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 3 f D → ∀ p ∈ D, ∀ a b c : Bool,
      |pd D a (pd D b (pd D c f)) p| ≤ fieldOrderNorm 3 D f := by
    intro f hf p hp a b c
    exact (h2 (pd_contDiffOn hu hf c) p hp a b).trans (orderNorm_pd_le hc hu hf c)
  have hb1 : fieldOrderNorm 3 D (fun q => X.1 q - Y.1 q) ≤ topTripleDistance D X Y := by
    unfold topTripleDistance
    linarith [fieldOrderNorm_nonneg 2 D (fun q => X.2.1 q - Y.2.1 q),
      fieldOrderNorm_nonneg 2 D (fun q => X.2.2 q - Y.2.2 q)]
  have hb2 : fieldOrderNorm 2 D (fun q => X.2.1 q - Y.2.1 q) ≤ topTripleDistance D X Y := by
    unfold topTripleDistance
    linarith [fieldOrderNorm_nonneg 3 D (fun q => X.1 q - Y.1 q),
      fieldOrderNorm_nonneg 2 D (fun q => X.2.2 q - Y.2.2 q)]
  have hb3 : fieldOrderNorm 2 D (fun q => X.2.2 q - Y.2.2 q) ≤ topTripleDistance D X Y := by
    unfold topTripleDistance
    linarith [fieldOrderNorm_nonneg 3 D (fun q => X.1 q - Y.1 q),
      fieldOrderNorm_nonneg 2 D (fun q => X.2.1 q - Y.2.1 q)]
  exact tripleDist_of_top hδ hδ2 hX.1 hY.1 hX.2.1 hY.2.1
    (fun p hp a b c => (h3 (hX.1.1.sub hY.1.1) p hp a b c).trans hb1)
    (fun p hp a b => (h2 (hX.1.2.1.sub hY.1.2.1) p hp a b).trans hb2)
    (fun p hp a b => (h2 (hX.1.2.2.sub hY.1.2.2) p hp a b).trans hb3)

/-- Graph node LOC4-THM#contraction: Phi is a
one-half contraction in the exact GT-CT-14 sum seminorm. -/
theorem loc4Thm_mapContraction {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (h14 : δ ≤ delta14 M) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X Y : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hY : Y ∈ gtCt14Ball Λ t₀ δ F M) :
    topTripleDistance (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) (gtCt14Map Λ t₀ δ F Y) ≤
      topTripleDistance (deltaJ t₀ δ) X Y / 2 := by
  have h4 : 4 ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  obtain ⟨_, hdM, _, hdC⟩ := delta14_properties h4 h14
  obtain ⟨_, hd2, _, hmd⟩ := ball_small_parameters hδ hdM hM
  let ε := topTripleDistance (deltaJ t₀ δ) X Y
  have hε : 0 ≤ ε := by
    unfold ε topTripleDistance
    exact add_nonneg (add_nonneg (fieldOrderNorm_nonneg _ _ _) (fieldOrderNorm_nonneg _ _ _))
      (fieldOrderNorm_nonneg _ _ _)
  have hm : 0 ≤ M := by linarith
  have hdist := loc4Thm_tripleDist_top hδ (by linarith) hX hY
  obtain ⟨ha, hb, hc, he, hB, hg⟩ := loc4Thm_sourceBounds hδ hdM hε hF hM hX hY hdist
  have ht := loc4Thm_mapTopSum_of_sources hδ (by linarith) hF hmd hX hY
    (fun p hp => ⟨ha p hp true, ha p hp false⟩) (fun p hp => hb p hp false false) hc
    (fun p hp => ⟨he p hp true, he p hp false⟩) hB hg
  have hr0 : 0 ≤ radiusJetConstant M := by dsimp [radiusJetConstant]; positivity
  have hw0 : 0 ≤ lapseJetConstant M := by dsimp [lapseJetConstant]; positivity
  have hn0 : 0 ≤ scalarJetConstant M := by dsimp [scalarJetConstant]; positivity
  have hsum : radiusJetConstant M + lapseJetConstant M + 2 * scalarJetConstant M ≤ 2 * sourceConstant M := by
    dsimp [sourceConstant]
    linarith
  have hbound := mul_le_mul_of_nonneg_right hsum (mul_nonneg hδ.le hε)
  have hsmall := mul_le_mul_of_nonneg_right hdC hε
  apply ht.trans
  nlinarith

end CriticalCollapse.Loc4Thm171
