module

public import CriticalCollapse.Proofs.GtCt14d.SourceJets
public import CriticalCollapse.Proofs.GtCt14d.SourceGamma

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Abel Loc4 Loc4b S0R SideS DsS3 SmallSet2.Unique

/-- A common source comparison constant for.
It depends only on the free ball radius, as required by. -/
def sourceConstant (M : ℝ) : ℝ :=
  1 + radiusJetConstant M + lapseJetConstant M + scalarJetConstant M

/-- Graph node GT-CT-14 (proof L.356–359): positivity and domination of the common constant. -/
theorem sourceConstant_bounds {M : ℝ} (hM : 0 ≤ M) :
    1 ≤ sourceConstant M ∧ radiusJetConstant M ≤ sourceConstant M ∧
      lapseJetConstant M ≤ sourceConstant M ∧ scalarJetConstant M ≤ sourceConstant M := by
  have hr : 0 ≤ radiusJetConstant M := by dsimp [radiusJetConstant]; positivity
  have hw : 0 ≤ lapseJetConstant M := by dsimp [lapseJetConstant]; positivity
  have hn : 0 ≤ scalarJetConstant M := by dsimp [scalarJetConstant]; positivity
  dsimp [sourceConstant]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Graph node GT-CT-14 (proof L.356–359): the C¹ source norm is bounded by a first-jet bound. -/
theorem sideC1Norm_le_of_jetDist {t₀ δ K : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ}
    (hf : JetDist 1 (deltaJ t₀ δ) f (fun _ => 0) K) : sideC1Norm t₀ δ f ≤ K := by
  have sup_bound : ∀ {g : ℝ × ℝ → ℝ}, (∀ p ∈ deltaJ t₀ δ, |g p| ≤ K) → sideC0Norm t₀ δ g ≤ K := by
    intro g hg
    apply csSup_le
    · exact ⟨_, ⟨(0, t₀), ⟨le_rfl, by linarith, by simp, by linarith⟩, rfl⟩⟩
    · rintro y ⟨p, hp, rfl⟩
      exact hg p hp
  exact max_le (sup_bound (fun p hp => by simpa using hf.zero p hp))
    (max_le (sup_bound (fun p hp => by
        have hh := (hf.pd_zero true).zero p hp
        change |partialU (sideTriangle t₀ δ) f p - 0| ≤ K at hh
        simpa only [sub_zero] using hh))
      (sup_bound (fun p hp => by
        have hh := (hf.pd_zero false).zero p hp
        change |partialV (sideTriangle t₀ δ) f p - 0| ≤ K at hh
        simpa only [sub_zero] using hh)))

/-- Graph node GT-CT-14 (proof L.356–359): the six source-difference estimates, with
small factors obtained by integrating from the common centre jets. -/
theorem sourceDifferenceBounds {Λ t₀ δ M ε : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X Y : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hY : Y ∈ gtCt14Ball Λ t₀ δ F M)
    (h : TripleDist (deltaJ t₀ δ) X Y ε) :
    let D := deltaJ t₀ δ
    let C := sourceConstant M
    (∀ p ∈ D, ∀ d, |pd D d (fun q => radiusSource Λ X q - radiusSource Λ Y q) p| ≤ C * ε * (δ / 2)) ∧
    (∀ p ∈ D, ∀ a b, |pd D a (pd D b (fun q => radiusSource Λ X q - radiusSource Λ Y q)) p| ≤ C * ε) ∧
    (∀ p ∈ D, |lapseSource Λ t₀ δ X p - lapseSource Λ t₀ δ Y p| ≤ C * ε * (δ / 2)) ∧
    (∀ p ∈ D, ∀ d, |pd D d (fun q => lapseSource Λ t₀ δ X q - lapseSource Λ t₀ δ Y q) p| ≤ C * ε) ∧
    (∀ p ∈ D, |scalarSource t₀ δ X p - scalarSource t₀ δ Y p| ≤ C * ε * p.1) ∧
    sideC1Norm t₀ δ (fun q => scalarSource t₀ δ X q - scalarSource t₀ δ Y q) ≤ C * ε := by
  intro D C
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hp0 : ((0 : ℝ), t₀) ∈ D := ⟨le_rfl, by linarith, by simp, by linarith⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h.1.zero _ hp0)
  obtain ⟨h4, -, -, hmd2⟩ := ball_small_parameters hδ hδM hM
  have hm : 0 ≤ M := by linarith
  have hCb := sourceConstant_bounds hm
  have hC : 0 ≤ C := by dsimp [C]; linarith [hCb.1]
  obtain ⟨jr, jw, jn⟩ := sourceDifferenceJets hδ hδM hε hF hF hM hM hX hY h
  have jr' := jr.mono (mul_le_mul_of_nonneg_right hCb.2.1 hε)
  have jw' := jw.mono (mul_le_mul_of_nonneg_right hCb.2.2.1 hε)
  have jn' := jn.mono (mul_le_mul_of_nonneg_right hCb.2.2.2 hε)
  obtain ⟨crX, cwX, cnX⟩ := gtCt14_sources_regular hδ hmd2 hX
  obtain ⟨crY, cwY, cnY⟩ := gtCt14_sources_regular hδ hmd2 hY
  have dr := jetDist_sub hu crX crY jr'
  have dw := jetDist_sub hu cwX cwY jw'
  have dn := jetDist_sub hu cnX cnY jn'
  have br2 : ∀ p ∈ D, ∀ a b, |pd D a (pd D b
      (fun q => radiusSource Λ X q - radiusSource Λ Y q)) p| ≤ C * ε := by
    intro p hp a b
    simpa using ((dr.pd_zero b).pd_zero a).zero p hp
  have bw1 : ∀ p ∈ D, ∀ d, |pd D d
      (fun q => lapseSource Λ t₀ δ X q - lapseSource Λ t₀ δ Y q) p| ≤ C * ε := by
    intro p hp d
    simpa using (dw.pd_zero d).zero p hp
  refine ⟨?_, br2, ?_, bw1, ?_, sideC1Norm_le_of_jetDist hδ dn⟩
  · intro p hp d
    have hc : ContDiffOn ℝ 1 (pd D d (fun q => radiusSource Λ X q - radiusSource Λ Y q)) D :=
      pd_contDiffOn hu (crX.sub crY) d
    have hz : ∀ t, ((0 : ℝ), t) ∈ D →
        pd D d (fun q => radiusSource Λ X q - radiusSource Λ Y q) (0, t) = 0 := by
      intro t ht
      have e := pd_sub hu d (crX.differentiableOn two_ne_zero) (crY.differentiableOn two_ne_zero) ht
      change pd D d (fun q => radiusSource Λ X q - radiusSource Λ Y q) (0, t) =
        pd D d (radiusSource Λ X) (0, t) - pd D d (radiusSource Λ Y) (0, t) at e
      rw [e, ball_radiusSource_pd_gamma hδ hX d ht, ball_radiusSource_pd_gamma hδ hY d ht, sub_self]
    exact (radial_bound hδ hc hz (fun q hq => br2 q hq true d) hp).trans
      (mul_le_mul_of_nonneg_left hp.2.1 (mul_nonneg hC hε))
  · intro p hp
    have hz : ∀ t, ((0 : ℝ), t) ∈ D →
        lapseSource Λ t₀ δ X (0, t) - lapseSource Λ t₀ δ Y (0, t) = 0 := by
      intro t ht
      rw [ball_lapseSource_gamma hδ hF hX ht, ball_lapseSource_gamma hδ hF hY ht, sub_self]
    exact (radial_bound hδ (cwX.sub cwY) hz (fun q hq => bw1 q hq true) hp).trans
      (mul_le_mul_of_nonneg_left hp.2.1 (mul_nonneg hC hε))
  · intro p hp
    exact radial_bound hδ (cnX.sub cnY)
      (fun t ht => by rw [ball_scalarSource_gamma hδ hF hmd2 hX ht,
        ball_scalarSource_gamma hδ hF hmd2 hY ht, sub_self])
      (fun q hq => by
        have hh := (dn.pd_zero true).zero q hq
        change |partialU D (fun q => scalarSource t₀ δ X q - scalarSource t₀ δ Y q) q - 0| ≤ C * ε at hh
        simpa only [sub_zero] using hh) hp

end CriticalCollapse.GtCt14
