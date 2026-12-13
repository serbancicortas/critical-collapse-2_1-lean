module

public import CriticalCollapse.Proofs.GtCt14d.SourceBounds
public import CriticalCollapse.Proofs.GtCt14d.DataDifference

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Abel Loc4 Loc4b S0R SideS DsS3 SmallSet2.Unique

/-- Graph node GT-CT-14 (proof L.341–342,368): radial integration relative to the
centre value, without assuming that the trace vanishes. -/
theorem radial_difference_bound {t₀ δ K : ℝ} (_hδ : 0 < δ) {f : ℝ × ℝ → ℝ}
    (cf : ContDiffOn ℝ 1 f (deltaJ t₀ δ))
    (hK : ∀ q ∈ deltaJ t₀ δ, |partialU (deltaJ t₀ δ) f q| ≤ K)
    {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) : |f p - f (0, p.2)| ≤ K * p.1 := by
  have hline : ∀ s ∈ Icc 0 p.1, ((s, p.2) : ℝ × ℝ) ∈ deltaJ t₀ δ := by
    intro s hs
    exact ⟨hs.1, hs.2.trans hp.2.1, by linarith [hs.2, hp.2.2.1], by linarith [hs.2, hp.2.2.2]⟩
  have hg : ∀ s ∈ Icc 0 p.1, HasDerivWithinAt (fun x => f (x, p.2))
      (partialU (deltaJ t₀ δ) f (s, p.2)) (Icc 0 p.1) s := fun s hs =>
    LocPos.hasDerivWithinAt_sliceU ((cf.differentiableOn one_ne_zero) _ (hline s hs)) hline
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hg
    (fun s hs => by simpa only [Real.norm_eq_abs] using hK _ (hline s (Ico_subset_Icc_self hs)))
    p.1 ⟨hp.1, le_rfl⟩
  simpa only [Real.norm_eq_abs, sub_zero, Prod.mk.eta] using hh

/-- Graph node GT-CT-14 (proof L.368): source differences on two balls with different
data, including the sole nonvanishing centre contribution in the lapse source. -/
theorem sourceDifferenceBounds_wide {Λ t₀ δ M ε : ℝ} {F G : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hε : 0 ≤ ε)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    (hMG : 4 * (1 + |Λ| + fC2Norm t₀ δ G ^ 2) ≤ M)
    {X Y : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hY : Y ∈ gtCt14Ball Λ t₀ δ G M)
    (h : TripleDist (deltaJ t₀ δ) X Y ε) :
    let D := deltaJ t₀ δ
    let C := sourceConstant M
    let dF := fC2Norm t₀ δ (fun t => F t - G t)
    (∀ p ∈ D, ∀ d, |pd D d (fun q => radiusSource Λ X q - radiusSource Λ Y q) p| ≤ C * ε * (δ / 2)) ∧
    (∀ p ∈ D, ∀ a b, |pd D a (pd D b (fun q => radiusSource Λ X q - radiusSource Λ Y q)) p| ≤ C * ε) ∧
    (∀ p ∈ D, |lapseSource Λ t₀ δ X p - lapseSource Λ t₀ δ Y p| ≤ C * ε * (δ / 2) + 2 * M * dF) ∧
    (∀ p ∈ D, ∀ d, |pd D d (fun q => lapseSource Λ t₀ δ X q - lapseSource Λ t₀ δ Y q) p| ≤ C * ε) ∧
    (∀ p ∈ D, |scalarSource t₀ δ X p - scalarSource t₀ δ Y p| ≤ C * ε * p.1) ∧
    sideC1Norm t₀ δ (fun q => scalarSource t₀ δ X q - scalarSource t₀ δ Y q) ≤ C * ε := by
  intro D C dF
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨h4, -, -, hmd2⟩ := ball_small_parameters hδ hδM hMF
  have hm : 0 ≤ M := by linarith
  have hCb := sourceConstant_bounds hm
  have hC : 0 ≤ C := by dsimp [C]; linarith [hCb.1]
  obtain ⟨jr, jw, jn⟩ := sourceDifferenceJets hδ hδM hε hF hG hMF hMG hX hY h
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
    have hz : ∀ t, ((0 : ℝ), t) ∈ D →
        pd D d (fun q => radiusSource Λ X q - radiusSource Λ Y q) (0, t) = 0 := by
      intro t ht
      have e := pd_sub hu d (crX.differentiableOn two_ne_zero) (crY.differentiableOn two_ne_zero) ht
      change pd D d (fun q => radiusSource Λ X q - radiusSource Λ Y q) (0, t) =
        pd D d (radiusSource Λ X) (0, t) - pd D d (radiusSource Λ Y) (0, t) at e
      rw [e, ball_radiusSource_pd_gamma hδ hX d ht, ball_radiusSource_pd_gamma hδ hY d ht, sub_self]
    exact (radial_bound hδ (pd_contDiffOn hu (crX.sub crY) d) hz (fun q hq => br2 q hq true d) hp).trans
      (mul_le_mul_of_nonneg_left hp.2.1 (mul_nonneg hC hε))
  · intro p hp
    have hp0 : ((0 : ℝ), p.2) ∈ D := ⟨le_rfl, by linarith [hp.1, hp.2.1],
      by linarith [hp.1, hp.2.2.1], by linarith [hp.1, hp.2.2.2]⟩
    have aF := ball_scalar_pd_gamma hδ hF hX false hp0
    have aG := ball_scalar_pd_gamma hδ hG hY false hp0
    change partialV D X.2.2 (0, p.2) = partialV D (centreA F) (0, p.2) at aF
    change partialV D Y.2.2 (0, p.2) = partialV D (centreA G) (0, p.2) at aG
    have ba : |partialV D (centreA F) (0, p.2)| ≤ M := by
      rw [← aF]
      exact (ball_scalar_jets_le_M hδ hδM hF hMF hX hp0).1 false
    have bb : |partialV D (centreA G) (0, p.2)| ≤ M := by
      rw [← aG]
      exact (ball_scalar_jets_le_M hδ hδM hG hMG hY hp0).1 false
    have da : |partialV D (centreA F) (0, p.2) - partialV D (centreA G) (0, p.2)| ≤ dF :=
      ((centreA_difference_jetDist hδ hF hG).pd false).zero _ hp0
    have hc0 : |lapseSource Λ t₀ δ X (0, p.2) - lapseSource Λ t₀ δ Y (0, p.2)| ≤ 2 * M * dF := by
      rw [ball_lapseSource_gamma hδ hF hX hp0, ball_lapseSource_gamma hδ hG hY hp0]
      have hh := abs_mul_sub_mul_bound ba bb da da
      have he : (partialV D (centreA F) (0, p.2) ^ 2 + 2 * |Λ|) -
          (partialV D (centreA G) (0, p.2) ^ 2 + 2 * |Λ|) =
          partialV D (centreA F) (0, p.2) * partialV D (centreA F) (0, p.2) -
          partialV D (centreA G) (0, p.2) * partialV D (centreA G) (0, p.2) := by ring
      rw [he]
      exact hh.trans (by ring_nf; rfl)
    have hr := radial_difference_bound hδ (cwX.sub cwY) (fun q hq => bw1 q hq true) hp
    have hsum := abs_add_le
      ((lapseSource Λ t₀ δ X p - lapseSource Λ t₀ δ Y p) -
        (lapseSource Λ t₀ δ X (0, p.2) - lapseSource Λ t₀ δ Y (0, p.2)))
      (lapseSource Λ t₀ δ X (0, p.2) - lapseSource Λ t₀ δ Y (0, p.2))
    rw [sub_add_cancel] at hsum
    have hr' : C * ε * p.1 ≤ C * ε * (δ / 2) :=
      mul_le_mul_of_nonneg_left hp.2.1 (mul_nonneg hC hε)
    exact hsum.trans (add_le_add (hr.trans hr') hc0)
  · intro p hp
    exact radial_bound hδ (cnX.sub cnY)
      (fun t ht => by rw [ball_scalarSource_gamma hδ hF hmd2 hX ht,
        ball_scalarSource_gamma hδ hG hmd2 hY ht, sub_self])
      (fun q hq => by
        have hh := (dn.pd_zero true).zero q hq
        change |partialU D (fun q => scalarSource t₀ δ X q - scalarSource t₀ δ Y q) q - 0| ≤ C * ε at hh
        simpa only [sub_zero] using hh) hp

end CriticalCollapse.GtCt14
