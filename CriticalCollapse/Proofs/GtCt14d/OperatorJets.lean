module

public import CriticalCollapse.Proofs.GtCt14d.BallJets
public import CriticalCollapse.Proofs.GtCt14d.DataDifference

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Abel Loc4 Loc4b S0R SideS DsS3 SmallSet2.Unique

/-- Graph node GT-CT-14 (proof L.355–362,368): full third jets of a sideways wave
with source vanishing on Γ are controlled by the D1 third-order estimate. -/
theorem sideD_jetBound_three {t₀ δ a b : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hb : 0 ≤ b)
    {H : ℝ × ℝ → ℝ} (cH : ContDiffOn ℝ 2 H (deltaJ t₀ δ))
    (h0 : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → H (0, t) = 0)
    (ha : ∀ p ∈ deltaJ t₀ δ, |partialU (deltaJ t₀ δ) H p| ≤ a ∧ |partialV (deltaJ t₀ δ) H p| ≤ a)
    (hb2 : ∀ p ∈ deltaJ t₀ δ, |partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) H) p| ≤ b) :
    JetDist 3 (deltaJ t₀ δ) (sideD H) (fun _ => 0) (a + δ / 2 * b) := by
  obtain ⟨cD, -, gD, -, gDD⟩ := gtCtD1_kge1 t₀ hδ 1 (by exact_mod_cast cH)
  have cD' : ContDiffOn ℝ 3 (sideD H) (deltaJ t₀ δ) := by exact_mod_cast cD
  apply jetDist3_of_top hδ hδ2 cD'
  · intro t ht
    exact ⟨(gD t ht).1, (gD t ht).2, (gDD t ht).trans (h0 t ht)⟩
  · intro p hp d₁ d₂ d₃
    have hh := gtCtD1_thirdOrderBound t₀ hδ 0 (by exact_mod_cast cH) ha hb2 hp d₁ d₂ d₃
    exact hh.trans (by linarith [mul_le_mul_of_nonneg_right hp.2.1 hb])

/-- Graph node GT-CT-14 (proof L.357,360–362,368): full second jets of the sideways wave. -/
theorem sideD_jetBound_two {t₀ δ c e : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) (he : 0 ≤ e)
    {H : ℝ × ℝ → ℝ} (cH : ContDiffOn ℝ 1 H (deltaJ t₀ δ))
    (hc : ∀ p ∈ deltaJ t₀ δ, |H p| ≤ c)
    (he1 : ∀ p ∈ deltaJ t₀ δ, |partialU (deltaJ t₀ δ) H p| ≤ e ∧ |partialV (deltaJ t₀ δ) H p| ≤ e) :
    JetDist 2 (deltaJ t₀ δ) (sideD H) (fun _ => 0) (c + δ / 2 * e) := by
  obtain ⟨cD, -, gD, -, -⟩ := gtCtD1_kge1 t₀ hδ 0 (by exact_mod_cast cH)
  have cD' : ContDiffOn ℝ 2 (sideD H) (deltaJ t₀ δ) := by exact_mod_cast cD
  apply jetDist2_of_top hδ hδ2 cD' gD
  intro p hp d₁ d₂
  have hh := gtCtD1_secondOrderBound t₀ hδ 0 (by exact_mod_cast cH) hc he1 hp
  have hb : c + p.1 * e ≤ c + δ / 2 * e := by linarith [mul_le_mul_of_nonneg_right hp.2.1 he]
  cases d₁ <;> cases d₂ <;> simp only [pd, Bool.false_eq_true, ite_true, ite_false]
  · exact hh.2.2.2.trans hb
  · exact hh.2.1.trans hb
  · exact hh.2.2.1.trans hb
  · exact hh.1.trans hb

/-- Graph node GT-CT-14 (proof L.358,360–362,368): full second jets of the vanishing-source
EPD solution are controlled by S3′. -/
theorem sideS_jetBound_two {t₀ δ B g : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hB0 : 0 ≤ B) (hg0 : 0 ≤ g)
    {N : ℝ × ℝ → ℝ} (cN : ContDiffOn ℝ 1 N (deltaJ t₀ δ))
    (hB : ∀ p ∈ deltaJ t₀ δ, |N p| ≤ B * p.1) (hg : sideC1Norm t₀ δ N ≤ g) :
    JetDist 2 (deltaJ t₀ δ) (sideS N) (fun _ => 0) ((2 * B + 2 * g) * (δ / 2)) := by
  obtain ⟨cS, -, gS⟩ := SideS3.gtCtS0_epd_positiveWidth hδ cN
  apply jetDist2_of_top hδ hδ2 cS (fun t ht => ⟨(gS t ht).1, (gS t ht).2.1⟩)
  intro p hp d₁ d₂
  have hh := gtCtS3p_vanishing hδ cN hB hp
  have hb : (2 * B + 2 * sideC1Norm t₀ δ N) * p.1 ≤ (2 * B + 2 * g) * (δ / 2) := by
    calc _ ≤ (2 * B + 2 * g) * p.1 := mul_le_mul_of_nonneg_right (by linarith) hp.1
      _ ≤ _ := mul_le_mul_of_nonneg_left hp.2.1 (by positivity)
  cases d₁ <;> cases d₂ <;> simp only [pd, Bool.false_eq_true, ite_true, ite_false]
  · exact hh.1.trans hb
  · exact hh.2.2.1.trans hb
  · exact hh.2.1.trans hb
  · exact hh.2.2.2.trans hb

/-- Graph node GT-CT-14 (proof L.368): the operator comparison with different data,
retaining the free-solution difference. The hypotheses here are analytic source bounds,
which are discharged by the source comparison lemmas. -/
theorem mapDifferenceJets_of_sources {Λ t₀ δ M a b c e B g : ℝ} {F G : ℝ → ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hmd2 : M * δ ^ 2 ≤ 2)
    (hb0 : 0 ≤ b) (he0 : 0 ≤ e) (hB0 : 0 ≤ B) (hg0 : 0 ≤ g)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀ + δ)))
    {X Y : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hY : Y ∈ gtCt14Ball Λ t₀ δ G M)
    (ha : ∀ p ∈ deltaJ t₀ δ, |partialU (deltaJ t₀ δ) (fun q => radiusSource Λ X q - radiusSource Λ Y q) p| ≤ a ∧
      |partialV (deltaJ t₀ δ) (fun q => radiusSource Λ X q - radiusSource Λ Y q) p| ≤ a)
    (hb : ∀ p ∈ deltaJ t₀ δ, |partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ)
      (fun q => radiusSource Λ X q - radiusSource Λ Y q)) p| ≤ b)
    (hc : ∀ p ∈ deltaJ t₀ δ, |lapseSource Λ t₀ δ X p - lapseSource Λ t₀ δ Y p| ≤ c)
    (he : ∀ p ∈ deltaJ t₀ δ, |partialU (deltaJ t₀ δ) (fun q => lapseSource Λ t₀ δ X q - lapseSource Λ t₀ δ Y q) p| ≤ e ∧
      |partialV (deltaJ t₀ δ) (fun q => lapseSource Λ t₀ δ X q - lapseSource Λ t₀ δ Y q) p| ≤ e)
    (hB : ∀ p ∈ deltaJ t₀ δ, |scalarSource t₀ δ X p - scalarSource t₀ δ Y p| ≤ B * p.1)
    (hg : sideC1Norm t₀ δ (fun q => scalarSource t₀ δ X q - scalarSource t₀ δ Y q) ≤ g) :
    TripleDist (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) (gtCt14Map Λ t₀ δ G Y)
      (max (a + δ / 2 * b) (max (c + δ / 2 * e)
        (fC2Norm t₀ δ (fun t => F t - G t) + (2 * B + 2 * g) * (δ / 2)))) := by
  set D := deltaJ t₀ δ
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨crX, cwX, cnX⟩ := gtCt14_sources_regular hδ hmd2 hX
  obtain ⟨crY, cwY, cnY⟩ := gtCt14_sources_regular hδ hmd2 hY
  have cDX : ContDiffOn ℝ 3 (sideD (radiusSource Λ X)) D := by
    exact_mod_cast (gtCtD1_kge1 t₀ hδ 1 (by exact_mod_cast crX)).1
  have cDY : ContDiffOn ℝ 3 (sideD (radiusSource Λ Y)) D := by
    exact_mod_cast (gtCtD1_kge1 t₀ hδ 1 (by exact_mod_cast crY)).1
  have cWX : ContDiffOn ℝ 2 (sideD (lapseSource Λ t₀ δ X)) D := by
    exact_mod_cast (gtCtD1_kge1 t₀ hδ 0 (by exact_mod_cast cwX)).1
  have cWY : ContDiffOn ℝ 2 (sideD (lapseSource Λ t₀ δ Y)) D := by
    exact_mod_cast (gtCtD1_kge1 t₀ hδ 0 (by exact_mod_cast cwY)).1
  have cSX : ContDiffOn ℝ 2 (sideS (scalarSource t₀ δ X)) D := (SideS3.gtCtS0_epd_positiveWidth hδ cnX).1
  have cSY : ContDiffOn ℝ 2 (sideS (scalarSource t₀ δ Y)) D := (SideS3.gtCtS0_epd_positiveWidth hδ cnY).1
  have dr0 := sideD_jetBound_three hδ hδ2 hb0 (crX.sub crY)
    (fun t ht => by simp [radiusSource, (hX.2.1 t ht).1, (hY.2.1 t ht).1]) ha hb
  have dw0 := sideD_jetBound_two hδ hδ2 he0 (cwX.sub cwY) hc he
  have dn0 := sideS_jetBound_two hδ hδ2 hB0 hg0 (cnX.sub cnY) hB hg
  have dr := jetDist_of_sub hu cDX cDY
    (dr0.congr (fun p hp => (sideD_sub hδ (crX.of_le (by norm_num)) (crY.of_le (by norm_num)) hp).symm)
      (fun _ _ => rfl))
  have dw := jetDist_of_sub hu cWX cWY
    (dw0.congr (fun p hp => (sideD_sub hδ cwX cwY hp).symm) (fun _ _ => rfl))
  have dn := jetDist_of_sub hu cSX cSY
    (dn0.congr (fun p hp => (sideS_sub hδ cnX cnY hp).symm) (fun _ _ => rfl))
  have da := centreA_difference_jetDist hδ hF hG
  have rr := jetDist_add hu contDiffOn_fst contDiffOn_fst cDX cDY
    (JetDist.refl (f := fun q : ℝ × ℝ => q.1) le_rfl) dr
  have ff := jetDist_add hu (centreA_props hδ hF).1 (centreA_props hδ hG).1 cSX cSY da dn
  refine ⟨?_, dw.mono ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  · have rr' : JetDist 3 D (gtCt14Map Λ t₀ δ F X).1 (gtCt14Map Λ t₀ δ G Y).1
        (a + δ / 2 * b) := by
      have hh : JetDist 3 D (fun q => q.1 + sideD (radiusSource Λ X) q)
          (fun q => q.1 + sideD (radiusSource Λ Y) q) (a + δ / 2 * b) := by
        simpa only [zero_add] using rr
      exact hh.congr (fun _ _ => rfl) (fun _ _ => rfl)
    exact rr'.mono (le_max_left _ _)
  · exact ff.mono ((le_max_right _ _).trans (le_max_right _ _))

end CriticalCollapse.GtCt14
