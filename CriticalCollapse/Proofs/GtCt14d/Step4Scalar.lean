module

public import CriticalCollapse.Proofs.GtCt14d.ScalarSource
public import CriticalCollapse.Proofs.GtCt14d.Step4Radius

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Abel Loc4 Loc4b S0R SmallSet2.Unique SideS DsS3

/-- Graph node GT-CT-14 (proof L.347,357): the ball's first and second scalar partials
are bounded by the free radius `M`. -/
theorem ball_scalar_jets_le_M {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    (∀ d, |pd (deltaJ t₀ δ) d X.2.2 p| ≤ M) ∧
    (∀ d₁ d₂, |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.2) p| ≤ M) := by
  obtain ⟨h4, hd, -, -⟩ := ball_small_parameters hδ hδM hM
  have hK : fC2Norm t₀ δ F + 1 ≤ M := by
    nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F - 1)]
  exact ⟨fun d => (ball_scalar_pd hδ hF hX d hp).trans (by linarith [hp.2.1]),
    fun a b => (ball_scalar_pd2 hδ hF hX a b hp).trans hK⟩

/-- Graph node GT-CT-14 (proof L.347,358): every first partial of `N` is bounded by
`16M³`, a uniform constant independent of the datum at fixed free radius. -/
theorem ball_scalarSource_pd {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (d : Bool) {p : ℝ × ℝ}
    (hp : p ∈ deltaJ t₀ δ) : |pd (deltaJ t₀ δ) d (scalarSource t₀ δ X) p| ≤ 16 * M ^ 3 := by
  set D := deltaJ t₀ δ
  set R := loc4R t₀ δ X.1
  obtain ⟨h4, hd, -, hmd2⟩ := ball_small_parameters hδ hδM hM
  have hM0 : 0 ≤ M := by linarith
  have bR := ball_R_inv_abs hδ hmd2 hX hp
  have bdR : ∀ a, |pd D a R p| ≤ M := fun a =>
    (ball_R_pd hδ hX a hp).trans (by nlinarith [hp.1, hp.2.1])
  have bd2R : ∀ a b, |pd D a (pd D b R) p| ≤ M := fun a b => ball_R_pd2 hδ hX a b hp
  obtain ⟨bdf, bd2f⟩ := ball_scalar_jets_le_M hδ hδM hF hM hX hp
  have bp : ∀ a, |pd D a R p * pd D a X.2.2 p| ≤ M ^ 2 := by
    intro a
    rw [abs_mul]
    nlinarith [mul_le_mul (bdR a) (bdf a) (abs_nonneg _) hM0]
  have bdp : ∀ a, |pd D d (pd D a R) p * pd D a X.2.2 p +
      pd D a R p * pd D d (pd D a X.2.2) p| ≤ 2 * M ^ 2 := by
    intro a
    have b1 : |pd D d (pd D a R) p * pd D a X.2.2 p| ≤ M ^ 2 := by
      rw [abs_mul]; nlinarith [mul_le_mul (bd2R d a) (bdf a) (abs_nonneg _) hM0]
    have b2 : |pd D a R p * pd D d (pd D a X.2.2) p| ≤ M ^ 2 := by
      rw [abs_mul]; nlinarith [mul_le_mul (bdR a) (bd2f d a) (abs_nonneg _) hM0]
    exact (abs_add_le _ _).trans (by linarith)
  have bu := bp true
  have bv := bp false
  have bdu := bdp true
  have bdv := bdp false
  simp only [pd, ite_true, Bool.false_eq_true, ite_false] at bu bv
  change |pd D d (partialU D R) p * partialU D X.2.2 p +
    partialU D R p * pd D d (partialU D X.2.2) p| ≤ 2 * M ^ 2 at bdu
  change |pd D d (partialV D R) p * partialV D X.2.2 p +
    partialV D R p * pd D d (partialV D X.2.2) p| ≤ 2 * M ^ 2 at bdv
  have bQ : |-partialU D R p * partialU D X.2.2 p +
      partialV D R p * partialV D X.2.2 p| ≤ 2 * M ^ 2 := by
    simp only [neg_mul]
    have hh := abs_add_le (-partialU D R p * partialU D X.2.2 p)
      (partialV D R p * partialV D X.2.2 p)
    rw [neg_mul, abs_neg] at hh
    exact hh.trans (by linarith)
  have bQd : |-(pd D d (partialU D R) p * partialU D X.2.2 p +
        partialU D R p * pd D d (partialU D X.2.2) p) +
      (pd D d (partialV D R) p * partialV D X.2.2 p +
        partialV D R p * pd D d (partialV D X.2.2) p)| ≤ 4 * M ^ 2 := by
    have hh := abs_add_le (-(pd D d (partialU D R) p * partialU D X.2.2 p +
        partialU D R p * pd D d (partialU D X.2.2) p))
      (pd D d (partialV D R) p * partialV D X.2.2 p +
        partialV D R p * pd D d (partialV D X.2.2) p)
    rw [abs_neg] at hh
    exact hh.trans (by linarith)
  rw [pd_scalarSource hδ hX.1.1 hX.1.2.2 (gtCt14Ball_Rpos hδ hmd2 hX) d hp]
  have bi : |-(R p)⁻¹ * (R p)⁻¹ * pd D d R p| ≤ 4 * M := by
    simp only [abs_mul, abs_neg]
    have biR : |(R p)⁻¹| ≤ 2 := bR
    have brr : |(R p)⁻¹| * |(R p)⁻¹| ≤ 4 := by
      nlinarith [mul_le_mul biR biR (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [mul_le_mul brr (bdR d) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)]
  have b1 : |-(R p)⁻¹ * (R p)⁻¹ * pd D d R p *
      (-partialU D R p * partialU D X.2.2 p + partialV D R p * partialV D X.2.2 p)| ≤
      8 * M ^ 3 := by
    rw [abs_mul]
    have hh := mul_le_mul bi bQ (abs_nonneg _) (by positivity : 0 ≤ 4 * M)
    nlinarith
  have b2 : |(R p)⁻¹ * (-(pd D d (partialU D R) p * partialU D X.2.2 p +
      partialU D R p * pd D d (partialU D X.2.2) p) +
      (pd D d (partialV D R) p * partialV D X.2.2 p +
        partialV D R p * pd D d (partialV D X.2.2) p))| ≤ 8 * M ^ 2 := by
    rw [abs_mul]
    nlinarith [mul_le_mul bR bQd (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  have hh := abs_add_le
    (-(R p)⁻¹ * (R p)⁻¹ * pd D d R p *
      (-partialU D R p * partialU D X.2.2 p + partialV D R p * partialV D X.2.2 p))
    ((R p)⁻¹ * (-(pd D d (partialU D R) p * partialU D X.2.2 p +
      partialU D R p * pd D d (partialU D X.2.2) p) +
      (pd D d (partialV D R) p * partialV D X.2.2 p +
        partialV D R p * pd D d (partialV D X.2.2) p)))
  have hcube : M ^ 2 ≤ M ^ 3 := by nlinarith [mul_nonneg (sq_nonneg M) (by linarith : 0 ≤ M - 1)]
  exact hh.trans (by linarith)

/-- Graph node GT-CT-14 (proof L.347,358): `‖N‖_{C¹} ≤ 16M³`. -/
theorem ball_scalarSource_C1 {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) :
    sideC1Norm t₀ δ (scalarSource t₀ δ X) ≤ 16 * M ^ 3 := by
  obtain ⟨h4, hd, -, hmd2⟩ := ball_small_parameters hδ hδM hM
  have hm : 0 ≤ M := by linarith
  have hc : M ^ 2 ≤ M ^ 3 := by nlinarith [mul_nonneg (sq_nonneg M) (by linarith : 0 ≤ M - 1)]
  have hK : fC2Norm t₀ δ F + δ / 2 ≤ M := by
    nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F - 1)]
  have sup_bound : ∀ {g : ℝ × ℝ → ℝ}, (∀ p ∈ deltaJ t₀ δ, |g p| ≤ 16 * M ^ 3) →
      sideC0Norm t₀ δ g ≤ 16 * M ^ 3 := by
    intro g hg
    apply csSup_le
    · exact ⟨_, (by exact ⟨(0, t₀), ⟨le_rfl, by linarith, by simp, by linarith⟩, rfl⟩)⟩
    · rintro y ⟨p, hp, rfl⟩
      exact hg p hp
  apply max_le _ (max_le _ _) <;> apply sup_bound
  · intro p hp
    have hb := ball_scalarSource_abs hδ hmd2 hF hX hp
    have hp0 := hp.1
    have hn := fC2Norm_nonneg t₀ δ F
    have hb' : 4 * M * (fC2Norm t₀ δ F + δ / 2) * p.1 ≤ 4 * M ^ 2 := by
      calc _ ≤ 4 * M * M * 1 := by gcongr; linarith [hp.2.1]
        _ = _ := by ring
    exact hb.trans (hb'.trans (by nlinarith))
  · exact fun p hp => ball_scalarSource_pd hδ hδM hF hM hX true hp
  · exact fun p hp => ball_scalarSource_pd hδ hδM hF hM hX false hp

/-- Graph node GT-CT-14 (proof L.358): the scalar component of `Φ` preserves the ball bound
when `40M³δ ≤ 1`, in addition to `4Mδ ≤ 1`. -/
theorem gtCt14Map_scalar_invariant {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hδS : 40 * M ^ 3 * δ ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) :
    ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (gtCt14Map Λ t₀ δ F X).2.2) p -
        pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (centreA F)) p| ≤ 1 := by
  set D := deltaJ t₀ δ
  set N := scalarSource t₀ δ X
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨h4, hd, -, hmd2⟩ := ball_small_parameters hδ hδM hM
  have hm : 0 ≤ M := by linarith
  have hc : M ^ 2 ≤ M ^ 3 := by nlinarith [mul_nonneg (sq_nonneg M) (by linarith : 0 ≤ M - 1)]
  have hK : fC2Norm t₀ δ F + δ / 2 ≤ M := by
    nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F - 1)]
  have hN := (gtCt14_sources_regular hδ hmd2 hX).2.2
  have hA := (centreA_props hδ hF).1
  have hS : ContDiffOn ℝ 2 (sideS N) D := (SideS3.gtCtS0_epd_positiveWidth hδ hN).1
  have en : EqOn (fun q => (gtCt14Map Λ t₀ δ F X).2.2 q - centreA F q) (sideS N) D :=
    fun _ _ => by dsimp [gtCt14Map]; ring
  intro p hp d₁ d₂
  have e := pd2_sub hu d₁ d₂ (hA.add hS) hA hp
  change pd D d₁ (pd D d₂ (fun q => (gtCt14Map Λ t₀ δ F X).2.2 q - centreA F q)) p =
    pd D d₁ (pd D d₂ (gtCt14Map Λ t₀ δ F X).2.2) p - pd D d₁ (pd D d₂ (centreA F)) p at e
  rw [← e, pd_congr d₁ (pd_congr d₂ en) hp]
  have hB : ∀ q ∈ D, |N q| ≤ (4 * M ^ 2) * q.1 := by
    intro q hq
    have hb := ball_scalarSource_abs hδ hmd2 hF hX hq
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 4 * M)) hq.1
    exact hb.trans (by nlinarith)
  have hs := gtCtS3p_vanishing hδ hN hB hp
  have hg := ball_scalarSource_C1 hδ hδM hF hM hX
  have hb : (2 * (4 * M ^ 2) + 2 * sideC1Norm t₀ δ N) * p.1 ≤ 1 := by
    have hi : (2 * (4 * M ^ 2) + 2 * sideC1Norm t₀ δ N) * p.1 ≤
        (8 * M ^ 2 + 32 * M ^ 3) * (δ / 2) := by
      apply mul_le_mul _ hp.2.1 hp.1 (by positivity)
      linarith
    have hh : (8 * M ^ 2 + 32 * M ^ 3) * (δ / 2) ≤ 20 * M ^ 3 * δ := by
      nlinarith [mul_le_mul_of_nonneg_right hc hδ.le]
    linarith
  cases d₁ <;> cases d₂
  · exact hs.1.trans hb
  · exact hs.2.2.1.trans hb
  · exact hs.2.1.trans hb
  · exact hs.2.2.2.trans hb

end CriticalCollapse.GtCt14
