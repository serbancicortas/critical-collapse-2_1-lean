module

public import CriticalCollapse.Proofs.GtCt14b.Linear
public import CriticalCollapse.Proofs.DsS3.SecondOrder

/-!
# GT-CT-14, step 5: the distance of `Φ(X)` and `Φ(Y)` from the source differences

: with `ΔH_r, ΔH_ω, ΔN` the differences of the sources of two ball
elements, GT-CT-D1 (third- and second-order bounds), GT-CT-S3′ (vanishing case) and step 1
(`tripleDist_of_top`) give
`‖ΔΦ‖ ≤ max(a + (δ/2) b, c + (δ/2) e, (2B + 2g) δ/2)`
where `|∂ΔH_r| ≤ a`, `|∂_t²ΔH_r| ≤ b`, `|ΔH_ω| ≤ c`, `|∂ΔH_ω| ≤ e`, `|ΔN| ≤ Bρ`,
`‖ΔN‖_{C¹} ≤ g`. What remains for the contraction is to bound `a, b, c, e, B, g` by the
distance of `X` and `Y` (the source-difference estimates of L.356–359).
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Abel Loc4 Loc4b S0R SideS SideS3 DsS3 SmallSet2.Unique

/-- Source regularity on the ball: `H_r ∈ C²`, `H_ω ∈ C¹`, `N ∈ C¹`. -/
theorem gtCt14_sources_regular {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hMδ : M * δ ^ 2 ≤ 2)
    {X : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) :
    ContDiffOn ℝ 2 (radiusSource Λ X) (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 1 (lapseSource Λ t₀ δ X) (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 1 (scalarSource t₀ δ X) (deltaJ t₀ δ) := by
  have hRpos := gtCt14Ball_Rpos hδ hMδ hX
  obtain ⟨⟨hr, hω, hφ⟩, -, -⟩ := hX
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hr2 : ContDiffOn ℝ 2 X.1 D := hr.of_le (by norm_num)
  have hw1 : ContDiffOn ℝ 1 X.2.1 D := hω.of_le (by norm_num)
  have hfU : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD hu hφ
  have hfV : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hu hφ
  have hR : ContDiffOn ℝ 2 (loc4R t₀ δ X.1) D := (loc4Prod_R t₀ hδ 2 hr).1
  have hR1 : ContDiffOn ℝ 1 (loc4R t₀ δ X.1) D := hR.of_le (by norm_num)
  have hRU : ContDiffOn ℝ 1 (partialU D (loc4R t₀ δ X.1)) D := contDiffOn_dirD hu hR
  have hRV : ContDiffOn ℝ 1 (partialV D (loc4R t₀ δ X.1)) D := contDiffOn_dirD hu hR
  exact ⟨(contDiffOn_const.mul hω.exp).mul hr2,
    ((hfV.pow 2).sub (hfU.pow 2)).add (contDiffOn_const.mul hw1.exp),
    (hR1.inv (fun p hp => (hRpos p hp).ne')).mul (((hRU.neg).mul hfU).add (hRV.mul hfV))⟩

theorem pd3_congr {D : Set (ℝ × ℝ)} (d₁ d₂ d₃ : Bool) {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) :
    EqOn (pd D d₁ (pd D d₂ (pd D d₃ f))) (pd D d₁ (pd D d₂ (pd D d₃ g))) D :=
  pd_congr d₁ (pd_congr d₂ (pd_congr d₃ h))

/-- Step 5 (L.360–362), operator half: the `C³ × C² × C²` distance of `Φ(X)` and `Φ(Y)` for
`X, Y ∈ 𝔅(M)` is bounded through the source differences. -/
theorem gtCt14Map_tripleDist_of_sources {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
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
    TripleDist (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) (gtCt14Map Λ t₀ δ F Y)
      (max (a + δ / 2 * b) (max (c + δ / 2 * e) ((2 * B + 2 * g) * (δ / 2)))) := by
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
  refine tripleDist_of_top hδ hδ2 regX regY gamX gamY ?_ ?_ ?_
  · intro p hp d₁ d₂ d₃
    rw [pd3_congr d₁ d₂ d₃ eq1 hp]
    have h3 := gtCtD1_thirdOrderBound t₀ hδ 0 (H := ΔHr) (by exact_mod_cast cHr) (M₁ := a)
      (M₂ := b) ha hb hp d₁ d₂ d₃
    have hρ : p.1 ≤ δ / 2 := hp.2.1
    refine h3.trans ((add_le_add_right (mul_le_mul_of_nonneg_right hρ hb0) a).trans ?_)
    linarith [le_max_left (a + δ / 2 * b) (max (c + δ / 2 * e) ((2 * B + 2 * g) * (δ / 2)))]
  · intro p hp d₁ d₂
    rw [pd_congr d₁ (pd_congr d₂ eq2) hp]
    have h2 := gtCtD1_secondOrderBound t₀ hδ 0 (H := ΔHw) (by exact_mod_cast cHw) (M₀ := c)
      (M₁ := e) hc he hp
    have hρ : p.1 * e ≤ δ / 2 * e := mul_le_mul_of_nonneg_right hp.2.1 he0
    have hmax : c + δ / 2 * e ≤
        max (a + δ / 2 * b) (max (c + δ / 2 * e) ((2 * B + 2 * g) * (δ / 2))) :=
      (le_max_left _ _).trans (le_max_right _ _)
    cases d₁ <;> cases d₂ <;> simp only [pd, Bool.false_eq_true, ite_true, ite_false]
    · exact h2.2.2.2.trans (by linarith)
    · exact h2.2.1.trans (by linarith)
    · exact h2.2.2.1.trans (by linarith)
    · exact h2.1.trans (by linarith)
  · intro p hp d₁ d₂
    rw [pd_congr d₁ (pd_congr d₂ eq3) hp]
    have h2 := gtCtS3p_vanishing hδ (g := ΔN) cN hB hp
    have hs : sideC1Norm t₀ δ ΔN ≤ g := hg
    have hρ : (2 * B + 2 * sideC1Norm t₀ δ ΔN) * p.1 ≤ (2 * B + 2 * g) * (δ / 2) := by
      have h0 : 0 ≤ 2 * B + 2 * g := by positivity
      calc (2 * B + 2 * sideC1Norm t₀ δ ΔN) * p.1 ≤ (2 * B + 2 * g) * p.1 :=
            mul_le_mul_of_nonneg_right (by linarith) hp.1
        _ ≤ (2 * B + 2 * g) * (δ / 2) := mul_le_mul_of_nonneg_left hp.2.1 h0
    have hmax : (2 * B + 2 * g) * (δ / 2) ≤
        max (a + δ / 2 * b) (max (c + δ / 2 * e) ((2 * B + 2 * g) * (δ / 2))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    cases d₁ <;> cases d₂ <;> simp only [pd, Bool.false_eq_true, ite_true, ite_false]
    · exact h2.1.trans (hρ.trans hmax)
    · exact h2.2.2.1.trans (hρ.trans hmax)
    · exact h2.2.1.trans (hρ.trans hmax)
    · exact h2.2.2.2.trans (hρ.trans hmax)

end CriticalCollapse.GtCt14
