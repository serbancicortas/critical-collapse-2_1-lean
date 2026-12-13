module

public import CriticalCollapse.Proofs.GtCt14d.RadiusSource

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Abel Loc4 Loc4b S0R SmallSet2.Unique

/-- Graph node GT-CT-14 (proof L.355–359): consequences of the data radius and the
first small-triangle threshold, which depends only on `M`. -/
theorem ball_small_parameters {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) :
    4 ≤ M ∧ δ ≤ 1 / 16 ∧ M * δ ≤ 1 / 4 ∧ M * δ ^ 2 ≤ 2 := by
  have h4 : 4 ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  have hd : δ ≤ 1 / 16 := by nlinarith
  exact ⟨h4, hd, by linarith, by nlinarith⟩

/-- Graph node GT-CT-14 (proof L.355): simple uniform bounds for differentiating `H_r`. -/
theorem ball_radius_source_bounds {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) {p : ℝ × ℝ}
    (hp : p ∈ deltaJ t₀ δ) :
    Real.exp (X.2.1 p) ≤ 3 / 2 ∧ |X.1 p| ≤ δ ∧
      (∀ d, |pd (deltaJ t₀ δ) d X.1 p| ≤ 9 / 8) ∧
      (∀ d, |pd (deltaJ t₀ δ) d X.2.1 p| ≤ 1 / 8) ∧
      (∀ d₁ d₂, |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.1) p| ≤ 1 / 8) := by
  obtain ⟨h4, hd, hmd, -⟩ := ball_small_parameters hδ hδM hM
  have hr : M * δ ^ 2 ≤ δ / 4 := by nlinarith
  have hM0 : 0 ≤ M := by linarith
  have bw := ball_lapse_abs hδ hX hp
  have bwp : M * (δ / 2) * p.1 ≤ δ / 16 := by
    have := mul_le_mul_of_nonneg_left hp.2.1 (mul_nonneg hM0 (by linarith : 0 ≤ δ / 2))
    nlinarith
  have bdr : ∀ d, |pd (deltaJ t₀ δ) d X.1 p| ≤ 9 / 8 := by
    intro d
    have := ball_radius_pd hδ hX d hp
    linarith
  refine ⟨?_, ?_, bdr, ?_, ?_⟩
  · have h := exp_le_one_add_two_abs (x := X.2.1 p) (by linarith [le_abs_self (X.2.1 p)])
    linarith
  · have hb := ball_radius_abs hδ hX hp
    have he : (1 + M * δ ^ 2 / 4) * p.1 ≤ (9 / 8) * (δ / 2) := by
      apply mul_le_mul _ hp.2.1 hp.1 (by norm_num)
      linarith
    linarith
  · intro d
    have := (ball_lapse_pd hδ hX d hp).trans (mul_le_mul_of_nonneg_left hp.2.1 hM0)
    linarith
  · intro d₁ d₂
    have := (ball_radius_pd2 hδ hX d₁ d₂ hp).trans (mul_le_mul_of_nonneg_left hp.2.1 hM0)
    linarith

/-- Graph node GT-CT-14 (proof L.355): every first partial of the radius source is
bounded by `7|Λ|/2`, and every second partial by `4|Λ|`. -/
theorem ball_radiusSource_jets {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) {p : ℝ × ℝ}
    (hp : p ∈ deltaJ t₀ δ) :
    (∀ d, |pd (deltaJ t₀ δ) d (radiusSource Λ X) p| ≤ 7 * |Λ| / 2) ∧
    (∀ d₁ d₂, |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (radiusSource Λ X)) p| ≤ 4 * |Λ|) := by
  set D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hr : ContDiffOn ℝ 2 X.1 D := hX.1.1.of_le (by norm_num)
  have hw : ContDiffOn ℝ 2 X.2.1 D := hX.1.2.1
  obtain ⟨h4, hd, hmd, -⟩ := ball_small_parameters hδ hδM hM
  obtain ⟨be, br, bdr, bdw, bd2r⟩ := ball_radius_source_bounds hδ hδM hM hX hp
  have hL := abs_nonneg Λ
  have he0 := (Real.exp_pos (X.2.1 p)).le
  have brw : ∀ d, |X.1 p * pd D d X.2.1 p| ≤ δ / 8 := by
    intro d
    rw [abs_mul]
    have := mul_le_mul br (bdw d) (abs_nonneg _) hδ.le
    nlinarith
  constructor
  · intro d
    rw [pd_radiusSource hu hr hw d hp]
    simp only [abs_mul, abs_two, abs_abs, abs_of_nonneg he0]
    have bi : |pd D d X.1 p + X.1 p * pd D d X.2.1 p| ≤ 9 / 8 + δ / 8 :=
      (abs_add_le _ _).trans (add_le_add (bdr d) (brw d))
    calc _ ≤ 2 * |Λ| * (3 / 2) * (9 / 8 + δ / 8) := by gcongr
      _ ≤ 7 * |Λ| / 2 := by nlinarith [mul_le_mul_of_nonneg_left hd hL]
  · intro d₁ d₂
    rw [pd2_radiusSource hu hr hw d₁ d₂ hp]
    simp only [abs_mul, abs_two, abs_abs, abs_of_nonneg he0]
    have bt : ∀ a b, |pd D a X.1 p * pd D b X.2.1 p| ≤ 9 / 64 := by
      intro a b
      rw [abs_mul]
      have := mul_le_mul (bdr a) (bdw b) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 9 / 8)
      norm_num at this ⊢
      linarith
    have bww : |pd D d₁ X.2.1 p * pd D d₂ X.2.1 p| ≤ 1 / 64 := by
      rw [abs_mul]
      have := mul_le_mul (bdw d₁) (bdw d₂) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 8)
      norm_num at this ⊢
      linarith
    have bw2 : |pd D d₁ (pd D d₂ X.2.1) p + pd D d₁ X.2.1 p * pd D d₂ X.2.1 p| ≤ M + 1 / 64 :=
      (abs_add_le _ _).trans (add_le_add (hX.2.2.2.1 p hp d₁ d₂) bww)
    have brww : |X.1 p * (pd D d₁ (pd D d₂ X.2.1) p +
        pd D d₁ X.2.1 p * pd D d₂ X.2.1 p)| ≤ δ * (M + 1 / 64) := by
      rw [abs_mul]; exact mul_le_mul br bw2 (abs_nonneg _) hδ.le
    have bi : |pd D d₁ (pd D d₂ X.1) p + pd D d₁ X.1 p * pd D d₂ X.2.1 p +
        pd D d₂ X.1 p * pd D d₁ X.2.1 p + X.1 p *
          (pd D d₁ (pd D d₂ X.2.1) p + pd D d₁ X.2.1 p * pd D d₂ X.2.1 p)| ≤
        1 / 8 + 9 / 64 + 9 / 64 + δ * (M + 1 / 64) := by
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (bd2r d₁ d₂) (bt d₁ d₂))) (bt d₂ d₁))) brww)
    have bi' : 1 / 8 + 9 / 64 + 9 / 64 + δ * (M + 1 / 64) ≤ 1 := by nlinarith
    calc _ ≤ 2 * |Λ| * (3 / 2) * 1 := by gcongr; exact bi.trans bi'
      _ ≤ 4 * |Λ| := by nlinarith

/-- Graph node GT-CT-14 (proof L.355): the radius component of `Φ` preserves the ball bound
under the threshold `4Mδ ≤ 1`. -/
theorem gtCt14Map_radius_invariant {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) :
    ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ d₃ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂
        (pd (deltaJ t₀ δ) d₃ (gtCt14Map Λ t₀ δ F X).1)) p| ≤ M := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨h4, hd, -, hmd2⟩ := ball_small_parameters hδ hδM hM
  have hH := (gtCt14_sources_regular hδ hmd2 hX).1
  have hD : ContDiffOn ℝ 3 (sideD (radiusSource Λ X)) (deltaJ t₀ δ) := by
    exact_mod_cast (gtCtD1_kge1 t₀ hδ 1 (by exact_mod_cast hH)).1
  intro p hp d₁ d₂ d₃
  have hb := gtCtD1_thirdOrderBound t₀ hδ 0 (by exact_mod_cast hH)
    (M₁ := 7 * |Λ| / 2) (M₂ := 4 * |Λ|)
    (fun q hq => ⟨(ball_radiusSource_jets hδ hδM hM hX hq).1 true,
      (ball_radiusSource_jets hδ hδM hM hX hq).1 false⟩)
    (fun q hq => (ball_radiusSource_jets hδ hδM hM hX hq).2 false false) hp d₁ d₂ d₃
  have e1 := pd_add hu (differentiableOn_fst) (hD.differentiableOn (by norm_num)) d₃
  have e2 : EqOn (pd (deltaJ t₀ δ) d₃ (fun q : ℝ × ℝ => q.1))
      (fun _ => if d₃ then 1 else 0) (deltaJ t₀ δ) :=
    pd_radial hu (fun x => hasDerivAt_id x) d₃
  have e3 : EqOn (pd (deltaJ t₀ δ) d₂ (pd (deltaJ t₀ δ) d₃
      (gtCt14Map Λ t₀ δ F X).1))
      (pd (deltaJ t₀ δ) d₂ (pd (deltaJ t₀ δ) d₃ (sideD (radiusSource Λ X))))
      (deltaJ t₀ δ) := by
    intro q hq
    change pd (deltaJ t₀ δ) d₂ (pd (deltaJ t₀ δ) d₃
      (fun q : ℝ × ℝ => q.1 + sideD (radiusSource Λ X) q)) q = _
    rw [pd_congr d₂ e1 hq, pd_congr d₂ (fun z hz => by rw [e2 hz]) hq]
    have hadd := pd_add hu (differentiableOn_const (if d₃ then (1 : ℝ) else 0))
      ((pd_contDiffOn hu hD d₃).differentiableOn two_ne_zero) d₂ hq
    rw [hadd]
    have hz : pd (deltaJ t₀ δ) d₂ (fun _ => if d₃ then (1 : ℝ) else 0) q = 0 := by
      cases d₂ <;> cases d₃ <;> simp [pd, partialU, partialV]
    dsimp only
    rw [hz, zero_add]
  rw [pd_congr d₁ e3 hp]
  change |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂
    (pd (deltaJ t₀ δ) d₃ (sideD (radiusSource Λ X)))) p| ≤ _ at hb
  have hL := abs_nonneg Λ
  have hqL : p.1 * (4 * |Λ|) ≤ δ / 2 * (4 * |Λ|) :=
    mul_le_mul_of_nonneg_right hp.2.1 (by positivity)
  have hδL := mul_le_mul_of_nonneg_left hd hL
  nlinarith [sq_nonneg (fC2Norm t₀ δ F)]

end CriticalCollapse.GtCt14
