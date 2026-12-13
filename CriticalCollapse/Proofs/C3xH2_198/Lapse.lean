module

public import CriticalCollapse.Proofs.Znorm186.All
public import CriticalCollapse.Proofs.ReadyD179.Lapse6

@[expose] public section
namespace CriticalCollapse.C3xH2_198
open Set ZClass DsS3 Abel Loc4 Loc4b GtCt14 SmallSet2.Unique Flat
open ReadyD179
open CriticalCollapse.Znorm186 hiding c3xH2_radiusFactors c3xH2_radius c3xH2_scalarFactors
  c3xH2_scalar_regular c3xH2_scalar c3xH2_oneStep c3xH2_phiInvariant c3xH2_start
  c3xH2_exists_bounded c3xH2_solutionBound c3xH2_sourceNorm c3xH2_classes
open scoped ENNReal

/-- for `∂_tH_ω`: under the ball table, `‖∂_tH_ω‖_𝒵 ≤ 6𝔩₂²(𝔩₂ + 3Z)` where
`Z ≥ ⟨φ⟩₂`, and `|∂_ρH_ω|, |∂_tH_ω| ≤ 24L₂³` pointwise. -/
theorem lapse_factorBounds {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple} {κ Z : ℝ}
    (hα : 1 / 2 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ1 : 1 ≤ κ)
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ κ))
    (hs1 : (flatIntervalOrderSemi t₀ δ 1 F).toReal ≤ κ)
    (hs2 : (flatIntervalOrderSemi t₀ δ 2 F).toReal ≤ κ)
    (hlap : ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
        |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.1) p| ≤ bigM2 Λ κ)
    (hlap1 : ∀ p ∈ deltaJ t₀ δ, ∀ d : Bool, |pd (deltaJ t₀ δ) d X.2.1 p| ≤ p.1 * bigM2 Λ κ)
    (hexp : ∀ p ∈ deltaJ t₀ δ, Real.exp (X.2.1 p) < 2)
    (hp1 : ∀ p ∈ deltaJ t₀ δ, ∀ d : Bool,
        |pd (deltaJ t₀ δ) d X.2.2 p| ≤ (flatIntervalOrderSemi t₀ δ 1 F).toReal + 1)
    (hp2 : ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
        |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.2) p| ≤
          (flatIntervalOrderSemi t₀ δ 2 F).toReal + 1)
    (hZ : zTop 2 α (deltaJ t₀ δ) X.2.2 ≤ ENNReal.ofReal Z) (hZ0 : 0 ≤ Z) :
    zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) (lapseSource Λ t₀ δ X)) ≤
      ENNReal.ofReal (6 * smallL2 Λ κ ^ 2 * (smallL2 Λ κ + 3 * Z)) := by
  set D := deltaJ t₀ δ with hD
  set M := bigM2 Λ κ with hM
  set l := smallL2 Λ κ with hl
  obtain ⟨hM8, hkM, hΛM, hlM, hΛl, hl1⟩ := l_facts' (Λ := Λ) hκ1 hM hl
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ0
  obtain ⟨⟨-, hω, hφ⟩, -, -⟩ := hX
  have hω1 : ContDiffOn ℝ 1 X.2.1 D := hω.of_le (by norm_num)
  have hφa : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hu hφ
  have hφb : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD (e := (1, 0)) hu hφ
  have hωt : ContDiffOn ℝ 1 (partialV D X.2.1) D := contDiffOn_dirD hu hω
  have hEc : ContDiffOn ℝ 1 (fun q => Real.exp (X.2.1 q)) D := hω1.exp
  have hρ : ∀ p ∈ D, 0 ≤ p.1 ∧ p.1 ≤ 1 / 2 := fun p hp => ⟨hp.1, by linarith [hp.2.1]⟩
  -- the pd-bounds in partial form
  have pa : ∀ p ∈ D, |partialV D X.2.2 p| ≤ κ + 1 := fun p hp => by
    simpa [pd] using (hp1 p hp false).trans (by linarith)
  have pb : ∀ p ∈ D, |partialU D X.2.2 p| ≤ κ + 1 := fun p hp => by
    simpa [pd] using (hp1 p hp true).trans (by linarith)
  have pab : ∀ p ∈ D, ∀ d₁ d₂ : Bool, |pd D d₁ (pd D d₂ X.2.2) p| ≤ κ + 1 :=
    fun p hp d₁ d₂ => (hp2 p hp d₁ d₂).trans (by linarith)
  -- factor norms
  have nA : zNorm α D (partialV D X.2.2) ≤ ENNReal.ofReal l := by
    refine (zNorm_le_of_bounds_J (t₀ := t₀) (a := κ + 1) (b := κ + 1) hδ0 hδ1 hα hα1 hφa pa
      (fun p hp => ⟨by simpa [pd] using pab p hp true false,
        by simpa [pd] using pab p hp false false⟩)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have nB : zNorm α D (partialU D X.2.2) ≤ ENNReal.ofReal l := by
    refine (zNorm_le_of_bounds_J (t₀ := t₀) (a := κ + 1) (b := κ + 1) hδ0 hδ1 hα hα1 hφb pb
      (fun p hp => ⟨by simpa [pd] using pab p hp true true,
        by simpa [pd] using pab p hp false true⟩)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have nE : zNorm α D (fun q => Real.exp (X.2.1 q)) ≤ ENNReal.ofReal l := by
    have hEp : ∀ p ∈ D, partialU D (fun q => Real.exp (X.2.1 q)) p =
          Real.exp (X.2.1 p) * partialU D X.2.1 p ∧
        partialV D (fun q => Real.exp (X.2.1 q)) p =
          Real.exp (X.2.1 p) * partialV D X.2.1 p := fun p hp =>
      partial_exp (hu p hp) (hω1.differentiableOn (by norm_num) p hp)
    refine (zNorm_le_of_bounds_J (t₀ := t₀) (a := 2) (b := M) hδ0 hδ1 hα hα1 hEc
      (fun p hp => by
        rw [abs_of_pos (Real.exp_pos _)]; exact (hexp p hp).le)
      (fun p hp => ?_)).trans (ENNReal.ofReal_le_ofReal (by linarith))
    have h1 := hlap1 p hp true
    have h2 := hlap1 p hp false
    simp only [pd, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    have he := hexp p hp
    have he0 := Real.exp_pos (X.2.1 p)
    have hr := hρ p hp
    have hM0 : 0 ≤ M := by linarith
    constructor
    · rw [(hEp p hp).1, abs_mul, abs_of_pos he0]
      calc _ ≤ 2 * (p.1 * M) := mul_le_mul he.le h1 (abs_nonneg _) (by norm_num)
        _ ≤ M := by nlinarith [hr.2, hr.1]
    · rw [(hEp p hp).2, abs_mul, abs_of_pos he0]
      calc _ ≤ 2 * (p.1 * M) := mul_le_mul he.le h2 (abs_nonneg _) (by norm_num)
        _ ≤ M := by nlinarith [hr.2, hr.1]
  have nW : zNorm α D (partialV D X.2.1) ≤ ENNReal.ofReal l := by
    refine (zNorm_le_of_bounds_J (t₀ := t₀) (a := M) (b := M) hδ0 hδ1 hα hα1 hωt
      (fun p hp => ?_) (fun p hp => ⟨by simpa [pd] using hlap p hp true false,
        by simpa [pd] using hlap p hp false false⟩)).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
    have h2 := hlap1 p hp false
    simp only [pd, Bool.false_eq_true, ite_false] at h2
    have hr := hρ p hp
    refine h2.trans ?_
    nlinarith [hr.2, hr.1]
  -- top factors
  have nAt : zNorm α D (partialV D (partialV D X.2.2)) ≤ ENNReal.ofReal (l + Z) := by
    refine (zNorm_le_of_sup (a := κ + 1) (fun p hp => by
        simpa [pd] using pab p hp false false)).trans ?_
    rw [ENNReal.ofReal_add (by linarith) hZ0]
    exact add_le_add (ENNReal.ofReal_le_ofReal (by linarith))
      ((zSemi_vv_le_zTop _).trans hZ)
  have nBt : zNorm α D (partialV D (partialU D X.2.2)) ≤ ENNReal.ofReal (l + Z) := by
    refine (zNorm_le_of_sup (a := κ + 1) (fun p hp => by
        simpa [pd] using pab p hp false true)).trans ?_
    rw [ENNReal.ofReal_add (by linarith) hZ0]
    exact add_le_add (ENNReal.ofReal_le_ofReal (by linarith))
      ((zSemi_uv_le_zTop _).trans hZ)
  -- the formula
  have hform := lapse_partials (Λ := Λ) hδ0 hω hφ
  have hEq : EqOn (partialV D (lapseSource Λ t₀ δ X))
      (fun p => (2 * partialV D X.2.2 p * partialV D (partialV D X.2.2) p +
        (-2) * partialU D X.2.2 p * partialV D (partialU D X.2.2) p) +
        (2 * |Λ|) * Real.exp (X.2.1 p) * partialV D X.2.1 p) D := by
    intro p hp
    rw [(hform p hp).2]; ring
  rw [zNorm_congr hEq]
  have h1 := zNorm_mul3_le_real (α := α) (Ω := D) 2 l (l + Z) _ _ (by linarith) nA nAt
  have h2 := zNorm_mul3_le_real (α := α) (Ω := D) (-2) l (l + Z) _ _ (by linarith) nB nBt
  have h3 := zNorm_mul3_le_real (α := α) (Ω := D) (2 * |Λ|) l l _ _ (by linarith) nE nW
  refine (zNorm_add_le α D _ _).trans ?_
  refine (add_le_add (zNorm_add_le α D _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have habs : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  have habs2 : |(-2 : ℝ)| = 2 := by norm_num
  have habs3 : abs (2 * |Λ|) = 2 * |Λ| := abs_of_nonneg (by positivity)
  rw [habs, habs2, habs3]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ l) (by linarith : (0:ℝ) ≤ l)) hZ0,
    mul_nonneg (by linarith : (0:ℝ) ≤ l) hZ0, abs_nonneg Λ,
    mul_nonneg (abs_nonneg Λ) (mul_nonneg (by linarith : (0:ℝ) ≤ l) (by linarith : (0:ℝ) ≤ l))]

/-- Graph node C3X-H2 (step 4, `ω` row), lapse component: for
`Λ < 0`, `α ∈ (1/2,1)`, `0 < δ ≤ δ_{H2}`, `F ∈ C²(J)`, `X ∈ 𝔅(𝐌)` (`𝐌 = 4(1+|Λ|+κ₂²)`,
`κ₂ = max(1,‖F‖_{C²})`) with `Z₂(X) < ∞`:
`⟨ω_{Φ(X)}⟩₂ ≤ δ^{1-β}(72L₂³ + 54𝔩₂²(𝔩₂ + 3Z₂(X)))`. -/
theorem c3xH2_lapse {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple} {κ : ℝ}
    (hΛ : Λ < 0) (hα : 1 / 2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hκ1 : 1 ≤ κ) (hκ2 : fC2Norm t₀ δ F ≤ κ) (hδ : δ ≤ deltaH2 Λ α κ)
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ κ))
    (hZ : zTwo α (deltaJ t₀ δ) X ≠ ⊤) :
    zTop 2 α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X).2.1 ≤
      ENNReal.ofReal (δ ^ (1 - (α - 1 / 2)) *
        (72 * bigL2 Λ κ ^ 3 + 54 * smallL2 Λ κ ^ 2 *
          (smallL2 Λ κ + 3 * (zTwo α (deltaJ t₀ δ) X).toReal))) := by
  set D := deltaJ t₀ δ with hD
  have hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ bigM2 Λ κ := by
    have h0 := fC2Norm_nonneg t₀ δ F
    unfold bigM2
    have : fC2Norm t₀ δ F ^ 2 ≤ κ ^ 2 := by gcongr
    linarith
  have hδ1' : δ ≤ 1 := hδ.trans (min_le_left _ _)
  have hδ1 : δ ≤ min 1 (Real.sqrt (2 * bigM2 Λ κ))⁻¹ := by
    unfold deltaH2 at hδ
    exact le_min hδ1' (hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))))
  obtain ⟨-, hB, hC, -, hE, -, hΛM, -⟩ := Loc4Ball156.loc4Ball hΛ hF hM hδ1 hX
  have hs : ∀ j, j ≤ 2 → (flatIntervalOrderSemi t₀ δ j F).toReal ≤ κ := fun j hj =>
    (Loc4Ball156.semi_toReal_le_fC2Norm hδ0 hF hj).trans hκ2
  have hp1 : ∀ p ∈ D, ∀ d : Bool, |pd D d X.2.2 p| ≤ κ + 1 := fun p hp d =>
    (hC.2.1 p hp d).trans (by linarith [hs 1 (by norm_num)])
  have hp2 : ∀ p ∈ D, ∀ d₁ d₂ : Bool, |pd D d₁ (pd D d₂ X.2.2) p| ≤ κ + 1 := fun p hp d₁ d₂ =>
    (hC.2.2 p hp d₁ d₂).trans (by linarith [hs 2 le_rfl])
  set Z := (zTwo α D X).toReal with hZdef
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hzφ : zTop 2 α D X.2.2 ≤ ENNReal.ofReal Z := by
    rw [hZdef, ENNReal.ofReal_toReal hZ]
    exact le_add_self
  have hnorm := lapse_factorBounds (Λ := Λ) (α := α) (t₀ := t₀) (δ := δ) (F := F) (X := X)
    (κ := κ) (Z := Z) hα hα1 hδ0 hδ1' hκ1 hX (hs 1 (by norm_num)) (hs 2 le_rfl) hB.1 hB.2.1 hE
    hC.2.1 hC.2.2 hzφ hZ0
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ0
  obtain ⟨⟨-, hω, hφ⟩, -, -⟩ := hX
  have hφa : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hu hφ
  have hφb : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD (e := (1, 0)) hu hφ
  have hω1 : ContDiffOn ℝ 1 X.2.1 D := hω.of_le (by norm_num)
  have hH : ContDiffOn ℝ 1 (lapseSource Λ t₀ δ X) D :=
    ((hφa.pow 2).sub (hφb.pow 2)).add (contDiffOn_const.mul hω1.exp)
  have hHc : ContinuousOn (partialV D (lapseSource Λ t₀ δ X)) D :=
    (contDiffOn_dirD hu hH : ContDiffOn ℝ 0 (partialV D (lapseSource Λ t₀ δ X)) D).continuousOn
  have hfinN : zNorm α D (partialV D (lapseSource Λ t₀ δ X)) < ⊤ :=
    lt_of_le_of_lt hnorm ENNReal.ofReal_lt_top
  have hfinS : zSemi α D (partialV D (lapseSource Λ t₀ δ X)) < ⊤ :=
    lt_of_le_of_lt le_add_self hfinN
  have hzH := lapse_zSemi_le (Λ := Λ) (α := α) (t₀ := t₀) (δ := δ) (κ := κ) (X := X) hα hα1
    hδ0 hδ1' hκ1 hω hφ hB.2.1 hE hΛM hp2 hp1
  have hw := wSecond_zSemi (t₀ := t₀) hδ0 hδ1' hα hα1 hH hfinS
  dsimp only at hw
  obtain ⟨w1, w2, w3⟩ := hw
  have hDS := (c3xDS hδ0 hδ1' hα hα1 false false hHc hfinS).2.2.1
  have hDScomm : ∀ p ∈ D, partialV D (partialU D (sideD (lapseSource Λ t₀ δ X))) p =
      partialU D (partialV D (sideD (lapseSource Λ t₀ δ X))) p := by
    intro p hp
    have hreg := (Loc4b.loc4D_regularityAndWave hδ0 (m := 2) le_rfl hH).1
    exact (DoubleNull.partialU_partialV_comm hreg hu hp
      (Loc4b.subset_closure_interior_deltaJ t₀ hδ0 hp)).symm
  have hcore : zTop 2 α D (sideD (lapseSource Λ t₀ δ X)) ≤
      zSemi α D (lapseSource Λ t₀ δ X) +
        ENNReal.ofReal (9 * δ ^ (1 - (α - 1 / 2))) *
          zNorm α D (partialV D (lapseSource Λ t₀ δ X)) := by
    unfold zTop
    refine iSup_le fun w => ?_
    obtain ⟨b₁, b₂, hw'⟩ := word_two w
    rw [hw']
    cases b₁ <;> cases b₂
    · show zSemi α D (partialV D (partialV D (sideD (lapseSource Λ t₀ δ X)))) ≤ _
      exact (w1.trans hDS).trans le_add_self
    · show zSemi α D (partialU D (partialV D (sideD (lapseSource Λ t₀ δ X)))) ≤ _
      exact (w2.trans hDS).trans le_add_self
    · show zSemi α D (partialV D (partialU D (sideD (lapseSource Λ t₀ δ X)))) ≤ _
      rw [C3Ab3Full.zSemi_congr hDScomm]
      exact (w2.trans hDS).trans le_add_self
    · show zSemi α D (partialU D (partialU D (sideD (lapseSource Λ t₀ δ X)))) ≤ _
      exact (w3.trans (add_le_add le_rfl hDS))
  change zTop 2 α D (sideD (lapseSource Λ t₀ δ X)) ≤ _
  have hδe : 0 < δ ^ (1 - (α - 1 / 2)) := Real.rpow_pos_of_pos hδ0 _
  have hL0 : 0 ≤ bigL2 Λ κ := by unfold bigL2 bigM2; have := abs_nonneg Λ; positivity
  have hl0 : 0 ≤ smallL2 Λ κ := (smallL2_pos Λ κ).le
  calc zTop 2 α D (sideD (lapseSource Λ t₀ δ X))
      ≤ zSemi α D (lapseSource Λ t₀ δ X) +
        ENNReal.ofReal (9 * δ ^ (1 - (α - 1 / 2))) *
          zNorm α D (partialV D (lapseSource Λ t₀ δ X)) := hcore
    _ ≤ ENNReal.ofReal (3 * δ ^ (1 - (α - 1 / 2)) * (24 * bigL2 Λ κ ^ 3)) +
        ENNReal.ofReal (9 * δ ^ (1 - (α - 1 / 2))) *
          ENNReal.ofReal (6 * smallL2 Λ κ ^ 2 * (smallL2 Λ κ + 3 * Z)) :=
        add_le_add hzH (by gcongr)
    _ = ENNReal.ofReal (δ ^ (1 - (α - 1 / 2)) *
        (72 * bigL2 Λ κ ^ 3 + 54 * smallL2 Λ κ ^ 2 * (smallL2 Λ κ + 3 * Z))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1; ring

end CriticalCollapse.C3xH2_198
