module

public import CriticalCollapse.Proofs.ReadyD179.Lapse5

/-!
# C3X-H2, lapse component
-/

@[expose] public section
namespace CriticalCollapse.ReadyD179
open Set ZClass DsS3 Abel Loc4 Loc4b GtCt14 SmallSet2.Unique Flat

/-- Graph node C3X-H2 (step 4, `ω` row), lapse component: for
`Λ < 0`, `α ∈ (1/2,1)`, `0 < δ ≤ δ_{H2}`, `F ∈ C²(J)`, `X ∈ 𝔅(𝐌)` (`𝐌 = 4(1+|Λ|+κ₂²)`,
`κ₂ = max(1,‖F‖_{C²})`) with `Z₂(X) < ∞`:
`⟨ω_{Φ(X)}⟩₂ ≤ δ^{1-β}(72L₂³ + 54𝔩₂²(𝔩₂ + 3Z₂(X)))`. -/
theorem c3xH2_lapse {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1 / 2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hδ : δ ≤ deltaH2 Λ α (kappa2 t₀ δ F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hZ : zTwo α (deltaJ t₀ δ) X ≠ ⊤) :
    zTop 2 α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X).2.1 ≤
      ENNReal.ofReal (δ ^ (1 - (α - 1 / 2)) *
        (72 * bigL2 Λ (kappa2 t₀ δ F) ^ 3 + 54 * smallL2 Λ (kappa2 t₀ δ F) ^ 2 *
          (smallL2 Λ (kappa2 t₀ δ F) + 3 * (zTwo α (deltaJ t₀ δ) X).toReal))) := by
  set κ := kappa2 t₀ δ F with hκ
  set D := deltaJ t₀ δ with hD
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hκ2 : fC2Norm t₀ δ F ≤ κ := le_max_right _ _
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
    (κ := κ) (Z := Z) hα hα1 hδ0 hδ1' hκ hX (hs 1 (by norm_num)) (hs 2 le_rfl) hB.1 hB.2.1 hE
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

end CriticalCollapse.ReadyD179
