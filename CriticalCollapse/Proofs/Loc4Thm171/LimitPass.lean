module

public import CriticalCollapse.Proofs.Loc4Thm171.Compactness
public import CriticalCollapse.Proofs.Loc4Thm171.JetBounds

@[expose] public section
namespace CriticalCollapse.Loc4Thm171
open Set Filter Topology Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4Inv163 Loc4D3
open _root_.CriticalCollapse.Inv Flat

/-- Graph node LOC4-THM#limit-regularity: a uniform
value limit of a uniformly bounded C^(n+1) sequence is C^n, with a subsequence
converging in all within-domain jets through order n. -/
theorem loc4Thm_fieldLimit {D : Set (ℝ × ℝ)} (hc : IsCompact D) (hv : Convex ℝ D)
    (hu : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D)) {n : ℕ}
    {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hfs : ∀ k, ContDiffOn ℝ (n + 1 : ℕ) (fs k) D)
    (hb : ∀ k, ∀ i ≤ n + 1, fieldOrderNorm i D (fs k) ≤ C)
    (hl : TendstoUniformlyOn fs f atTop D) :
    ContDiffOn ℝ n f D ∧ ∃ α : ℕ → ℕ, StrictMono α ∧
      UniformJetLimit n D (fun k => fs (α k)) f := by
  obtain ⟨α, g, hα, hg, hlg⟩ := loc4Thm_compactJets hc hv hu hcl hC n fs hfs
    (fun k => jetDist_of_orderBounds hc hu hC (hfs k) (hb k))
  have he : EqOn g f D := by
    intro p hp
    exact tendsto_nhds_unique (hlg.tendsto.tendsto_at hp)
      ((hl.tendsto_at hp).comp hα.tendsto_atTop)
  exact ⟨hg.congr he.symm, α, hα, hlg.congr he⟩

/-- Graph node LOC4-THM#limit-regularity: the
finite diagonal extraction gives one common subsequence for all three fields. -/
theorem loc4Thm_tripleLimitJets {D : Set (ℝ × ℝ)} (hc : IsCompact D) (hv : Convex ℝ D)
    (hu : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D)) {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {Xs : ℕ → Triple} {X : Triple}
    (hr : ∀ k, ContDiffOn ℝ (m + 1 + 1 : ℕ) (Xs k).1 D)
    (hw : ∀ k, ContDiffOn ℝ (m + 1 : ℕ) (Xs k).2.1 D)
    (hf : ∀ k, ContDiffOn ℝ (m + 1 : ℕ) (Xs k).2.2 D)
    (br : ∀ k i, i ≤ m + 1 + 1 → fieldOrderNorm i D (Xs k).1 ≤ C)
    (bw : ∀ k i, i ≤ m + 1 → fieldOrderNorm i D (Xs k).2.1 ≤ C)
    (bf : ∀ k i, i ≤ m + 1 → fieldOrderNorm i D (Xs k).2.2 ≤ C)
    (hlr0 : TendstoUniformlyOn (fun k => (Xs k).1) X.1 atTop D)
    (hlw0 : TendstoUniformlyOn (fun k => (Xs k).2.1) X.2.1 atTop D)
    (hlf0 : TendstoUniformlyOn (fun k => (Xs k).2.2) X.2.2 atTop D) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ContDiffOn ℝ (m + 1 : ℕ) X.1 D ∧ ContDiffOn ℝ m X.2.1 D ∧ ContDiffOn ℝ m X.2.2 D ∧
      UniformJetLimit (m + 1) D (fun k => (Xs (σ k)).1) X.1 ∧
      UniformJetLimit m D (fun k => (Xs (σ k)).2.1) X.2.1 ∧
      UniformJetLimit m D (fun k => (Xs (σ k)).2.2) X.2.2 := by
  obtain ⟨hrX, α, hα, hlr⟩ := loc4Thm_fieldLimit hc hv hu hcl hC hr br hlr0
  obtain ⟨hwX, β, hβ, hlw⟩ := loc4Thm_fieldLimit hc hv hu hcl hC
    (fun k => hw (α k)) (fun k => bw (α k))
    (uniformJetLimit_subseq hα (n := 0) hlw0)
  obtain ⟨hfX, γ, hγ, hlf⟩ := loc4Thm_fieldLimit hc hv hu hcl hC
    (fun k => hf (α (β k))) (fun k => bf (α (β k)))
    (uniformJetLimit_subseq hβ (uniformJetLimit_subseq hα (n := 0) hlf0))
  exact ⟨fun k => α (β (γ k)), hα.comp (hβ.comp hγ), hrX, hwX, hfX,
    uniformJetLimit_subseq hγ (uniformJetLimit_subseq hβ hlr), uniformJetLimit_subseq hγ hlw, hlf⟩

/-- Graph node LOC4-THM#limit-regularity: the
high-order ball gives the uniform lower norm bound L_j at each available order. -/
theorem loc4Thm_lowerBound {K j : ℕ} (hj : 2 ≤ j) (hjK : j ≤ K)
    {Λ t₀ δ : ℝ} {F : ℝ → ℝ} {κ : ℕ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hF : ContDiffOn ℝ K F (Icc t₀ (t₀ + δ)))
    (hκ : ∀ i, 2 ≤ i → i ≤ K → max 1 (flatIntervalCmNorm t₀ δ i F).toReal ≤ κ i)
    (hδK : δ ≤ deltaUpTo delta14 Λ κ K) (hX : X ∈ highOrderBall Λ t₀ δ κ F K) :
    lowerTripleNorm j (deltaJ t₀ δ) X ≤ LSeq Λ κ j := by
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) := hF.of_le (by exact_mod_cast (by omega : 2 ≤ K))
  have hk2 : fC2Norm t₀ δ F ≤ κ 2 := (le_max_right _ _).trans (hκ 2 le_rfl (by omega))
  have hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ bigM Λ κ := by
    have := fC2Norm_nonneg t₀ δ F
    unfold bigM
    nlinarith
  have hd2 := hδK.trans (deltaUpTo_le delta14 Λ κ K).1
  have hd : δ ≤ min 1 (Real.sqrt (2 * bigM Λ κ))⁻¹ := by
    apply le_min (hd2.trans (min_le_left _ _))
    have ht := hd2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [rpow_neg_half_eq (by unfold bigM; positivity)] at ht
  have hlow := lowOrder_of_ball hδ hΛ hF2 hM hd hX.1
  have hL := L2_le_LSeq Λ κ j
  apply lowerNorm_le hδ
    (hX.2.1.of_le (by exact_mod_cast (by omega : j + 1 ≤ K + 1)))
    (hX.2.2.1.of_le (by exact_mod_cast hjK)) (hX.2.2.2.1.of_le (by exact_mod_cast hjK))
    (by linarith [(loc4Inv_LSeq_bounds Λ κ).2 j])
    (fun i hi => (hlow.1 i hi).trans hL)
    (fun i hi => (hlow.2.1 i hi).trans hL)
    (fun i hi => (hlow.2.2 i hi).trans hL)
  intro i hi hij
  exact (hX.2.2.2.2 i hi (hij.trans hjK)).trans
    ((MSeq_le_LSeq Λ κ hi).trans ((loc4Inv_LSeq_bounds Λ κ).1 hij))

/-- Graph node LOC4-THM#limit-regularity: the
regularity, uniform seminorm bounds, total C^m bound and top-derivative
Lipschitz conclusions for a low-order limit of the source high-order iterates. -/
theorem loc4Thm_limitBounds {m : ℕ} (hm : 2 ≤ m) {Λ t₀ δ : ℝ} {F : ℝ → ℝ} {κ : ℕ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hF : ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)))
    (hκ : ∀ j, 2 ≤ j → j ≤ m + 1 → max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j)
    (hδm : δ ≤ deltaM delta14 Λ κ m) {Xs : ℕ → Triple} {X : Triple}
    (hXs : ∀ n, Xs n ∈ highOrderBall Λ t₀ δ κ F (m + 1))
    (hlow : TripleJetLimit (deltaJ t₀ δ) Xs X) :
    ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ) ∧
    (∀ j, 3 ≤ j → j ≤ m → topTripleNorm j (deltaJ t₀ δ) X ≤ MSeq Λ κ j) ∧
    fieldCkNorm (m + 1) (deltaJ t₀ δ) X.1 + fieldCkNorm m (deltaJ t₀ δ) X.2.1 +
      fieldCkNorm m (deltaJ t₀ δ) X.2.2 ≤ 3 * LSeq Λ κ m ∧
    (∀ d : Fin (m + 1) → Fin 2, ∀ x ∈ deltaJ t₀ δ, ∀ y ∈ deltaJ t₀ δ,
      |fieldPartial (m + 1) (deltaJ t₀ δ) X.1 x d - fieldPartial (m + 1) (deltaJ t₀ δ) X.1 y d| ≤
        Real.sqrt 2 * MSeq Λ κ (m + 1) * ZClass.zDist x y) ∧
    (∀ d : Fin m → Fin 2, ∀ x ∈ deltaJ t₀ δ, ∀ y ∈ deltaJ t₀ δ,
      |fieldPartial m (deltaJ t₀ δ) X.2.1 x d - fieldPartial m (deltaJ t₀ δ) X.2.1 y d| ≤
        Real.sqrt 2 * MSeq Λ κ (m + 1) * ZClass.zDist x y) ∧
    (∀ d : Fin m → Fin 2, ∀ x ∈ deltaJ t₀ δ, ∀ y ∈ deltaJ t₀ δ,
      |fieldPartial m (deltaJ t₀ δ) X.2.2 x d - fieldPartial m (deltaJ t₀ δ) X.2.2 y d| ≤
        Real.sqrt 2 * MSeq Λ κ (m + 1) * ZClass.zDist x y) := by
  let D := deltaJ t₀ δ
  have hc := isCompact_deltaJ t₀ δ
  have hv := convex_deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hcl := subset_closure_interior_deltaJ t₀ hδ
  have hL0 : 0 ≤ LSeq Λ κ (m + 1) := by linarith [(loc4Inv_LSeq_bounds Λ κ).2 (m + 1)]
  have hbounds : ∀ k j, 2 ≤ j → j ≤ m + 1 →
      1 ≤ LSeq Λ κ j ∧ fieldCkNorm (j + 1) D (Xs k).1 ≤ LSeq Λ κ j ∧
        fieldCkNorm j D (Xs k).2.1 ≤ LSeq Λ κ j ∧ fieldCkNorm j D (Xs k).2.2 ≤ LSeq Λ κ j := by
    intro k j hj hjm
    exact lowerTripleNorm_le_iff.mp (loc4Thm_lowerBound hj hjm hΛ hδ hF hκ hδm (hXs k))
  have hr : ∀ k, ContDiffOn ℝ (m + 1 + 1 : ℕ) (Xs k).1 D := fun k => (hXs k).2.1
  have hw : ∀ k, ContDiffOn ℝ (m + 1 : ℕ) (Xs k).2.1 D := fun k => (hXs k).2.2.1
  have hf : ∀ k, ContDiffOn ℝ (m + 1 : ℕ) (Xs k).2.2 D := fun k => (hXs k).2.2.2.1
  have br : ∀ k i, i ≤ m + 1 + 1 → fieldOrderNorm i D (Xs k).1 ≤ LSeq Λ κ (m + 1) :=
    fun k i hi => (orderNorm_le_ckNorm hc hu (hr k) hi).trans (hbounds k (m + 1) (by omega) le_rfl).2.1
  have bw : ∀ k i, i ≤ m + 1 → fieldOrderNorm i D (Xs k).2.1 ≤ LSeq Λ κ (m + 1) :=
    fun k i hi => (orderNorm_le_ckNorm hc hu (hw k) hi).trans (hbounds k (m + 1) (by omega) le_rfl).2.2.1
  have bf : ∀ k i, i ≤ m + 1 → fieldOrderNorm i D (Xs k).2.2 ≤ LSeq Λ κ (m + 1) :=
    fun k i hi => (orderNorm_le_ckNorm hc hu (hf k) hi).trans (hbounds k (m + 1) (by omega) le_rfl).2.2.2
  obtain ⟨σ, _, hrX, hwX, hfX, hrl, hwl, hfl⟩ := loc4Thm_tripleLimitJets hc hv hu hcl hL0
    hr hw hf br bw bf hlow.1.tendsto hlow.2.1.tendsto hlow.2.2.tendsto
  have hckr : fieldCkNorm (m + 1) D X.1 ≤ LSeq Λ κ m := by
    apply ckNorm_le hc hu hrX (by linarith [(loc4Inv_LSeq_bounds Λ κ).2 m])
    intro i hi
    exact orderNorm_le_of_uniformJetLimit hc hu (by linarith [(loc4Inv_LSeq_bounds Λ κ).2 m])
      (fun k => (hr (σ k)).of_le (by exact_mod_cast (by omega : i ≤ m + 1 + 1)))
      (hrX.of_le (by exact_mod_cast hi)) (uniformJetLimit_mono hi hrl)
      (fun k => (orderNorm_le_ckNorm hc hu ((hr (σ k)).of_le (by exact_mod_cast Nat.le_succ (m + 1))) hi).trans
        (hbounds (σ k) m hm (by omega)).2.1)
  have hckw : fieldCkNorm m D X.2.1 ≤ LSeq Λ κ m := by
    apply ckNorm_le hc hu hwX (by linarith [(loc4Inv_LSeq_bounds Λ κ).2 m])
    intro i hi
    exact orderNorm_le_of_uniformJetLimit hc hu (by linarith [(loc4Inv_LSeq_bounds Λ κ).2 m])
      (fun k => (hw (σ k)).of_le (by exact_mod_cast (by omega : i ≤ m + 1)))
      (hwX.of_le (by exact_mod_cast hi)) (uniformJetLimit_mono hi hwl)
      (fun k => (orderNorm_le_ckNorm hc hu ((hw (σ k)).of_le (by exact_mod_cast Nat.le_succ m)) hi).trans
        (hbounds (σ k) m hm (by omega)).2.2.1)
  have hckf : fieldCkNorm m D X.2.2 ≤ LSeq Λ κ m := by
    apply ckNorm_le hc hu hfX (by linarith [(loc4Inv_LSeq_bounds Λ κ).2 m])
    intro i hi
    exact orderNorm_le_of_uniformJetLimit hc hu (by linarith [(loc4Inv_LSeq_bounds Λ κ).2 m])
      (fun k => (hf (σ k)).of_le (by exact_mod_cast (by omega : i ≤ m + 1)))
      (hfX.of_le (by exact_mod_cast hi)) (uniformJetLimit_mono hi hfl)
      (fun k => (orderNorm_le_ckNorm hc hu ((hf (σ k)).of_le (by exact_mod_cast Nat.le_succ m)) hi).trans
        (hbounds (σ k) m hm (by omega)).2.2.2)
  refine ⟨hrX, hwX, hfX, ?_, by linarith, ?_, ?_, ?_⟩
  · intro j hj hjm
    have tr := orderNorm_tendsto hc hu
      (fun k => (hr (σ k)).of_le (by exact_mod_cast (by omega : j + 1 ≤ m + 1 + 1)))
      (hrX.of_le (by exact_mod_cast (by omega : j + 1 ≤ m + 1)))
      (uniformJetLimit_mono (by omega : j + 1 ≤ m + 1) hrl)
    have tw := orderNorm_tendsto hc hu
      (fun k => (hw (σ k)).of_le (by exact_mod_cast (by omega : j ≤ m + 1)))
      (hwX.of_le (by exact_mod_cast hjm)) (uniformJetLimit_mono hjm hwl)
    have tf := orderNorm_tendsto hc hu
      (fun k => (hf (σ k)).of_le (by exact_mod_cast (by omega : j ≤ m + 1)))
      (hfX.of_le (by exact_mod_cast hjm)) (uniformJetLimit_mono hjm hfl)
    exact le_of_tendsto ((tr.add tw).add tf) (Eventually.of_forall fun k => (hXs (σ k)).2.2.2.2 j hj (by omega))
  · intro d x hx y hy
    have tx := uniformJetLimit_fieldPartial hu
      (fun k => (hr (σ k)).of_le (by exact_mod_cast Nat.le_succ (m + 1))) hrX hrl x hx d
    have ty := uniformJetLimit_fieldPartial hu
      (fun k => (hr (σ k)).of_le (by exact_mod_cast Nat.le_succ (m + 1))) hrX hrl y hy d
    apply le_of_tendsto (tx.sub ty).abs (Eventually.of_forall fun k => ?_)
    apply fieldPartial_lipschitz hc hv hu (hr (σ k)) _ d x hx y hy
    have ht := (hXs (σ k)).2.2.2.2 (m + 1) (by omega) le_rfl
    unfold topTripleNorm at ht
    linarith [fieldOrderNorm_nonneg (m + 1) D (Xs (σ k)).2.1,
      fieldOrderNorm_nonneg (m + 1) D (Xs (σ k)).2.2]
  · intro d x hx y hy
    have tx := uniformJetLimit_fieldPartial hu
      (fun k => (hw (σ k)).of_le (by exact_mod_cast Nat.le_succ m)) hwX hwl x hx d
    have ty := uniformJetLimit_fieldPartial hu
      (fun k => (hw (σ k)).of_le (by exact_mod_cast Nat.le_succ m)) hwX hwl y hy d
    apply le_of_tendsto (tx.sub ty).abs (Eventually.of_forall fun k => ?_)
    apply fieldPartial_lipschitz hc hv hu (hw (σ k)) _ d x hx y hy
    have ht := (hXs (σ k)).2.2.2.2 (m + 1) (by omega) le_rfl
    unfold topTripleNorm at ht
    linarith [fieldOrderNorm_nonneg (m + 1 + 1) D (Xs (σ k)).1,
      fieldOrderNorm_nonneg (m + 1) D (Xs (σ k)).2.2]
  · intro d x hx y hy
    have tx := uniformJetLimit_fieldPartial hu
      (fun k => (hf (σ k)).of_le (by exact_mod_cast Nat.le_succ m)) hfX hfl x hx d
    have ty := uniformJetLimit_fieldPartial hu
      (fun k => (hf (σ k)).of_le (by exact_mod_cast Nat.le_succ m)) hfX hfl y hy d
    apply le_of_tendsto (tx.sub ty).abs (Eventually.of_forall fun k => ?_)
    apply fieldPartial_lipschitz hc hv hu (hf (σ k)) _ d x hx y hy
    have ht := (hXs (σ k)).2.2.2.2 (m + 1) (by omega) le_rfl
    unfold topTripleNorm at ht
    linarith [fieldOrderNorm_nonneg (m + 1 + 1) D (Xs (σ k)).1,
      fieldOrderNorm_nonneg (m + 1) D (Xs (σ k)).2.1]

end CriticalCollapse.Loc4Thm171
