module

public import CriticalCollapse.Proofs.Loc4Inv163.Main
public import CriticalCollapse.Proofs.GtCt14e.Main

@[expose] public section
namespace CriticalCollapse.Loc4Thm171
open Set Filter Topology Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4Inv163 Flat

/-- Graph node LOC4-THM#contraction: Picard convergence
on the low-order closed ball, with the Cauchy and convergence conclusions exposed.
This is the general analytic iteration lemma used in that proof. -/
theorem loc4Thm_picardConverges {T : Set (ℝ × ℝ)} (hT : IsCompact T) (hconv : Convex ℝ T)
    (hu : UniqueDiffOn ℝ T) (hcl : T ⊆ closure (interior T)) (B : Set Triple)
    (Φ : Triple → Triple)
    (hreg : ∀ X ∈ B, ContDiffOn ℝ 3 X.1 T ∧ ContDiffOn ℝ 2 X.2.1 T ∧ ContDiffOn ℝ 2 X.2.2 T)
    (hclosed : ∀ (Xs : ℕ → Triple) (X : Triple), (∀ k, Xs k ∈ B) →
      ContDiffOn ℝ 3 X.1 T → ContDiffOn ℝ 2 X.2.1 T → ContDiffOn ℝ 2 X.2.2 T →
      TripleJetLimit T Xs X → X ∈ B)
    (hmaps : ∀ X ∈ B, Φ X ∈ B)
    (hcontr : ∀ X ∈ B, ∀ Y ∈ B, ∀ ε, TripleDist T X Y ε → TripleDist T (Φ X) (Φ Y) (ε / 2))
    (X₀ : Triple) (hX₀ : X₀ ∈ B) :
    (UniformJetCauchy 3 T (fun k => (Φ^[k] X₀).1) ∧
      UniformJetCauchy 2 T (fun k => (Φ^[k] X₀).2.1) ∧
      UniformJetCauchy 2 T (fun k => (Φ^[k] X₀).2.2)) ∧
    ∃ X ∈ B, TripleJetLimit T (fun k => Φ^[k] X₀) X ∧
      EqOn X.1 (Φ X).1 T ∧ EqOn X.2.1 (Φ X).2.1 T ∧ EqOn X.2.2 (Φ X).2.2 T := by
  set Xs : ℕ → Triple := fun k => Φ^[k] X₀ with hXs
  have hmem : ∀ k, Xs k ∈ B := by
    intro k
    induction k with
    | zero => exact hX₀
    | succ k ih =>
        simp only [hXs, Function.iterate_succ_apply']
        exact hmaps _ ih
  have hsucc : ∀ k, Xs (k + 1) = Φ (Xs k) := fun k => by
    simp only [hXs, Function.iterate_succ_apply']
  -- the first step has finite distance
  obtain ⟨hr₀, hω₀, hφ₀⟩ := hreg X₀ hX₀
  obtain ⟨hr₁, hω₁, hφ₁⟩ := hreg (Φ X₀) (hmaps X₀ hX₀)
  obtain ⟨a, ha⟩ := exists_jetDist hT hu 3 hr₀ hr₁
  obtain ⟨b, hb⟩ := exists_jetDist hT hu 2 hω₀ hω₁
  obtain ⟨c, hc⟩ := exists_jetDist hT hu 2 hφ₀ hφ₁
  set ε₀ := max 0 (max a (max b c)) with hε₀
  have hε₀0 : 0 ≤ ε₀ := le_max_left _ _
  have hstep0 : TripleDist T (Xs 0) (Xs 1) ε₀ :=
    ⟨ha.mono ((le_max_left _ _).trans (le_max_right _ _)),
      hb.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
      hc.mono (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
  have hstep : ∀ k, TripleDist T (Xs k) (Xs (k + 1)) (ε₀ * (1 / 2) ^ k) := by
    intro k
    induction k with
    | zero => simpa only [pow_zero, mul_one] using hstep0
    | succ k ih =>
        have := hcontr _ (hmem k) _ (hmem (k + 1)) _ ih
        rw [← hsucc k, ← hsucc (k + 1)] at this
        convert this using 1
        ring
  have hgeom : ∀ k m, TripleDist T (Xs k) (Xs (k + m))
      (2 * ε₀ * (1 / 2) ^ k - 2 * ε₀ * (1 / 2) ^ (k + m)) := by
    intro k m
    induction m with
    | zero => simpa using TripleDist.refl (T := T) (X := Xs k) (le_refl (0 : ℝ))
    | succ m ih =>
        have := ih.trans (hstep (k + m))
        rw [← add_assoc]
        convert this using 1
        ring
  have hcauchy : ∀ k m, k ≤ m → TripleDist T (Xs k) (Xs m) (2 * ε₀ * (1 / 2) ^ k) := by
    intro k m hkm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have h0 : 0 ≤ 2 * ε₀ * (1 / 2 : ℝ) ^ (k + j) := by positivity
    exact (hgeom k j).mono (by linarith)
  -- the limit
  have hconvT := hconv
  obtain ⟨r, hr, hrl⟩ := exists_contDiffOn_uniformJetLimit hconvT hu hcl 3 (fun k => (Xs k).1)
    (fun k => (hreg _ (hmem k)).1) (uniformJetCauchy_of_jetDist fun k m hkm => (hcauchy k m hkm).1)
  obtain ⟨w, hw, hwl⟩ := exists_contDiffOn_uniformJetLimit hconvT hu hcl 2 (fun k => (Xs k).2.1)
    (fun k => (hreg _ (hmem k)).2.1)
    (uniformJetCauchy_of_jetDist fun k m hkm => (hcauchy k m hkm).2.1)
  obtain ⟨f, hf, hfl⟩ := exists_contDiffOn_uniformJetLimit hconvT hu hcl 2 (fun k => (Xs k).2.2)
    (fun k => (hreg _ (hmem k)).2.2)
    (uniformJetCauchy_of_jetDist fun k m hkm => (hcauchy k m hkm).2.2)
  set X : Triple := (r, w, f) with hX
  have hXB : X ∈ B := hclosed Xs X hmem hr hw hf ⟨hrl, hwl, hfl⟩
  have hdistX : ∀ k, TripleDist T (Xs k) X (2 * ε₀ * (1 / 2) ^ k) := by
    intro k
    have hev : ∀ᶠ m in atTop, TripleDist T (Xs k) (Xs m) (2 * ε₀ * (1 / 2) ^ k) :=
      eventually_atTop.2 ⟨k, fun m hm => hcauchy k m hm⟩
    exact ⟨JetDist.of_limit hrl (hev.mono fun m hm => hm.1),
      JetDist.of_limit hwl (hev.mono fun m hm => hm.2.1),
      JetDist.of_limit hfl (hev.mono fun m hm => hm.2.2)⟩
  have hfix : ∀ k, TripleDist T (Φ X) X (2 * ε₀ * (1 / 2) ^ k) := by
    intro k
    have h1 := hcontr _ hXB _ (hmem k) _ (hdistX k).symm
    rw [← hsucc k] at h1
    have h2 := h1.trans (hdistX (k + 1))
    convert h2 using 1
    ring
  have hzero : ∀ {g h : ℝ × ℝ → ℝ}, (∀ k : ℕ, ∀ p ∈ T, |g p - h p| ≤ 2 * ε₀ * (1 / 2) ^ k) →
      EqOn g h T := by
    intro g h hk p hp
    have ht : Tendsto (fun k : ℕ => 2 * ε₀ * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (2 * ε₀)
    have hle : |g p - h p| ≤ 0 := ge_of_tendsto ht (Eventually.of_forall fun k => hk k p hp)
    have := abs_nonpos_iff.1 hle
    linarith
  refine ⟨⟨uniformJetCauchy_of_jetDist (fun k m hkm => (hcauchy k m hkm).1),
    uniformJetCauchy_of_jetDist (fun k m hkm => (hcauchy k m hkm).2.1),
    uniformJetCauchy_of_jetDist (fun k m hkm => (hcauchy k m hkm).2.2)⟩,
    X, hXB, ⟨hrl, hwl, hfl⟩, ?_, ?_, ?_⟩
  · exact (hzero fun k => (hfix k).1.zero).symm
  · exact (hzero fun k => (hfix k).2.1.zero).symm
  · exact (hzero fun k => (hfix k).2.2.zero).symm


end CriticalCollapse.Loc4Thm171

namespace CriticalCollapse.Loc4Thm171
open Set Filter Topology Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4Inv163 Flat

/-- Graph node LOC4-THM#contraction: every source
iterate stays in the high-order ball. -/
theorem loc4Thm_iterates_mem {m : ℕ} (hm : 2 ≤ m) {Λ t₀ δ : ℝ} {F : ℝ → ℝ} {κ : ℕ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hF : ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)))
    (hκmono : ∀ i j, 2 ≤ i → i ≤ j → j ≤ m + 1 → κ i ≤ κ j)
    (hκ : ∀ j, 2 ≤ j → j ≤ m + 1 → max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j)
    (hδm : δ ≤ deltaM delta14 Λ κ m) :
    ∀ n, (gtCt14Map Λ t₀ δ F)^[n] (X0 Λ F t₀ δ) ∈
      highOrderBall Λ t₀ δ κ F (m + 1) := by
  obtain ⟨hinv, hstart⟩ := loc4Inv (by omega : 3 ≤ m + 1) hΛ hδ hF hκmono hκ hδm
  intro n
  induction n with
  | zero => exact hstart
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hinv ⟨_, ih, rfl⟩

/-- Graph node LOC4-THM#contraction: convergence
of the actual high-order iterates in the C³×C²×C² topology to the fixed point in B(M).
The exact sum-seminorm contraction clause is handled separately. -/
theorem loc4Thm_convergence {m : ℕ} (hm : 2 ≤ m) {Λ t₀ δ : ℝ} {F : ℝ → ℝ} {κ : ℕ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hF : ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)))
    (hκmono : ∀ i j, 2 ≤ i → i ≤ j → j ≤ m + 1 → κ i ≤ κ j)
    (hκ : ∀ j, 2 ≤ j → j ≤ m + 1 → max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j)
    (hδm : δ ≤ deltaM delta14 Λ κ m) :
    (∀ n, (gtCt14Map Λ t₀ δ F)^[n] (X0 Λ F t₀ δ) ∈
      highOrderBall Λ t₀ δ κ F (m + 1)) ∧
    (UniformJetCauchy 3 (deltaJ t₀ δ) (fun n => ((gtCt14Map Λ t₀ δ F)^[n] (X0 Λ F t₀ δ)).1) ∧
      UniformJetCauchy 2 (deltaJ t₀ δ) (fun n => ((gtCt14Map Λ t₀ δ F)^[n] (X0 Λ F t₀ δ)).2.1) ∧
      UniformJetCauchy 2 (deltaJ t₀ δ) (fun n => ((gtCt14Map Λ t₀ δ F)^[n] (X0 Λ F t₀ δ)).2.2)) ∧
    ∃ X ∈ gtCt14Ball Λ t₀ δ F (bigM Λ κ),
      TripleJetLimit (deltaJ t₀ δ) (fun n => (gtCt14Map Λ t₀ δ F)^[n] (X0 Λ F t₀ δ)) X ∧
      (EqOn X.1 (gtCt14Map Λ t₀ δ F X).1 (deltaJ t₀ δ) ∧
        EqOn X.2.1 (gtCt14Map Λ t₀ δ F X).2.1 (deltaJ t₀ δ) ∧
        EqOn X.2.2 (gtCt14Map Λ t₀ δ F X).2.2 (deltaJ t₀ δ)) := by
  have hmem := loc4Thm_iterates_mem hm hΛ hδ hF hκmono hκ hδm
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) := hF.of_le (by exact_mod_cast (by omega : 2 ≤ m + 1))
  have hk2 : fC2Norm t₀ δ F ≤ κ 2 := (le_max_right _ _).trans (hκ 2 le_rfl (by omega))
  have hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ bigM Λ κ := by
    have := fC2Norm_nonneg t₀ δ F
    unfold bigM
    nlinarith
  have h4 : 4 ≤ bigM Λ κ := by unfold bigM; nlinarith [abs_nonneg Λ, sq_nonneg (κ 2)]
  have h14 : δ ≤ delta14 (bigM Λ κ) :=
    hδm.trans ((deltaUpTo_le delta14 Λ κ (m + 1)).1.trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨_, hdM, hdS, hdC⟩ := delta14_properties h4 h14
  obtain ⟨_, _, _, hmd⟩ := ball_small_parameters (F := F) (Λ := Λ) (t₀ := t₀) hδ hdM hM
  have hp := loc4Thm_picardConverges (isCompact_deltaJ t₀ δ) (convex_deltaJ t₀ δ)
    (uniqueDiffOn_deltaJ t₀ hδ) (subset_closure_interior_deltaJ t₀ hδ)
    (gtCt14Ball Λ t₀ δ F (bigM Λ κ)) (gtCt14Map Λ t₀ δ F) (fun _ h => h.1)
    (fun Xs X hs hr hw hf hl => gtCt14Ball_closed Xs X hs hr hw hf hl)
    (fun X hX => ⟨(gtCt14Map_ballGamma hδ hF2 hmd hX).1,
      (gtCt14Map_ballGamma hδ hF2 hmd hX).2, gtCt14Map_invariant hδ hdM hdS hF2 hM hX⟩)
    (fun X hX Y hY e he => gtCt14Map_contraction hδ hdM hdC hF2 hM hX hY he)
    (X0 Λ F t₀ δ) (hmem 0).1
  exact ⟨hmem, hp⟩

end CriticalCollapse.Loc4Thm171
