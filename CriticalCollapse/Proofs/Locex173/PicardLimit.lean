module

public import CriticalCollapse.Proofs.LocexW168.PicardInputs

/-!
The Picard-iterate convergence of LOCEX-EX (proof L.337-L.355), from an arbitrary starting point of the invariant ball, to the unique
fixed point, in the `C³ × C² × C²` jet topology (`TripleJetLimit`).
-/

@[expose] public section

namespace CriticalCollapse.Locex173

open Set Filter Topology Loc4 Loc4b CriticalCollapse.GtCt14

/-- Functions agreeing on `T` have all within-`T` jets at distance `0`. -/
theorem jetDist_of_eqOn {T : Set (ℝ × ℝ)} :
    ∀ (n : ℕ) {f g : ℝ × ℝ → ℝ}, EqOn f g T → JetDist n T f g 0
  | 0, f, g, h => fun p hp => by simp [h hp]
  | n + 1, f, g, h =>
      ⟨fun p hp => by simp [h hp],
        jetDist_of_eqOn n (fun p hp => Loc4b.partialU_congr (D := T) h hp),
        jetDist_of_eqOn n (fun p hp => Loc4b.partialV_congr (D := T) h hp)⟩

/-- Geometric `JetDist` bounds to a fixed function give uniform convergence of all jets. -/
theorem uniformJetLimit_of_jetDist {T : Set (ℝ × ℝ)} {A : ℝ} :
    ∀ (n : ℕ) {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ},
      (∀ k, JetDist n T (fs k) f (A * (1 / 2) ^ k)) → UniformJetLimit n T fs f := by
  have hc : ∀ {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ},
      (∀ k, ∀ p ∈ T, |fs k p - f p| ≤ A * (1 / 2) ^ k) → TendstoUniformlyOn fs f atTop T := by
    intro fs f h
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht : Tendsto (fun k : ℕ => A * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul A
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk p hp
    rw [Real.dist_eq, abs_sub_comm]
    exact (h k p hp).trans_lt hk
  intro n
  induction n with
  | zero => intro fs f h; exact hc fun k => h k
  | succ n ih =>
      intro fs f h
      exact ⟨hc fun k => (h k).1, ih fun k => (h k).2.1, ih fun k => (h k).2.2⟩

/-- Abstract Picard convergence (EXT:banach-fixed-point, constructive form): if `Φ` maps `B` into itself and halves the `C³ × C² × C²` distance on `B`,
and `S ∈ B` is a fixed point on `T`, then for every `X₀ ∈ B` the Picard iterates converge to
`S` in `C³ × C² × C²(T)`, and every fixed point in `B` agrees with `S` on `T`. -/
theorem picard_iterates_tendsto {T : Set (ℝ × ℝ)} (hT : IsCompact T) (hu : UniqueDiffOn ℝ T)
    (B : Set Triple) (Φ : Triple → Triple)
    (hreg : ∀ X ∈ B, ContDiffOn ℝ 3 X.1 T ∧ ContDiffOn ℝ 2 X.2.1 T ∧ ContDiffOn ℝ 2 X.2.2 T)
    (hmaps : ∀ X ∈ B, Φ X ∈ B)
    (hcontr : ∀ X ∈ B, ∀ Y ∈ B, ∀ ε, TripleDist T X Y ε → TripleDist T (Φ X) (Φ Y) (ε / 2))
    {S : Triple} (hS : S ∈ B)
    (hSfix : EqOn S.1 (Φ S).1 T ∧ EqOn S.2.1 (Φ S).2.1 T ∧ EqOn S.2.2 (Φ S).2.2 T) :
    (∀ X₀ ∈ B, TripleJetLimit T (fun n => Φ^[n] X₀) S) ∧
    (∀ Y ∈ B, (EqOn Y.1 (Φ Y).1 T ∧ EqOn Y.2.1 (Φ Y).2.1 T ∧ EqOn Y.2.2 (Φ Y).2.2 T) →
      EqOn Y.1 S.1 T ∧ EqOn Y.2.1 S.2.1 T ∧ EqOn Y.2.2 S.2.2 T) := by
  have hfixS : TripleDist T (Φ S) S 0 :=
    ⟨jetDist_of_eqOn 3 (fun p hp => (hSfix.1 hp).symm),
      jetDist_of_eqOn 2 (fun p hp => (hSfix.2.1 hp).symm),
      jetDist_of_eqOn 2 (fun p hp => (hSfix.2.2 hp).symm)⟩
  -- finite initial distance
  have hinit : ∀ X ∈ B, ∃ ε, TripleDist T X S ε := by
    intro X hX
    obtain ⟨hr₀, hω₀, hφ₀⟩ := hreg X hX
    obtain ⟨hr₁, hω₁, hφ₁⟩ := hreg S hS
    obtain ⟨a, ha⟩ := exists_jetDist hT hu 3 hr₀ hr₁
    obtain ⟨b, hb⟩ := exists_jetDist hT hu 2 hω₀ hω₁
    obtain ⟨c, hc⟩ := exists_jetDist hT hu 2 hφ₀ hφ₁
    exact ⟨max a (max b c), ha.mono (le_max_left _ _),
      hb.mono ((le_max_left _ _).trans (le_max_right _ _)),
      hc.mono ((le_max_right _ _).trans (le_max_right _ _))⟩
  -- one Picard step halves the distance to `S`
  have hhalf : ∀ X ∈ B, ∀ ε, TripleDist T X S ε → TripleDist T (Φ X) S (ε / 2) := by
    intro X hX ε h
    have := (hcontr X hX S hS ε h).trans hfixS
    simpa using this
  have hiter : ∀ X₀ ∈ B, ∀ ε, TripleDist T X₀ S ε →
      ∀ n : ℕ, Φ^[n] X₀ ∈ B ∧ TripleDist T (Φ^[n] X₀) S (ε * (1 / 2) ^ n) := by
    intro X₀ hX₀ ε h n
    induction n with
    | zero => simpa using And.intro hX₀ h
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨hmaps _ ih.1, ?_⟩
        have := hhalf _ ih.1 _ ih.2
        convert this using 1
        ring
  have hzero : ∀ {g h : ℝ × ℝ → ℝ} (ε : ℝ),
      (∀ k : ℕ, ∀ p ∈ T, |g p - h p| ≤ ε * (1 / 2) ^ k) → EqOn g h T := by
    intro g h ε hk p hp
    have ht : Tendsto (fun k : ℕ => ε * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul ε
    have hle : |g p - h p| ≤ 0 := ge_of_tendsto ht (Eventually.of_forall fun k => hk k p hp)
    have := abs_nonpos_iff.1 hle
    linarith
  refine ⟨fun X₀ hX₀ => ?_, fun Y hY hYfix => ?_⟩
  · obtain ⟨ε, hε⟩ := hinit X₀ hX₀
    have hk := fun n => (hiter X₀ hX₀ ε hε n).2
    exact ⟨uniformJetLimit_of_jetDist 3 fun n => (hk n).1,
      uniformJetLimit_of_jetDist 2 fun n => (hk n).2.1,
      uniformJetLimit_of_jetDist 2 fun n => (hk n).2.2⟩
  · obtain ⟨ε, hε⟩ := hinit Y hY
    have hfixY : TripleDist T Y (Φ Y) 0 :=
      ⟨jetDist_of_eqOn 3 hYfix.1, jetDist_of_eqOn 2 hYfix.2.1, jetDist_of_eqOn 2 hYfix.2.2⟩
    have hk : ∀ n : ℕ, TripleDist T Y S (ε * (1 / 2) ^ n) := by
      intro n
      induction n with
      | zero => simpa using hε
      | succ n ih =>
          have := hfixY.trans (hhalf Y hY _ ih)
          convert this using 1
          ring
    exact ⟨hzero ε fun n => (hk n).1.zero, hzero ε fun n => (hk n).2.1.zero,
      hzero ε fun n => (hk n).2.2.zero⟩

end CriticalCollapse.Locex173
