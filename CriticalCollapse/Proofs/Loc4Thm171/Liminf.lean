module

public import CriticalCollapse.Proofs.Loc4Thm171.LimitPass

@[expose] public section
namespace CriticalCollapse.Loc4Thm171
open Set Filter Topology Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4Inv163 Loc4D3
open _root_.CriticalCollapse.Inv Flat

/-- Graph node LOC4-THM#limit-regularity: uniform
value convergence persists along any indices tending to infinity. -/
theorem uniformValues_comp {D : Set (ℝ × ℝ)} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} (h : TendstoUniformlyOn fs f atTop D) :
    TendstoUniformlyOn (fun k => fs (φ k)) f atTop D := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  exact hφ.eventually (h ε hε)

/-- Graph node LOC4-THM#limit-regularity: the exact
liminf sandwich. A minimizing numerical subsequence is followed by the finite
Arzela–Ascoli extraction, so the sum of the three seminorms is preserved. -/
theorem loc4Thm_liminf {m : ℕ} (hm : 2 ≤ m) {Λ t₀ δ : ℝ} {F : ℝ → ℝ} {κ : ℕ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hF : ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)))
    (hκ : ∀ j, 2 ≤ j → j ≤ m + 1 → max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j)
    (hδm : δ ≤ deltaM delta14 Λ κ m) {Xs : ℕ → Triple} {X : Triple}
    (hXs : ∀ n, Xs n ∈ highOrderBall Λ t₀ δ κ F (m + 1))
    (hlow : TripleJetLimit (deltaJ t₀ δ) Xs X) :
    ∀ j, 3 ≤ j → j ≤ m →
      topTripleNorm j (deltaJ t₀ δ) X ≤ liminf (fun n => topTripleNorm j (deltaJ t₀ δ) (Xs n)) atTop ∧
      liminf (fun n => topTripleNorm j (deltaJ t₀ δ) (Xs n)) atTop ≤ MSeq Λ κ j := by
  intro j hj hjm
  let D := deltaJ t₀ δ
  let a := fun n => topTripleNorm j D (Xs n)
  have ha : ∀ n, a n ≤ MSeq Λ κ j := fun n => (hXs n).2.2.2.2 j hj (by omega)
  have ha0 : ∀ n, 0 ≤ a n := fun n => topTripleNorm_nonneg _ _ _
  obtain ⟨ψ, ht, hψ⟩ := exists_seq_tendsto_liminf
    (u := a) (f := (atTop : Filter ℕ)) (isCoboundedUnder_ge_of_le atTop ha)
    (isBoundedUnder_of ⟨0, ha0⟩)
  have hc := isCompact_deltaJ t₀ δ
  have hv := convex_deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hcl := subset_closure_interior_deltaJ t₀ hδ
  have hL0 : 0 ≤ LSeq Λ κ (m + 1) := by linarith [(loc4Inv_LSeq_bounds Λ κ).2 (m + 1)]
  have hb : ∀ k, 1 ≤ LSeq Λ κ (m + 1) ∧
      fieldCkNorm (m + 1 + 1) D (Xs (ψ k)).1 ≤ LSeq Λ κ (m + 1) ∧
      fieldCkNorm (m + 1) D (Xs (ψ k)).2.1 ≤ LSeq Λ κ (m + 1) ∧
      fieldCkNorm (m + 1) D (Xs (ψ k)).2.2 ≤ LSeq Λ κ (m + 1) := fun k =>
    lowerTripleNorm_le_iff.mp (loc4Thm_lowerBound (by omega : 2 ≤ m + 1) le_rfl
      hΛ hδ hF hκ hδm (hXs (ψ k)))
  have hr : ∀ k, ContDiffOn ℝ (m + 1 + 1 : ℕ) (Xs (ψ k)).1 D := fun k => (hXs (ψ k)).2.1
  have hw : ∀ k, ContDiffOn ℝ (m + 1 : ℕ) (Xs (ψ k)).2.1 D := fun k => (hXs (ψ k)).2.2.1
  have hf : ∀ k, ContDiffOn ℝ (m + 1 : ℕ) (Xs (ψ k)).2.2 D := fun k => (hXs (ψ k)).2.2.2.1
  obtain ⟨σ, hσ, hrX, hwX, hfX, hrl, hwl, hfl⟩ := loc4Thm_tripleLimitJets hc hv hu hcl hL0 hr hw hf
    (fun k i hi => (orderNorm_le_ckNorm hc hu (hr k) hi).trans (hb k).2.1)
    (fun k i hi => (orderNorm_le_ckNorm hc hu (hw k) hi).trans (hb k).2.2.1)
    (fun k i hi => (orderNorm_le_ckNorm hc hu (hf k) hi).trans (hb k).2.2.2)
    (uniformValues_comp hψ hlow.1.tendsto) (uniformValues_comp hψ hlow.2.1.tendsto)
    (uniformValues_comp hψ hlow.2.2.tendsto)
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
  have he : topTripleNorm j D X = liminf a atTop :=
    tendsto_nhds_unique ((tr.add tw).add tf) (ht.comp hσ.tendsto_atTop)
  exact ⟨he.le, le_of_tendsto ht (Eventually.of_forall fun k => ha (ψ k))⟩

end CriticalCollapse.Loc4Thm171
