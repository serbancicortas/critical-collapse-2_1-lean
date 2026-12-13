module

public import CriticalCollapse.Proofs.Gcc258.BncJetGlue

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b

/-- Graph node BNC09-01S(b), endpoint recovery:
uniform radial Lipschitz control and the local horizontal estimates prove
joint continuity on the closed strip. In particular continuity at the top
edge is derived from the actual local jets rather than assumed. -/
theorem bnc0901S_stripContinuous {Z : ℝ × ℝ → ℝ} {lo hi δ B K : ℝ}
    (hδ : 0 < δ) (hwidth : δ ≤ hi-lo) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hrad : ∀ t ρ σ, (ρ,t) ∈ bncStrip lo hi δ → (σ,t) ∈ bncStrip lo hi δ →
      |Z (ρ,t)-Z (σ,t)| ≤ B*|ρ-σ|)
    (hloc : ∀ ρ ∈ Ico 0 (δ/2), ∀ a, lo ≤ a → a+δ ≤ hi →
      ∀ s t : ℝ, (ρ,s) ∈ deltaJ a δ → (ρ,t) ∈ deltaJ a δ →
        |Z (ρ,t)-Z (ρ,s)| ≤ K*|t-s|) :
    ContinuousOn Z (bncStrip lo hi δ) ∧
      ∀ ρ ∈ Icc 0 (δ/2), ∀ s ∈ Icc (lo+ρ) (hi-ρ), ∀ t ∈ Icc (lo+ρ) (hi-ρ),
        |Z (ρ,t)-Z (ρ,s)| ≤ K*|t-s| := by
  have hhor : ∀ ρ ∈ Icc 0 (δ/2), ∀ s ∈ Icc (lo+ρ) (hi-ρ),
      ∀ t ∈ Icc (lo+ρ) (hi-ρ), |Z (ρ,t)-Z (ρ,s)| ≤ K*|t-s| := by
    intro ρ hρ s hs t ht
    rcases lt_or_eq_of_le hρ.2 with hr | hr
    · exact bnc0901S_stripChaining hwidth hρ.1 hr (hloc ρ ⟨hρ.1,hr⟩) s hs t ht
    subst ρ
    have hhalf : 0 < δ/2 := by linarith
    have hmem : δ/2 ∈ closure (Ico 0 (δ/2)) := by
      rw [closure_Ico hhalf.ne]
      exact ⟨hhalf.le,le_rfl⟩
    have hc (x : ℝ) (hx : x ∈ Icc (lo+δ/2) (hi-δ/2)) :
        ContinuousOn (fun r : ℝ => Z (r,x)) (Icc 0 (δ/2)) := by
      have H : LipschitzOnWith (Real.toNNReal B) (fun r : ℝ => Z (r,x)) (Icc 0 (δ/2)) := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro r hr q hq
        simpa only [Real.dist_eq,Real.coe_toNNReal B hB] using hrad x r q
          ⟨hr.1,hr.2,by dsimp; linarith [hx.1,hr.2],by dsimp; linarith [hx.2,hr.2]⟩
          ⟨hq.1,hq.2,by dsimp; linarith [hx.1,hq.2],by dsimp; linarith [hx.2,hq.2]⟩
      exact H.continuousOn
    have hcont := ((hc t ht).sub (hc s hs)).abs
    apply ContinuousWithinAt.closure_le hmem
      ((hcont (δ/2) ⟨hhalf.le,le_rfl⟩).mono Ico_subset_Icc_self) continuousWithinAt_const
    intro r hr
    exact bnc0901S_stripChaining hwidth hr.1 hr.2 (hloc r hr)
      s ⟨by linarith [hs.1,hr.2],by linarith [hs.2,hr.2]⟩
      t ⟨by linarith [ht.1,hr.2],by linarith [ht.2,hr.2]⟩
  have hmix (p q : ℝ × ℝ) (hp : p ∈ bncStrip lo hi δ) (hq : q ∈ bncStrip lo hi δ) :
      |Z p-Z q| ≤ B*|p.1-q.1|+K*|p.2-q.2| := by
    let r := min p.1 q.1
    have hr0 : 0 ≤ r := le_min hp.1 hq.1
    have hrp : r ≤ p.1 := min_le_left _ _
    have hrq : r ≤ q.1 := min_le_right _ _
    have hrδ : r ≤ δ/2 := hrp.trans hp.2.1
    have hps : p.2 ∈ Icc (lo+r) (hi-r) :=
      ⟨by linarith [hp.2.2.1],by linarith [hp.2.2.2]⟩
    have hqs : q.2 ∈ Icc (lo+r) (hi-r) :=
      ⟨by linarith [hq.2.2.1],by linarith [hq.2.2.2]⟩
    have H1 := hrad p.2 p.1 r hp ⟨hr0,hrδ,hps⟩
    have H2 := hhor r ⟨hr0,hrδ⟩ q.2 hqs p.2 hps
    have H3 := hrad q.2 r q.1 ⟨hr0,hrδ,hqs⟩ hq
    have H := abs_add_le (Z p-Z (r,p.2)) (Z (r,p.2)-Z (r,q.2))
    have H' := abs_add_le (Z p-Z (r,q.2)) (Z (r,q.2)-Z q)
    simp only [sub_add_sub_cancel] at H H'
    have he : |p.1-r|+|r-q.1| = |p.1-q.1| := by
      dsimp only [r]
      rcases le_total p.1 q.1 with h | h
      · simp [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      · simp [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith
  have hLip : LipschitzOnWith (Real.toNNReal (B+K)) Z (bncStrip lo hi δ) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p hp q hq
    rw [Real.dist_eq]
    have h1 : |p.1-q.1| ≤ dist p q := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      exact le_max_left _ _
    have h2 : |p.2-q.2| ≤ dist p q := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      exact le_max_right _ _
    have H := hmix p q hp hq
    simp only [Real.coe_toNNReal (B+K) (add_nonneg hB hK)]
    change |Z p-Z q| ≤ (B+K)*dist p q
    nlinarith [mul_le_mul_of_nonneg_left h1 hB,mul_le_mul_of_nonneg_left h2 hK]
  refine ⟨hLip.continuousOn,?_⟩
  exact bnc0901S_stripChaining_closed hδ hwidth hLip.continuousOn hloc

/-- Graph node BNC09-01S(b), radial control: a bounded classical radial derivative controls every radial
segment of a closed triangle, including its centre and apex endpoints. -/
theorem bnc0901S_radialSegment {a δ ρ σ t B : ℝ}
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (deltaJ a δ))
    (hρ : (ρ,t) ∈ deltaJ a δ) (hσ : (σ,t) ∈ deltaJ a δ)
    (hbound : ∀ p ∈ deltaJ a δ, |partialU (deltaJ a δ) f p| ≤ B) :
    |f (ρ,t)-f (σ,t)| ≤ B*|ρ-σ| := by
  have hm : MapsTo (fun r : ℝ => (r,t)) (uIcc σ ρ) (deltaJ a δ) := by
    intro r hr
    have H := uIcc_subset_Icc (show σ ∈ Icc 0 (δ/2) from ⟨hσ.1,hσ.2.1⟩)
      (show ρ ∈ Icc 0 (δ/2) from ⟨hρ.1,hρ.2.1⟩) hr
    have hrt : r ≤ max σ ρ := by
      rcases mem_uIcc.mp hr with h | h
      · exact h.2.trans (le_max_right _ _)
      · exact h.2.trans (le_max_left _ _)
    have hl : a+r ≤ t := by
      rcases max_cases σ ρ with h | h
      · rw [h.1] at hrt
        linarith [hσ.2.2.1]
      · rw [h.1] at hrt
        linarith [hρ.2.2.1]
    have hu : t ≤ a+δ-r := by
      rcases max_cases σ ρ with h | h
      · rw [h.1] at hrt
        linarith [hσ.2.2.2]
      · rw [h.1] at hrt
        linarith [hρ.2.2.2]
    exact ⟨H.1,H.2,hl,hu⟩
  have hd : ∀ r ∈ uIcc σ ρ, HasDerivWithinAt (fun r => f (r,t))
      (partialU (deltaJ a δ) f (r,t)) (uIcc σ ρ) r := by
    intro r hr
    exact (hf.differentiableOn one_ne_zero _ (hm hr)).hasFDerivWithinAt.comp_hasDerivWithinAt r
      (((hasDerivAt_id r).prodMk (hasDerivAt_const r t)).hasDerivWithinAt) hm
  have H := (convex_uIcc σ ρ).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun r hr => by simpa only [Real.norm_eq_abs] using hbound _ (hm hr))
    left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using H

end CriticalCollapse.Gcc258
