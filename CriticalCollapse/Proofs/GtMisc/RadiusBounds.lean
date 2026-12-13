module

public import Mathlib
public import CriticalCollapse.Proofs.GtMisc.Rectangle

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set DoubleNull MeasureTheory

/-- Graph node GT-22#first-order-bounds:
the compact left edge supplies a finite positive K_L, and Raychaudhuri gives
Ω²≤K_L(-∂u r) throughout the past subset. -/
theorem gt22_lapseRatio_uniform {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) :
    ∃ K_L > 0, (∀ q ∈ leftEdge u₁ v₁ v₂, Ω2 q/(-partialU D r q) ≤ K_L) ∧
      ∀ p ∈ S, Ω2 p ≤ K_L*(-partialU D r p) := by
  have hs := hdev.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by
    have hk := hs.1; norm_cast at hk ⊢; omega)
  have hL : leftEdge u₁ v₁ v₂ ⊆ D := fun _ hq => (H.subset (H.left hq)).2
  have hdu := (contDiffOn_partialU (n := 1) hr2 hs.2.1).continuousOn
  have hc : ContinuousOn (fun q => Ω2 q/(-partialU D r q)) (leftEdge u₁ v₁ v₂) :=
    (hs.2.2.1.continuousOn.mono hL).div ((hdu.mono hL).neg)
      (fun q hq => (neg_pos.mpr (BpMon4.gt08_duRadiusNegative hdev hΛ (hL hq))).ne')
  obtain ⟨M,hM⟩ := (isCompact_singleton.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hb : ∀ q ∈ leftEdge u₁ v₁ v₂, Ω2 q/(-partialU D r q) ≤ |M| + 1 := by
    intro q hq
    exact (le_abs_self _).trans ((hM q hq).trans (by linarith [le_abs_self M]))
  refine ⟨|M| + 1,by positivity,hb,?_⟩
  intro p hp
  have hpR := (H.subset hp).1
  have hseg := fun t ht => (H.subset (gt22_segmentU H hp t ht)).2
  exact (gt22_lapse_le_leftRatio hdev hΛ hpR.1.1 hseg).trans
    (mul_le_mul_of_nonneg_right (hb _ ⟨rfl,hpR.2⟩)
      (neg_pos.mpr (BpMon4.gt08_duRadiusNegative hdev hΛ (H.subset hp).2)).le)

/-- Graph node GT-22#first-order-bounds:
Gronwall bounds the incoming radius derivative using only the left-edge lapse
ratio, the radius upper bound, the bottom-edge derivative, and rectangle length.
These are the estimates derived in steps A, B and the preceding Raychaudhuri lemma. -/
theorem gt22_incomingBound_of_ratio {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ A R₁ K_L : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂)
    (hA : 0 ≤ A) (hR : 0 ≤ R₁) (hK : 0 ≤ K_L)
    (hb : ∀ q ∈ bottomEdge u₁ u₂ v₁, |partialU D r q| ≤ A)
    (hr : ∀ p ∈ S, r p ≤ R₁)
    (hΩ : ∀ p ∈ S, Ω2 p ≤ K_L*(-partialU D r p)) :
    ∀ p ∈ S, |partialU D r p| ≤ A*Real.exp ((|Λ| / 2*R₁*K_L)*(v₂-v₁)) := by
  have hs := hdev.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by
    have hk := hs.1; norm_cast at hk ⊢; omega)
  let g := fun p => -partialU D r p
  have hg : ContDiffOn ℝ 1 g D := (contDiffOn_partialU (n := 1) hr2 hs.2.1).neg
  let κ := |Λ| / 2*R₁*K_L
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have heq : ∀ q ∈ D, partialV D g q= |Λ| / 2*Ω2 q*r q := by
    intro q hq
    have hneg : partialV D g q= -partialV D (partialU D r) q := by
      have hdif := ((contDiffOn_partialU (n := 1) hr2 hs.2.1).differentiableOn one_ne_zero q hq).hasFDerivWithinAt
      have he := hdif.neg.fderivWithin (hs.2.1 q hq)
      exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) he
    rw [hneg]
    have hcomm := partialU_partialV_comm hr2 hs.2.1 hq (mem_closure_interior_of_isDevelopment hdev hq)
    rw [← hcomm,(BpMon4.gt08_radiusMixedEquation hdev hΛ hq).1,abs_of_neg hΛ]
    ring
  intro p hp
  have hpR := (H.subset hp).1
  have hseg : ∀ t ∈ Icc v₁ p.2, (p.1,t) ∈ S := gt22_segmentV H hp
  have hsegD : ∀ t ∈ Icc v₁ p.2, (p.1,t) ∈ D := fun t ht => (H.subset (hseg t ht)).2
  have hgc : ContinuousOn (fun t => g (p.1,t)) (Icc v₁ p.2) :=
    hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsegD
  have hderCont := (contDiffOn_partialV (n := 0) hg hs.2.1).continuousOn
  have hineq : ∀ t ∈ Icc v₁ p.2, g (p.1,t) ≤ A+∫ z in v₁..t, κ*g (p.1,z) := by
    intro t ht
    have hsegT : ∀ z ∈ uIcc v₁ t, (p.1,z) ∈ D := by
      intro z hz
      rw [uIcc_of_le ht.1] at hz
      exact hsegD z ⟨hz.1,hz.2.trans ht.2⟩
    have hftc := Energy2.integral_partialV_segment (a := v₁) (b := t) (u := p.1) hs.2.1 hg hsegT
    have hbound : ∀ z ∈ Icc v₁ t, partialV D g (p.1,z) ≤ κ*g (p.1,z) := by
      intro z hz
      have hz' : z ∈ Icc v₁ p.2 := ⟨hz.1,hz.2.trans ht.2⟩
      have hq := hseg z hz'
      rw [heq _ (H.subset hq).2]
      have hg0 : 0 ≤ g (p.1,z) := (neg_pos.mpr (BpMon4.gt08_duRadiusNegative hdev hΛ (H.subset hq).2)).le
      have hm : |Λ| / 2 * Ω2 (p.1,z) * r (p.1,z) ≤
          |Λ| / 2 * (K_L*g (p.1,z)) * R₁ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hΩ _ hq) (by positivity)) (hr _ hq)
          (hdev.2.2.2.2.2.2.1 _ (H.subset hq).2).1 (by positivity)
      convert hm using 1
      dsimp only [κ]
      ring
    have hcF : ContinuousOn (fun z => partialV D g (p.1,z)) (Icc v₁ t) :=
      hderCont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z hz => hsegD z ⟨hz.1,hz.2.trans ht.2⟩)
    have hcG : ContinuousOn (fun z => κ*g (p.1,z)) (Icc v₁ t) :=
      continuousOn_const.mul (hgc.mono (Icc_subset_Icc_right ht.2))
    have hi := intervalIntegral.integral_mono_on (μ := volume) ht.1
      (hcF.intervalIntegrable_of_Icc ht.1) (hcG.intervalIntegrable_of_Icc ht.1) hbound
    have hbase : g (p.1,v₁) ≤ A := (le_abs_self _).trans (by
      simpa only [g,abs_neg] using hb (p.1,v₁) ⟨hpR.1,rfl⟩)
    rw [hftc] at hi
    linarith
  have hmain := Ext.gronwall_integral_const hgc hκ hineq p.2 ⟨hpR.2.1,le_rfl⟩
  have hneg := BpMon4.gt08_duRadiusNegative hdev hΛ (H.subset hp).2
  rw [abs_of_neg hneg]
  change g p ≤ _
  exact hmain.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hpR.2.2 v₁) hκ)) hA)

end CriticalCollapse.GtMisc
