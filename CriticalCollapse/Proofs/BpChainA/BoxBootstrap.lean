module

public import CriticalCollapse.Proofs.BpChainA.CompactBootstrap

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology

/-- Graph node BP-BG, box continuity step:
continuous bootstrap ratios close on a compact past rectangle when the
equation estimates improve both ratios on each smaller past rectangle. -/
theorem bg_box_bootstrap {u0 U V : ℝ} (hU : u0 ≤ U) (hV : 0 ≤ V)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc u0 U ×ˢ Icc 0 V))
    (hg : ContinuousOn g (Icc u0 U ×ˢ Icc 0 V))
    (h0 : f (u0, 0) ≤ 100 ∧ g (u0, 0) ≤ 100)
    (himprove : ∀ a ∈ Icc u0 U, ∀ b ∈ Icc 0 V,
      (∀ q ∈ Icc u0 a ×ˢ Icc 0 b, f q ≤ 100 ∧ g q ≤ 100) →
      ∀ q ∈ Icc u0 a ×ˢ Icc 0 b, f q ≤ 1 ∧ g q ≤ 2) :
    ∀ q ∈ Icc u0 U ×ˢ Icc 0 V, f q ≤ 1 ∧ g q ≤ 2 := by
  let K := Icc u0 U ×ˢ Icc 0 V
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Nonempty K := ⟨⟨(u0, 0), ⟨⟨le_rfl, hU⟩, le_rfl, hV⟩⟩⟩
  let a := fun t : ℝ => min 1 (max 0 t)
  have ha : ∀ t, a t ∈ Icc (0 : ℝ) 1 := by
    intro t
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  let H := fun (t : ℝ) (p : K) =>
    (min p.val.1 (u0 + a t * (U - u0)), min p.val.2 (a t * V))
  have hH : Continuous ↿H := by
    dsimp only [H, a, Function.uncurry]
    fun_prop
  have hHmem : ∀ t p, H t p ∈ K := by
    intro t p
    have ht := ha t
    have hUa : u0 ≤ u0 + a t * (U - u0) ∧ u0 + a t * (U - u0) ≤ U := by
      constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hU), mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hU)]
    have hVa : 0 ≤ a t * V ∧ a t * V ≤ V := by
      constructor <;> nlinarith [mul_nonneg ht.1 hV, mul_nonneg (sub_nonneg.mpr ht.2) hV]
    exact ⟨⟨le_min p.property.1.1 hUa.1,
      (min_le_left _ _).trans p.property.1.2⟩,
      le_min p.property.2.1 hVa.1, (min_le_left _ _).trans p.property.2.2⟩
  have hH0 : ∀ p, H 0 p = (u0, 0) := by
    intro p
    simp only [H, a, max_self, min_eq_right (zero_le_one : (0 : ℝ) ≤ 1),
      zero_mul, add_zero, min_eq_right p.property.1.1, min_eq_right p.property.2.1]
  have hH1 : ∀ p, H 1 p = p.val := by
    intro p
    apply Prod.ext
    · change min p.val.1 (u0 + min 1 (max 0 1) * (U - u0)) = p.val.1
      norm_num
      exact p.property.1.2
    · change min p.val.2 (min 1 (max 0 1) * V) = p.val.2
      norm_num
      exact p.property.2.2
  have hclosed := bg_compact_bootstrap (F := fun t p => f (H t p)) (G := fun t p => g (H t p))
    (hf.comp_continuous hH (fun x => hHmem x.1 x.2))
    (hg.comp_continuous hH (fun x => hHmem x.1 x.2))
    (fun p => by simpa only [hH0] using h0) (by
      intro t ht hprefix
      have hat : a t = t := by simp only [a, max_eq_right ht.1, min_eq_right ht.2]
      have hUa : u0 + t * (U - u0) ∈ Icc u0 U := by
        constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hU), mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hU)]
      have hVa : t * V ∈ Icc 0 V := by
        constructor <;> nlinarith [mul_nonneg ht.1 hV, mul_nonneg (sub_nonneg.mpr ht.2) hV]
      have hboot : ∀ q ∈ Icc u0 (u0 + t * (U - u0)) ×ˢ Icc 0 (t * V),
          f q ≤ 100 ∧ g q ≤ 100 := by
        intro q hq
        have hqK : q ∈ K := ⟨⟨hq.1.1, hq.1.2.trans hUa.2⟩,
          hq.2.1, hq.2.2.trans hVa.2⟩
        have he : H t ⟨q, hqK⟩ = q := by
          apply Prod.ext
          · exact (by simpa only [H, hat] using min_eq_left hq.1.2)
          · exact (by simpa only [H, hat] using min_eq_left hq.2.2)
        simpa only [he] using hprefix t ⟨ht.1, le_rfl⟩ ⟨q, hqK⟩
      have hi := himprove _ hUa _ hVa hboot
      intro p
      apply hi
      have hp := hHmem t p
      exact ⟨⟨hp.1.1, by change min _ _ ≤ _; rw [hat]; exact min_le_right _ _⟩,
        hp.2.1, by change min _ _ ≤ _; rw [hat]; exact min_le_right _ _⟩)
  intro q hq
  simpa only [hH1] using hclosed 1 ⟨zero_le_one, le_rfl⟩ ⟨q, hq⟩

end CriticalCollapse.BpChainA
