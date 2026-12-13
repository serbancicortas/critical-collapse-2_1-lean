module

public import CriticalCollapse.Proofs.RiiOwnerB.RegionGeometry
public import CriticalCollapse.Section4.ConeC0Minus

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set Filter Topology

/-- Graph nodes RII-C0B, RII-DUPHI and RII-C0X (RII-MAIN-GAPS §5): every
continuous closed inequality on Region II passes to C0-minus, including the
initial endpoint. The source coefficient is preserved without enlargement. -/
theorem regionII_boundary_le {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {F G : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hG : ContinuousOn G (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hle : ∀ p ∈ regionIIV n c Λ uIn, F p ≤ G p) :
    ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn, F p ≤ G p := by
  intro p hp
  rcases hp with hp | hp
  · exact hle p hp
  have hu : p.1 ∈ Ico uIn (0 : ℝ) := ⟨hp.1, hp.2.1⟩
  obtain ⟨K, hK, hKb⟩ := SmallB151.VC_eq_neg n (by omega) c hc Λ hΛ
  let b := coordV n (vCurve c Λ p.1)
  have hb : b < 0 := by
    rw [show b = -(K * |p.1| ^ (2 - alphaC c)) from hKb p.1]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _))
  let s : ℕ → ℝ × ℝ := fun k => (p.1, b / ((k : ℝ) + 1))
  have hs : ∀ k, s k ∈ regionIIV n c Λ uIn := by
    intro k
    apply (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn (s k)).2
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    have hd : 0 < (k : ℝ) + 1 := by positivity
    refine ⟨hu.1, hu.2, ?_, div_neg_of_neg_of_pos hb hd⟩
    apply (le_div_iff₀ hd).2
    nlinarith
  have hz : Tendsto (fun k : ℕ => b / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := b)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hsp : Tendsto s atTop (𝓝 p) := by
    have h := (tendsto_const_nhds (x := p.1)).prodMk_nhds hz
    simpa only [s, ← hp.2.2, Prod.mk.eta] using h
  have hsq : Tendsto s atTop (𝓝[regionIIV n c Λ uIn ∪ coneC0Minus uIn] p) :=
    tendsto_nhdsWithin_iff.2 ⟨hsp, Eventually.of_forall (fun k => Or.inl (hs k))⟩
  exact le_of_tendsto_of_tendsto (Filter.Tendsto.comp (hF p (Or.inr hp)) hsq)
    (Filter.Tendsto.comp (hG p (Or.inr hp)) hsq) (Eventually.of_forall (fun k => hle _ (hs k)))

end CriticalCollapse.RiiOwnerB
