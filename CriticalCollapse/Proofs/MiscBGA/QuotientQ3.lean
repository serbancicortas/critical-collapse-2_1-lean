module

public import CriticalCollapse.Proofs.MiscBGA.QuotientJoint

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Filter Topology MeasureTheory

/-- Analytic Q3 step for Graph node GT-CONT-N52.
The joint quotient rule gives continuity of the normalized u energy, with
zero value on the whole V=0 edge and both corners when the mixed trace
vanishes. The actual mixed source derivatives are not new node hypotheses;
their extraction from the full predecessors remains a separate obligation. -/
theorem gtContN52_jointQ3 {f fV : ℝ × ℝ → ℝ} {w : ℝ → ℝ} {a b V0 : ℝ}
    (hab : a ≤ b) (hV0 : 0 < V0)
    (hw : ContinuousOn w (Icc a b)) (hwp : ∀ u ∈ Icc a b, 0 < w u)
    (hfV : ContinuousOn fV (Icc a b ×ˢ Icc 0 V0))
    (hf0 : ∀ u ∈ Icc a b, f (u,0)=0)
    (hfV0 : ∀ u ∈ Icc a b, fV (u,0)=0)
    (hd : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (fun W => f (u,W)) (fV (u,V)) (Icc 0 V0) V) :
    ∃ Q : ℝ × ℝ → ℝ, Continuous Q ∧
      (∀ p ∈ Icc a b ×ˢ Icc 0 V0, 0 < p.2 →
        Q p=(∫ s in p.1..b, |s| *(f (s,p.2))^2)/(p.2^2*w p.1)) ∧
      (∀ u ∈ Icc a b, Q (u,0)=0) := by
  obtain ⟨q,hq,hrel,hq0⟩ := gtContN52_jointQuotient hab hV0 hfV hf0 hd
  let clip := fun u : ℝ => min b (max a u)
  have hclip : ∀ u, clip u ∈ Icc a b := fun u =>
    ⟨le_min hab (le_max_left _ _),min_le_left _ _⟩
  have hfix : ∀ u ∈ Icc a b, clip u=u := by
    intro u hu
    dsimp only [clip]
    rw [max_eq_right hu.1,min_eq_right hu.2]
  let wExt := w ∘ clip
  have hwExt : Continuous wExt :=
    hw.comp_continuous (by dsimp [clip]; fun_prop) hclip
  have hwExtpos : ∀ u, 0 < wExt u := fun u => hwp _ (hclip u)
  let Q := fun p : ℝ × ℝ => -(∫ s in b..p.1, |s| *(q (s,p.2))^2)/wExt p.1
  have hprim := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := b) (f := fun V : ℝ => fun s : ℝ => |s| *(q (s,V))^2)
    (by fun_prop)
  have hQ : Continuous Q :=
    ((hprim.comp (continuous_snd.prodMk continuous_fst)).neg).div
      (hwExt.comp continuous_fst) (fun p => (hwExtpos p.1).ne')
  refine ⟨Q,hQ,?_,?_⟩
  · intro p hp hV
    change -(∫ s in b..p.1, |s| *(q (s,p.2))^2)/wExt p.1=_
    rw [← intervalIntegral.integral_symm]
    have hwEq : wExt p.1=w p.1 := by change w (clip p.1)=_; rw [hfix p.1 hp.1]
    rw [hwEq]
    have heq : (∫ s in p.1..b, |s| *(f (s,p.2))^2)=
        p.2^2*(∫ s in p.1..b, |s| *(q (s,p.2))^2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hp.1.2] at hs
      dsimp only
      rw [hrel (s,p.2) ⟨⟨hp.1.1.trans hs.1,hs.2⟩,hp.2⟩ hV]
      field_simp
    rw [heq]
    field_simp
  · intro u hu
    change -(∫ s in b..u, |s| *(q (s,0))^2)/wExt u=0
    have hi : (∫ s in b..u, |s| *(q (s,0))^2)=0 := by
      calc
        _ = ∫ s in b..u, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_ge hu.2] at hs
          dsimp only
          rw [hq0 s ⟨hu.1.trans hs.1,hs.2⟩,hfV0 s ⟨hu.1.trans hs.1,hs.2⟩]
          ring
        _ = 0 := by simp
    rw [hi,neg_zero,zero_div]

end CriticalCollapse.MiscBGA
