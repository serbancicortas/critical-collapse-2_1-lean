module

public import CriticalCollapse.Proofs.BnChainE.DirectContinuity
public import CriticalCollapse.Proofs.BnChainD.EqualRadius
public import CriticalCollapse.Proofs.BnChainD.SliceJets
public import CriticalCollapse.Proofs.BnChainD.Margins

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology

/-- Graph nodes BNC-07/route-direct and BND-THMp, reference slope
.
A single positive continuous reference slope on the compact segment
gives a positive lower bound for every sufficiently late approximant.
No positive lower bound for the sequence is an extra premise. -/
theorem bnc07_eventual_slope
    {a b : ℝ} (hab : a < b) {rn : ℕ → ℝ → ℝ} {r : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin r (Icc a b) x)
    (hconv : TendstoUniformlyOn
      (fun n => derivWithin (rn n) (Icc a b))
      (derivWithin r (Icc a b)) atTop (Icc a b)) :
    ∃ c > 0, (∀ x ∈ Icc a b, c ≤ derivWithin r (Icc a b) x) ∧
      ∀ᶠ n in atTop, ∀ x ∈ Icc a b, c ≤ derivWithin (rn n) (Icc a b) x := by
  have hd : ContinuousOn (derivWithin r (Icc a b)) (Icc a b) :=
    hr.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hd
  let c := derivWithin r (Icc a b) x/2
  have hc : 0 < c := half_pos (hpos x hx)
  refine ⟨c,hc,fun y hy => ?_,?_⟩
  · exact (by dsimp [c]; linarith [hpos x hx] : c ≤ derivWithin r (Icc a b) x).trans (hmin hy)
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv c hc] with n hn y hy
    have he := hn y hy
    rw [Real.dist_eq] at he
    have hlo := (abs_lt.mp he).2
    have hmin' := hmin hy
    dsimp [c] at *
    linarith

/-- Graph node BNC-07/route-direct, eventual form of the complete
inverse-and-composition argument.
The reference endpoint has a strict radius margin, and only the
reference slope is assumed positive. C2 convergence supplies both
conditions for the sequence, after a finite prefix. Actual inverse
existence, endpoint regularity and all composition jets are derived. -/
theorem bnc07_routeDirect_eventually
    {a b H : ℝ} (hab : a < b) (hH : 0 < H)
    {rn fn : ℕ → ℝ → ℝ} {r f : ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (Icc a b)) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hreg : ∀ᶠ n in atTop,
      ContDiffOn ℝ 3 (rn n) (Icc a b) ∧ ContDiffOn ℝ 2 (fn n) (Icc a b) ∧ rn n a=0)
    (hleft : r a=0) (hright : H < r b)
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin r (Icc a b) x)
    (hR : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (rn n) (Icc a b))
      (iteratedDerivWithin j r (Icc a b)) atTop (Icc a b))
    (hF : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fn n) (Icc a b))
      (iteratedDerivWithin j f (Icc a b)) atTop (Icc a b)) :
    (∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (Function.invFunOn (rn n) (Icc a b)) (Icc 0 H))
      (iteratedDerivWithin j (Function.invFunOn r (Icc a b)) (Icc 0 H)) atTop (Icc 0 H)) ∧
    Tendsto (fun n => YClass.ckNorm 2 H
      (fn n ∘ Function.invFunOn (rn n) (Icc a b)-f ∘ Function.invFunOn r (Icc a b)))
      atTop (𝓝 0) := by
  obtain ⟨c,hc,hlow,hlown⟩ := bnc07_eventual_slope hab (hr.of_le (by norm_num)) hpos
    (by simpa only [iteratedDerivWithin_one] using hR 1 (by omega))
  have hrightn : ∀ᶠ n in atTop, H ≤ rn n b := by
    have hl := (hR 0 (by omega)).tendsto_at (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)
    simp only [iteratedDerivWithin_zero] at hl
    exact (hl.eventually (eventually_gt_nhds hright)).mono (fun _ h => h.le)
  have hchart := bnc07_common_segment_chart hab hr hpos hleft hright.le
  apply BnChainD.bnc07_equal_radius_eventually hab hH hc
    (hr.of_le (by norm_num)) hf hchart.1 hchart.2.1 hchart.2.2 hlow _ hR hF
  filter_upwards [hreg,hlown,hrightn] with n hn hnlow hnright
  have hchartn := bnc07_common_segment_chart hab hn.1
    (fun x hx => hc.trans_le (hnlow x hx)) hn.2.2 hnright
  exact ⟨hn.1.of_le (by norm_num),hn.2.1,hchartn.1,hchartn.2.1,hchartn.2.2,hnlow⟩

/-- Graph node BNC-07/route-direct, consistency of the actual
radial inverse under restriction.
The inverse on the full moving cone agrees on [0,H] with the inverse
on the common compact segment. This also handles the centre endpoint. -/
theorem bnc07_inverse_restrict
    {a b X H : ℝ} (hab : a < b) (hbX : b ≤ X)
    {r : ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (Icc a X))
    (hpos : ∀ x ∈ Icc a X, 0 < derivWithin r (Icc a X) x)
    (hleft : r a=0) (hright : H ≤ r b) :
    EqOn (Function.invFunOn r (Icc a X)) (Function.invFunOn r (Icc a b)) (Icc 0 H) := by
  have haX := hab.trans_le hbX
  have hm : Icc a b ⊆ Icc a X := Icc_subset_Icc le_rfl hbX
  have hrb := hr.mono hm
  have hposb : ∀ x ∈ Icc a b, 0 < derivWithin r (Icc a b) x := by
    intro x hx
    have he : derivWithin r (Icc a b) x = derivWithin r (Icc a X) x := by
      exact derivWithin_subset hm (uniqueDiffOn_Icc hab x hx)
        (hr.differentiableOn (by norm_num) _ (hm hx))
    rw [he]
    exact hpos x (hm hx)
  have hchart := bnc07_common_segment_chart hab hrb hposb hleft hright
  have hmono : StrictMonoOn r (Icc a X) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a X) hr.continuousOn
      (fun x hx => ((hr.differentiableOn (by norm_num) x
        (interior_subset hx)).hasDerivWithinAt).mono interior_subset)
      (fun x hx => hpos x (interior_subset hx))
  have htop := hmono.monotoneOn (show b ∈ Icc a X from ⟨hab.le,hbX⟩)
    (show X ∈ Icc a X from ⟨haX.le,le_rfl⟩) hbX
  have hfull := bnc07_common_segment_chart haX hr hpos hleft (hright.trans htop)
  intro ρ hρ
  apply hmono.injOn (hfull.2.1 hρ) (hm (hchart.2.1 hρ))
  exact (hfull.2.2 ρ hρ).trans (hchart.2.2 ρ hρ).symm

end CriticalCollapse.BnChainE
