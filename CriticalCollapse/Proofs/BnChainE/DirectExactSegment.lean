module

public import CriticalCollapse.Proofs.BnChainE.MovingCone
public import CriticalCollapse.Proofs.BnChainD.PolygonExhaustion

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology BnChainD

/-- Graph node BNC-07/route-direct.
The specified cutoff (X₀-μ/(4C)) gives a nondegenerate segment, with
strict radius coverage through (r_{in}+μ/2). Only the reference slope
bound is needed to construct this segment. -/
theorem bnc07_source_segment_bounds {a X R μ C : ℝ} {r : ℝ → ℝ}
    (haX : a < X) (hR : 0 < R) (hμ : 0 < μ) (hC : 0 < C)
    (hr : ContDiffOn ℝ 3 r (Icc a X)) (hzero : r a = 0)
    (hbound : ∀ x ∈ Icc a X, |derivWithin r (Icc a X) x| ≤ C)
    (hmargin : R+μ ≤ r X) :
    let b := X-μ/(4*C)
    a < b ∧ b < X ∧ R+μ/2 < r b := by
  intro b
  have hder : ∀ x ∈ Icc a X, HasDerivWithinAt r
      (derivWithin r (Icc a X) x) (Icc a X) x :=
    fun x hx => (hr.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have ha := bnc07_inverse_margin (ρ := 0) hC hder hbound
    (show a ∈ Icc a X from ⟨le_rfl,haX.le⟩) (by positivity) hzero hmargin
  have hgap : 0 < μ/(4*C) := by positivity
  have hsplit : μ/(2*C) = 2*(μ/(4*C)) := by field_simp; ring
  have hab : a < b := by dsimp [b]; rw [hsplit] at ha; linarith
  have hbX : b < X := by dsimp [b]; linarith
  have hdiff := (convex_Icc a X).norm_image_sub_le_of_norm_hasDerivWithin_le hder
    (fun x hx => by simpa only [Real.norm_eq_abs] using hbound x hx)
    (show X ∈ Icc a X from ⟨haX.le,le_rfl⟩) (show b ∈ Icc a X from ⟨hab.le,hbX.le⟩)
  simp only [Real.norm_eq_abs] at hdiff
  have he : |b-X| = μ/(4*C) := by
    dsimp [b]
    rw [abs_of_nonpos (by linarith), neg_sub]
    ring
  rw [he, show C*(μ/(4*C)) = μ/4 by field_simp] at hdiff
  exact ⟨hab,hbX,by linarith [(abs_le.mp hdiff).1]⟩

/-- Graph node BNC-07/route-direct.
The actual full-cone inverses eventually take values in the specified
common compact segment. Both trace jets converge on that segment,
including at the left endpoint. -/
theorem bnc07_source_segment_of_compact_jets
    {a u X R μ C : ℝ} {Xn : ℕ → ℝ} {rn fn : ℕ → ℝ → ℝ} {r f : ℝ → ℝ}
    (hau : a < u) (huX : u < X) (hR : 0 < R) (hμ : 0 < μ) (hC : 0 < C)
    (hX : Tendsto Xn atTop (𝓝 X))
    (hr : ContDiffOn ℝ 3 r (Icc a X))
    (hrn : ∀ n, ContDiffOn ℝ 3 (rn n) (Icc a (Xn n)))
    (hpos : ∀ x ∈ Icc a X, 0 < derivWithin r (Icc a X) x)
    (hposn : ∀ n x, x ∈ Icc a (Xn n) → 0 < derivWithin (rn n) (Icc a (Xn n)) x)
    (hzero : r a = 0) (hzeron : ∀ n, rn n a = 0)
    (hbound : ∀ x ∈ Icc a X, |derivWithin r (Icc a X) x| ≤ C)
    (hmargin : R+μ ≤ r X)
    (hjets : ∀ b, a < b → b < X → ∀ j ≤ 2,
      TendstoUniformlyOn
        (fun n => iteratedDerivWithin j (rn n) (Icc a b))
        (iteratedDerivWithin j r (Icc a b)) atTop (Icc a b) ∧
      TendstoUniformlyOn
        (fun n => iteratedDerivWithin j (fn n) (Icc a b))
        (iteratedDerivWithin j f (Icc a b)) atTop (Icc a b)) :
    let b := X-μ/(4*C)
    let S : Set (ℝ × ℝ) := {a} ×ˢ Icc a b
    IsCompact S ∧ S ⊆ bnc05OpenPolygon a u X ∧
      MapsTo (Function.invFunOn r (Icc a X)) (Icc 0 (R+μ/2)) (Icc a b) ∧
      (∀ᶠ n in atTop,
        MapsTo (Function.invFunOn (rn n) (Icc a (Xn n))) (Icc 0 (R+μ/2)) (Icc a b)) ∧
      ∀ j ≤ 2,
        TendstoUniformlyOn
          (fun n => iteratedDerivWithin j (rn n) (Icc a b))
          (iteratedDerivWithin j r (Icc a b)) atTop (Icc a b) ∧
        TendstoUniformlyOn
          (fun n => iteratedDerivWithin j (fn n) (Icc a b))
          (iteratedDerivWithin j f (Icc a b)) atTop (Icc a b) := by
  intro b S
  obtain ⟨hab,hbX,hcover⟩ :=
    bnc07_source_segment_bounds (hau.trans huX) hR hμ hC hr hzero hbound hmargin
  have hinv {Y : ℝ} {g : ℝ → ℝ} (hbY : b ≤ Y)
      (hg : ContDiffOn ℝ 3 g (Icc a Y))
      (hgpos : ∀ x ∈ Icc a Y, 0 < derivWithin g (Icc a Y) x)
      (hgzero : g a = 0) (hgcover : R+μ/2 ≤ g b) :
      MapsTo (Function.invFunOn g (Icc a Y)) (Icc 0 (R+μ/2)) (Icc a b) := by
    have hsub : Icc a b ⊆ Icc a Y := Icc_subset_Icc le_rfl hbY
    have hpos' : ∀ x ∈ Icc a b, 0 < derivWithin g (Icc a b) x := by
      intro x hx
      rw [derivWithin_subset hsub (uniqueDiffOn_Icc hab x hx)
        (hg.differentiableOn (by norm_num) _ (hsub hx))]
      exact hgpos x (hsub hx)
    have hchart := bnc07_common_segment_chart hab (hg.mono hsub) hpos' hgzero hgcover
    intro ρ hρ
    rw [bnc07_inverse_restrict hab hbY hg hgpos hgzero hgcover hρ]
    exact hchart.2.1 hρ
  refine ⟨isCompact_singleton.prod isCompact_Icc,?_,hinv hbX.le hr hpos hzero hcover.le,
    ?_,hjets b hab hbX⟩
  · rintro ⟨p,x⟩ ⟨hp,hx⟩
    have he : p = a := mem_singleton_iff.mp hp
    subst p
    exact ⟨le_rfl,hau,hx.1,hx.2.trans_lt hbX⟩
  · have hlim := ((hjets b hab hbX 0 (by omega)).1).tendsto_at
      (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)
    simp only [iteratedDerivWithin_zero] at hlim
    filter_upwards [hX.eventually (eventually_gt_nhds hbX),
      hlim.eventually (eventually_gt_nhds hcover)] with n hn hncover
    exact hinv hn.le (hrn n) (hposn n) (hzeron n) hncover.le

end CriticalCollapse.BnChainE
