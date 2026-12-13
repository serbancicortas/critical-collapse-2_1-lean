module

public import CriticalCollapse.Proofs.BnChainE.MovingContinuity

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology

/-- Graph node BNC-07/route-direct, invariance of the source norm
under equality on its closed radial interval.
Outside values of the total extensions play no role. -/
theorem bnc07_ckNorm_congr {k : ℕ} {H : ℝ} {f g : ℝ → ℝ}
    (he : EqOn f g (Icc 0 H)) : YClass.ckNorm k H f=YClass.ckNorm k H g := by
  have hs : YClass.ckSet k H f=YClass.ckSet k H g := by
    ext z
    constructor
    · rintro ⟨j,hj,x,hx,hz⟩
      refine ⟨j,hj,x,hx,?_⟩
      rw [← iteratedDerivWithin_congr he hx]
      exact hz
    · rintro ⟨j,hj,x,hx,hz⟩
      refine ⟨j,hj,x,hx,?_⟩
      rw [iteratedDerivWithin_congr he hx]
      exact hz
  exact congrArg sSup hs

/-- Graph node BNC-07/route-direct, construction of the common
compact segment. The reference
endpoint's strict radius margin and its own C1 regularity supply
the segment and coverage; no uniform derivative bound or
preselected compact segment is assumed. -/
theorem bnc07_choose_segment {a X H : ℝ} (haX : a < X) (hH : 0 < H)
    {r : ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (Icc a X))
    (hleft : r a=0) (hmargin : H < r X) :
    ∃ b, a < b ∧ b < X ∧ H < r b := by
  have hd : ContinuousOn (derivWithin r (Icc a X)) (Icc a X) :=
    hr.continuousOn_derivWithin (uniqueDiffOn_Icc haX) (by norm_num)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  let C := max 1 M
  let μ := r X-H
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hμ : 0 < μ := sub_pos.mpr hmargin
  have hbnd : ∀ t ∈ Icc a X, |derivWithin r (Icc a X) t| ≤ C := by
    intro t ht
    have hb : |derivWithin r (Icc a X) t| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM t ht
    exact hb.trans (le_max_right _ _)
  have hder : ∀ t ∈ Icc a X, HasDerivWithinAt r
      (derivWithin r (Icc a X) t) (Icc a X) t :=
    fun t ht => (hr.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have ha := BnChainD.bnc07_inverse_margin (rIn := H) (μ := μ) (ρ := 0) hC hder hbnd
    (show a ∈ Icc a X from ⟨le_rfl,haX.le⟩) (by positivity) hleft (by dsimp [μ]; linarith)
  let b := X-μ/(4*C)
  have hfrac : μ/(2*C)=2*(μ/(4*C)) := by field_simp; ring
  have hfracp : 0 < μ/(4*C) := by positivity
  have hab : a < b := by dsimp [b]; rw [hfrac] at ha; linarith
  have hbX : b < X := by dsimp [b]; linarith
  have hdiff := (convex_Icc a X).norm_image_sub_le_of_norm_hasDerivWithin_le hder
    (fun t ht => by simpa only [Real.norm_eq_abs] using hbnd t ht)
    (show b ∈ Icc a X from ⟨hab.le,hbX.le⟩) (show X ∈ Icc a X from ⟨haX.le,le_rfl⟩)
  simp only [Real.norm_eq_abs] at hdiff
  have he : |X-b|=μ/(4*C) := by
    dsimp [b]
    rw [sub_sub_cancel,abs_of_pos hfracp]
  rw [he] at hdiff
  have heC : C*(μ/(4*C))=μ/4 := by field_simp
  rw [heC] at hdiff
  refine ⟨b,hab,hbX,?_⟩
  have hlo := (abs_le.mp hdiff).2
  dsimp [μ] at *
  linarith

/-- Graph node BNC-07/route-direct, moving-cone analytic closure
. Compact C2 convergence from BNC-06,
qualitative classical regularity of each member, positive slopes,
and the strict reference radius margin imply C2 norm convergence
of the data formed with the actual inverses on the full moving
cones. The common segment, eventual coverage/slope bounds,
inverse regularity and inverse-domain identification are all proved. -/
theorem bnc07_routeDirect_moving_cone
    {a X H : ℝ} {Xn : ℕ → ℝ} {rn fn : ℕ → ℝ → ℝ} {r f : ℝ → ℝ}
    (haX : a < X) (hH : 0 < H) (hX : Tendsto Xn atTop (𝓝 X))
    (hr : ContDiffOn ℝ 3 r (Icc a X)) (hf : ContDiffOn ℝ 2 f (Icc a X))
    (hrn : ∀ n, ContDiffOn ℝ 3 (rn n) (Icc a (Xn n)))
    (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (Icc a (Xn n)))
    (hpos : ∀ x ∈ Icc a X, 0 < derivWithin r (Icc a X) x)
    (hposn : ∀ n, ∀ x ∈ Icc a (Xn n), 0 < derivWithin (rn n) (Icc a (Xn n)) x)
    (hleft : r a=0) (hleftn : ∀ n, rn n a=0) (hmargin : H < r X)
    (hR : ∀ b, a < b → b < X → ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (rn n) (Icc a b))
      (iteratedDerivWithin j r (Icc a b)) atTop (Icc a b))
    (hF : ∀ b, a < b → b < X → ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fn n) (Icc a b))
      (iteratedDerivWithin j f (Icc a b)) atTop (Icc a b)) :
    Tendsto (fun n => YClass.ckNorm 2 H
      (fn n ∘ Function.invFunOn (rn n) (Icc a (Xn n))-
        f ∘ Function.invFunOn r (Icc a X))) atTop (𝓝 0) := by
  obtain ⟨b,hab,hbX,hHb⟩ := bnc07_choose_segment haX hH hr hleft hmargin
  have hsub : Icc a b ⊆ Icc a X := Icc_subset_Icc le_rfl hbX.le
  have hposb : ∀ x ∈ Icc a b, 0 < derivWithin r (Icc a b) x := by
    intro x hx
    rw [derivWithin_subset hsub (uniqueDiffOn_Icc hab x hx)
      (hr.differentiableOn (by norm_num) _ (hsub hx))]
    exact hpos x (hsub hx)
  have hcover : ∀ᶠ n in atTop, b < Xn n := hX.eventually (eventually_gt_nhds hbX)
  have hreg : ∀ᶠ n in atTop,
      ContDiffOn ℝ 3 (rn n) (Icc a b) ∧ ContDiffOn ℝ 2 (fn n) (Icc a b) ∧ rn n a=0 := by
    filter_upwards [hcover] with n hn
    exact ⟨(hrn n).mono (Icc_subset_Icc le_rfl hn.le),
      (hfn n).mono (Icc_subset_Icc le_rfl hn.le),hleftn n⟩
  have hlim := (bnc07_routeDirect_eventually hab hH (hr.mono hsub) (hf.mono hsub)
    hreg hleft hHb hposb (hR b hab hbX) (hF b hab hbX)).2
  have hrad : ∀ᶠ n in atTop, H ≤ rn n b := by
    have hl := ((hR b hab hbX) 0 (by omega)).tendsto_at (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)
    simp only [iteratedDerivWithin_zero] at hl
    exact (hl.eventually (eventually_gt_nhds hHb)).mono (fun _ h => h.le)
  have heRef := bnc07_inverse_restrict hab hbX.le hr hpos hleft hHb.le
  apply hlim.congr'
  filter_upwards [hcover,hrad] with n hn hnr
  have heN := bnc07_inverse_restrict hab hn.le (hrn n) (hposn n) (hleftn n) hnr
  apply bnc07_ckNorm_congr
  intro ρ hρ
  simp only [Pi.sub_apply,Function.comp_apply]
  rw [heN hρ,heRef hρ]

end CriticalCollapse.BnChainE
