module

public import CriticalCollapse.Proofs.RiiEps.BackgroundIdentification
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.B0x287.Covering
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Section2.HasCenterData

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 RiiEps
open scoped Topology

set_option autoImplicit false

private theorem cone_derivative {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u a b : ℝ} (hmap : MapsTo (fun w : ℝ => (u, w)) (Icc a b) D)
    (hf : DifferentiableOn ℝ f D) {w : ℝ} (hw : w ∈ Icc a b) :
    HasDerivWithinAt (fun t => f (u, t)) (partialV D f (u, w)) (Icc a b) w := by
  exact (hf _ (hmap hw)).hasFDerivWithinAt.comp_hasDerivWithinAt w
    ((hasDerivWithinAt_const w (Icc a b) u).prodMk (hasDerivWithinAt_id w (Icc a b))) hmap

private theorem cone_normalized_slope_antitone
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {Λ u a b : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hmap : MapsTo (fun w : ℝ => (u, w)) (Icc a b) D)
    (hr : ∀ w ∈ Icc a b, 0 ≤ r (u, w)) :
    AntitoneOn (fun w => (Ω (u, w))⁻¹ * partialV D r (u, w)) (Icc a b) := by
  let g : ℝ × ℝ → ℝ := fun p => (Ω p)⁻¹ * partialV D r p
  have hΩ (p : ℝ × ℝ) (hp : p ∈ D) : 0 < Ω p := hsol.2.2.2.2.2.1 p hp
  have hg : ContDiffOn ℝ 1 g D :=
    ((hsol.2.2.1.of_le (by norm_num)).inv (fun p hp => (hΩ p hp).ne')).mul
      (Calc.contDiffOn_partialV hsol.2.1 (hsol.2.2.2.1.of_le (by norm_num)))
  have hder (w : ℝ) (hw : w ∈ Icc a b) :=
    cone_derivative hmap (hg.differentiableOn one_ne_zero) hw
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun w hw => (hder w hw).continuousWithinAt)
    (fun w hw => (hder w (interior_subset hw)).mono interior_subset) ?_
  intro w hw
  rw [(hsol.2.2.2.2.2.2 _ (hmap (interior_subset hw))).2.2.2.2]
  exact neg_nonpos.mpr (mul_nonneg
    (mul_nonneg (inv_nonneg.mpr (hΩ _ (hmap (interior_subset hw))).le)
      (hr w (interior_subset hw))) (sq_nonneg _))

private theorem cone_radius_unique_of_nonneg
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {Λ u a b x y : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hmap : MapsTo (fun w : ℝ => (u, w)) (Icc a b) D)
    (hr : ∀ w ∈ Icc a b, 0 ≤ r (u, w))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hpos : 0 < partialV D r (u, x)) (hend : r (u, x) < r (u, b))
    (heq : r (u, y) = r (u, x)) : y = x := by
  let g : ℝ × ℝ → ℝ := fun p => (Ω p)⁻¹ * partialV D r p
  have hΩ (p : ℝ × ℝ) (hp : p ∈ D) : 0 < Ω p := hsol.2.2.2.2.2.1 p hp
  have hanti : AntitoneOn (fun w => g (u, w)) (Icc a b) :=
    cone_normalized_slope_antitone hsol hmap hr
  have hder (w : ℝ) (hw : w ∈ Icc a b) :=
    cone_derivative hmap (hsol.2.2.2.1.differentiableOn (by norm_num)) hw
  have hsign (w : ℝ) (hw : w ∈ Icc a b) :
      partialV D r (u, w) = Ω (u, w) * g (u, w) := by
    dsimp only [g]
    rw [← mul_assoc, mul_inv_cancel₀ (hΩ _ (hmap hw)).ne', one_mul]
  have hinc {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s < t)
      (htpos : 0 < g (u, t)) : r (u, s) < r (u, t) := by
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hdiff (w : ℝ) (hw : w ∈ Icc s t) := (hder w (hsub hw)).mono hsub
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc s t)
      (fun w hw => (hdiff w hw).continuousWithinAt)
      (fun w hw => (hdiff w (interior_subset hw)).mono interior_subset) ?_
      ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst
    intro w hw
    have hw' := hsub (interior_subset hw)
    rw [hsign w hw']
    exact mul_pos (hΩ _ (hmap hw')) (htpos.trans_le (hanti hw' ht (interior_subset hw).2))
  rcases lt_trichotomy y x with hyx | h | hxy
  · have hgx : 0 < g (u, x) := mul_pos (inv_pos.mpr (hΩ _ (hmap hx))) hpos
    exact False.elim ((hinc hy hx hyx hgx).ne heq)
  · exact h
  · by_cases hgy : 0 < g (u, y)
    · exact False.elim ((hinc hx hy hxy hgy).ne heq.symm)
    have hsub : Icc y b ⊆ Icc a b := Icc_subset_Icc hy.1 le_rfl
    have hdiff (w : ℝ) (hw : w ∈ Icc y b) := (hder w (hsub hw)).mono hsub
    have hdec : AntitoneOn (fun w => r (u, w)) (Icc y b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun w hw => (hdiff w hw).continuousWithinAt)
        (fun w hw => (hdiff w (interior_subset hw)).mono interior_subset) ?_
      intro w hw
      have hw' := hsub (interior_subset hw)
      rw [hsign w hw']
      exact mul_nonpos_of_nonneg_of_nonpos (hΩ _ (hmap hw')).le
        ((hanti hy hw' (interior_subset hw).1).trans (le_of_not_gt hgy))
    exact False.elim (hend.not_ge (heq ▸ hdec ⟨le_rfl, hy.2⟩ ⟨hy.2, le_rfl⟩ hy.2))

private theorem background_radius_nonneg_on_negative_cone
    {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u < 0)
    {Ω r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hcenter : HasCenterData (b0D u) F (B0x287.paperLapse n Ω)
      (r ∘ toUV n) (φ ∘ toUV n))
    (hzero : 0 ≤ r (u, 0)) {w : ℝ} (hw : w ∈ Icc (b0VGamma n u) 0) :
    0 ≤ r (u, w) := by
  rcases lt_or_eq_of_le hw.2 with hw₀ | rfl
  · have hvw : u ≤ b0vOfV n w := by
      rw [← background_inverse_chart_center hn hu]
      exact (background_inverse_chart_strictMono (n := n) hn).monotoneOn
        (b0Vchart_neg hu).le hw₀.le hw.1
    have hc := (hcenter.1 (u, b0vOfV n w) ⟨le_rfl, hvw, b0vOfV_neg hw₀⟩).1
    simpa only [Function.comp_apply, toUV, b0Vchart_b0vOfV hn hw₀] using hc
  · exact hzero

private theorem background_slope_pos_on_negative_cone
    {n : ℕ} (hn : 1 ≤ n) {Λ u V₀ : ℝ} (hu : u < 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n u V₀) Ω r φ)
    (hcenter : HasCenterData (b0D u) F (B0x287.paperLapse n Ω)
      (r ∘ toUV n) (φ ∘ toUV n))
    (hr₀ : 0 ≤ r (u, 0)) (hs₀ : 0 < partialV (b0P n u V₀) r (u, 0))
    {V : ℝ} (hV : V ∈ Icc (b0VGamma n u) 0) :
    0 < partialV (b0P n u V₀) r (u, V) := by
  have hmap : MapsTo (fun V : ℝ => (u, V)) (Icc (b0VGamma n u) 0) (b0P n u V₀) :=
    fun _ hV => ⟨le_rfl, hu, hV.1, hV.2.trans hV₀.le⟩
  have hz : (0 : ℝ) ∈ Icc (b0VGamma n u) 0 := ⟨(b0Vchart_neg hu).le, le_rfl⟩
  have hΩ (W : ℝ) (hW : W ∈ Icc (b0VGamma n u) 0) : 0 < (Ω (u, W))⁻¹ :=
    inv_pos.mpr (hsol.2.2.2.2.2.1 _ (hmap hW))
  have hanti := cone_normalized_slope_antitone hsol hmap
    (fun W hW => background_radius_nonneg_on_negative_cone hn hu hcenter hr₀ hW)
  have hpos := (mul_pos (hΩ 0 hz) hs₀).trans_le (hanti hV hz hV.2)
  exact ((mul_pos_iff.mp hpos).resolve_right (fun h => (hΩ V hV).not_gt h.1)).2

/-- A failure of scalar pullback at a positive-slope point of the negative
cone below the final radius forces a negative radius in the open exterior
part of the same incoming cone. -/
private theorem background_pullback_or_negative
    {n : ℕ} (hn : 1 ≤ n) {Λ u V₀ : ℝ} (hu : u < 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n u V₀) Ω r φ)
    (hcenter : HasCenterData (b0D u) F (B0x287.paperLapse n Ω)
      (r ∘ toUV n) (φ ∘ toUV n))
    (hzero : 0 ≤ r (u, 0)) {V : ℝ} (hV : V ∈ Icc (b0VGamma n u) 0)
    (hpos : 0 < partialV (b0P n u V₀) r (u, V))
    (hend : r (u, V) < r (u, V₀)) :
    backgroundConeData n u V₀ r φ (r (u, V)) = φ (u, V) ∨
      ∃ W ∈ Ioo 0 V₀, r (u, W) < 0 := by
  by_cases hneg : ∃ W ∈ Ioo 0 V₀, r (u, W) < 0
  · exact Or.inr hneg
  left
  let J := Icc (b0VGamma n u) V₀
  have hmap : MapsTo (fun w : ℝ => (u, w)) J (b0P n u V₀) :=
    fun _ hw => ⟨le_rfl, hu, hw.1, hw.2⟩
  have hVr : V ∈ J := ⟨hV.1, hV.2.trans hV₀.le⟩
  have hleft (w : ℝ) (hw : w ∈ Icc (b0VGamma n u) 0) : 0 ≤ r (u, w) :=
    background_radius_nonneg_on_negative_cone hn hu hcenter hzero hw
  have hr (w : ℝ) (hw : w ∈ J) : 0 ≤ r (u, w) := by
    rcases le_or_gt w 0 with hw₀ | hw₀
    · exact hleft w ⟨hw.1, hw₀⟩
    · rcases lt_or_eq_of_le hw.2 with hw' | rfl
      · exact le_of_not_gt (fun h => hneg ⟨w, ⟨hw₀, hw'⟩, h⟩)
      · exact ((hleft V hV).trans_lt hend).le
  let W := Function.invFunOn (fun w => 2 * r (u, w)) J (2 * r (u, V))
  have hW : W ∈ J ∧ 2 * r (u, W) = 2 * r (u, V) :=
    Function.invFunOn_pos ⟨V, hVr, rfl⟩
  have hWV : W = V := cone_radius_unique_of_nonneg hsol hmap hr hVr hW.1 hpos hend
    (by linarith only [hW.2])
  unfold backgroundConeData
  change φ (u, W) = φ (u, V)
  rw [hWV]

/-- The CIN margin and radius slope supply the pointwise hypotheses for
identifying the whole-cone inverse at a paired point. -/
theorem cin_background_pullback_or_negative
    {n : ℕ} (hn : 1 ≤ n) {Λ u V₀ d : ℝ} (hu : u < 0) (hV₀ : 0 < V₀) (hd : 0 < d)
    {Ω r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n u V₀) Ω r φ)
    (hcenter : HasCenterData (b0D u) F (B0x287.paperLapse n Ω)
      (r ∘ toUV n) (φ ∘ toUV n))
    (hmargin : ∀ v ∈ Icc (u / 2) 0,
      d ≤ r (u, b0Vchart n v) ∧ r (u, b0Vchart n v) ≤ r (u, V₀) - d)
    {v : ℝ} (hv : v ∈ Ico (u / 2) 0)
    (hpos : 0 < partialV (b0P n u V₀) r (u, b0Vchart n v)) :
    backgroundConeData n u V₀ r φ (r (u, b0Vchart n v)) = φ (u, b0Vchart n v) ∨
      ∃ W ∈ Ioo 0 V₀, r (u, W) < 0 := by
  have hchart0 : b0Vchart n 0 = 0 := by
    unfold b0Vchart
    rw [abs_zero, Real.zero_rpow (chartExp_pos hn).ne', neg_zero]
  have hzero := (hmargin 0 ⟨by linarith, le_rfl⟩).1
  rw [hchart0] at hzero
  have hvu : u ≤ v := by linarith [hv.1]
  have hV : b0Vchart n v ∈ Icc (b0VGamma n u) 0 :=
    ⟨(b0Vchart_le_iff hn hu hv.2).2 hvu, (b0Vchart_neg hv.2).le⟩
  have hend : r (u, b0Vchart n v) < r (u, V₀) :=
    (hmargin v ⟨hv.1, hv.2.le⟩).2.trans_lt (sub_lt_self _ hd)
  exact background_pullback_or_negative hn hu hV₀ hsol hcenter
    (hd.le.trans hzero) hV hpos hend

/-- A given CIN background has a positive exterior cutoff on which its
whole-cone inverse is regular. The cutoff is chosen using the slope of
that background at the seam. -/
theorem cin_background_on_shortened_cone
    {n : ℕ} (hn : 1 ≤ n) {Λ u V₀ : ℝ} (hu : u < 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n u V₀) Ω r φ)
    (hcenter : HasCenterData (b0D u) F (B0x287.paperLapse n Ω)
      (r ∘ toUV n) (φ ∘ toUV n))
    (hr₀ : 0 < r (u, 0)) (hs₀ : 0 < partialV (b0P n u V₀) r (u, 0)) :
    ∃ Vstar ∈ Ioc 0 V₀, ∀ W ∈ Ioc 0 Vstar,
      let I := Icc (b0VGamma n u) W
      let J := Icc 0 (r (u, W))
      let f := backgroundConeData n u W r φ
      StrictMonoOn (fun V => r (u, V)) I ∧ ContDiffOn ℝ 3 f J ∧
        ∀ V ∈ I, f (r (u, V)) = φ (u, V) := by
  let P := b0P n u V₀
  let a := b0VGamma n u
  let slope := fun V => partialV P r (u, V)
  have ha : a < 0 := b0Vchart_neg hu
  have hmap (b : ℝ) (hb : b ≤ V₀) :
      MapsTo (fun V : ℝ => (u, V)) (Icc a b) P :=
    fun _ hV => ⟨le_rfl, hu, hV.1, hV.2.trans hb⟩
  have hsCont : ContinuousOn slope (Icc a V₀) :=
    (Calc.contDiffOn_partialV (n := 1) hsol.2.1
      (hsol.2.2.2.1.of_le (by norm_num))).continuousOn.comp
      (by fun_prop) (hmap V₀ le_rfl)
  have hNear : {V | 0 < slope V} ∈ 𝓝[Icc a V₀] (0 : ℝ) :=
    (hsCont 0 ⟨ha.le, hV₀.le⟩).tendsto (Ioi_mem_nhds hs₀)
  obtain ⟨δ, hδ, hδpos⟩ := Metric.mem_nhdsWithin_iff.mp hNear
  let Vstar := min V₀ (δ / 2)
  have hstar : Vstar ∈ Ioc 0 V₀ := ⟨lt_min hV₀ (by positivity), min_le_left _ _⟩
  refine ⟨Vstar, hstar, ?_⟩
  intro W hW I J f
  have hWV : W ≤ V₀ := hW.2.trans hstar.2
  have hsl (V : ℝ) (hV : V ∈ I) : 0 < slope V := by
    rcases le_or_gt V 0 with hV₀' | hV₀'
    · exact background_slope_pos_on_negative_cone hn hu hV₀ hsol hcenter hr₀.le hs₀
        ⟨hV.1, hV₀'⟩
    · apply hδpos
      refine ⟨?_, hV.1, hV.2.trans hWV⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hV₀']
      exact (hV.2.trans (hW.2.trans (min_le_right _ _))).trans_lt (by linarith)
  let R := fun V => 2 * r (u, V)
  have hab : a < W := ha.trans hW.1
  have hR : ContDiffOn ℝ 4 R I :=
    contDiffOn_const.mul (hsol.2.2.2.1.comp (by fun_prop) (hmap W hWV))
  have hRD (V : ℝ) (hV : V ∈ I) : 0 < derivWithin R I V := by
    have hd := cone_derivative (hmap W hWV)
      (hsol.2.2.2.1.differentiableOn (by norm_num)) hV
    rw [(hd.const_mul 2).derivWithin (uniqueDiffOn_Icc hab _ hV)]
    exact mul_pos (by norm_num) (hsl V hV)
  have hDiff := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    (m := 4) ordConnected_Icc
    (⟨a, ⟨le_rfl, hab.le⟩, W, ⟨hab.le, le_rfl⟩, hab.ne⟩) hR (by norm_num) hRD
  have hinc : StrictMonoOn (fun V => r (u, V)) I := by
    intro x hx y hy hxy
    have hh := hDiff.strictMonoOn hx hy hxy
    dsimp only [R] at hh
    linarith
  have hcenterRadius : r (u, a) = 0 :=
    (hcenter.1 (u, u) ⟨le_rfl, le_rfl, hu⟩).2.mpr rfl
  have himg : R '' I = Icc 0 (2 * r (u, W)) := by
    rw [hR.continuousOn.image_Icc_of_monotoneOn hab.le hDiff.strictMonoOn.monotoneOn]
    simp only [R, hcenterRadius, mul_zero]
  have hscale : MapsTo (fun ρ : ℝ => 2 * ρ) J (R '' I) := by
    rw [himg]
    exact fun ρ hρ => ⟨mul_nonneg (by norm_num) hρ.1, by linarith only [hρ.2]⟩
  have hφ : ContDiffOn ℝ 3 (fun V => φ (u, V)) I :=
    hsol.2.2.2.2.1.comp (by fun_prop) (hmap W hWV)
  have hInv : ContDiffOn ℝ 3 (Function.invFunOn R I) (R '' I) :=
    hDiff.contDiffOn_inv.of_le (by norm_num)
  have hf : ContDiffOn ℝ 3 f J :=
    (hφ.comp hInv (surjOn_image R I).mapsTo_invFunOn).comp
      (contDiffOn_const.mul contDiffOn_id) hscale
  exact ⟨hinc, hf, fun _ hV => backgroundConeData_at_radius hinc hV⟩

/-- If the full-cone scalar differs from its paired value, the very
preimage chosen by the full-cone inverse lies beyond the interval of
strict increase supplied by the seam slope. -/
theorem cin_background_inverse_branch
    {n : ℕ} (hn : 1 ≤ n) {Λ u V₀ : ℝ} (hu : u < 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n u V₀) Ω r φ)
    (hcenter : HasCenterData (b0D u) F (B0x287.paperLapse n Ω)
      (r ∘ toUV n) (φ ∘ toUV n))
    (hr₀ : 0 < r (u, 0)) (hs₀ : 0 < partialV (b0P n u V₀) r (u, 0)) :
    ∃ Vstar ∈ Ioc 0 V₀, ∀ V ∈ Icc (b0VGamma n u) 0,
      let Z := Function.invFunOn (fun W => 2 * r (u, W))
        (Icc (b0VGamma n u) V₀) (2 * r (u, V))
      Z = V ∨ (Z ∈ Ioc Vstar V₀ ∧ r (u, Z) = r (u, V)) := by
  obtain ⟨Vstar, hstar, hcones⟩ :=
    cin_background_on_shortened_cone hn hu hV₀ hsol hcenter hr₀ hs₀
  have hinc := (hcones Vstar ⟨hstar.1, le_rfl⟩).1
  refine ⟨Vstar, hstar, ?_⟩
  intro V hV Z
  have hVshort : V ∈ Icc (b0VGamma n u) Vstar := ⟨hV.1, hV.2.trans hstar.1.le⟩
  have hZ : Z ∈ Icc (b0VGamma n u) V₀ ∧ 2 * r (u, Z) = 2 * r (u, V) :=
    Function.invFunOn_pos ⟨V, ⟨hV.1, hV.2.trans hV₀.le⟩, rfl⟩
  have hrZ : r (u, Z) = r (u, V) := by linarith only [hZ.2]
  rcases le_or_gt Z Vstar with hZshort | hZext
  · exact Or.inl (hinc.injOn ⟨hZ.1.1, hZshort⟩ hVshort hrZ)
  · exact Or.inr ⟨⟨hZext, hZ.1.2⟩, hrZ⟩

/-- If the full-cone scalar pullback fails anywhere before or at the seam,
every radius from zero through the seam radius has two exterior preimages
beyond the initial interval of strict increase. The two preimages straddle
the same point of negative radius. -/
theorem cin_background_pullback_or_two_exterior_preimages
    {n : ℕ} (hn : 1 ≤ n) {Λ u V₀ : ℝ} (hu : u < 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n u V₀) Ω r φ)
    (hcenter : HasCenterData (b0D u) F (B0x287.paperLapse n Ω)
      (r ∘ toUV n) (φ ∘ toUV n))
    (hr₀ : 0 < r (u, 0)) (hs₀ : 0 < partialV (b0P n u V₀) r (u, 0))
    (hEnd : r (u, 0) < r (u, V₀)) :
    ∃ W ∈ Ioc 0 V₀,
      (∀ V ∈ Icc (b0VGamma n u) 0,
        backgroundConeData n u V₀ r φ (r (u, V)) = φ (u, V)) ∨
      ∃ Z ∈ Ioo W V₀, r (u, Z) < 0 ∧
        ∀ ρ ∈ Icc 0 (r (u, 0)),
          ∃ V₁ ∈ Ioo W Z, ∃ V₂ ∈ Ioo Z V₀, r (u, V₁) = ρ ∧ r (u, V₂) = ρ := by
  obtain ⟨W, hW, hcones⟩ := cin_background_on_shortened_cone hn hu hV₀ hsol hcenter hr₀ hs₀
  have hinc := (hcones W ⟨hW.1, le_rfl⟩).1
  have ha : b0VGamma n u < 0 := b0Vchart_neg hu
  have h0 : (0 : ℝ) ∈ Icc (b0VGamma n u) W := ⟨ha.le, hW.1.le⟩
  have hWrad : r (u, 0) < r (u, W) := hinc h0 ⟨ha.le.trans hW.1.le, le_rfl⟩ hW.1
  refine ⟨W, hW, ?_⟩
  by_cases hneg : ∃ Z ∈ Ioo 0 V₀, r (u, Z) < 0
  · obtain ⟨Z, hZ, hZneg⟩ := hneg
    have hWZ : W < Z := by
      by_contra! hZW
      exact (hr₀.trans_le (hinc.monotoneOn h0 ⟨ha.le.trans hZ.1.le, hZW⟩ hZ.1.le)).not_gt hZneg
    have hcont : ContinuousOn (fun V => r (u, V)) (Icc W V₀) :=
      hsol.2.2.2.1.continuousOn.comp (by fun_prop)
        (fun V hV => ⟨le_rfl, hu, ha.le.trans (hW.1.le.trans hV.1), hV.2⟩)
    refine Or.inr ⟨Z, ⟨hWZ, hZ.2⟩, hZneg, ?_⟩
    intro ρ hρ
    have hlow := hZneg.trans_le hρ.1
    have hhiW := hρ.2.trans_lt hWrad
    have hhiV := hρ.2.trans_lt hEnd
    obtain ⟨V₁, hV₁, hEq₁⟩ := intermediate_value_Icc' hWZ.le
      (hcont.mono (Icc_subset_Icc le_rfl hZ.2.le)) (show ρ ∈ Icc (r (u, Z)) (r (u, W)) from
        ⟨hlow.le, hhiW.le⟩)
    obtain ⟨V₂, hV₂, hEq₂⟩ := intermediate_value_Icc hZ.2.le
      (hcont.mono (Icc_subset_Icc hWZ.le le_rfl)) (show ρ ∈ Icc (r (u, Z)) (r (u, V₀)) from
        ⟨hlow.le, hhiV.le⟩)
    refine ⟨V₁, ⟨lt_of_le_of_ne hV₁.1 ?_, lt_of_le_of_ne hV₁.2 ?_⟩,
      V₂, ⟨lt_of_le_of_ne hV₂.1 ?_, lt_of_le_of_ne hV₂.2 ?_⟩, hEq₁, hEq₂⟩
    · rintro rfl
      exact hhiW.ne hEq₁.symm
    · rintro rfl
      exact hlow.ne hEq₁
    · rintro rfl
      exact hlow.ne hEq₂
    · rintro rfl
      exact hhiV.ne hEq₂.symm
  · apply Or.inl
    intro V hV
    have hVr : r (u, V) ≤ r (u, 0) :=
      hinc.monotoneOn ⟨hV.1, hV.2.trans hW.1.le⟩ h0 hV.2
    have hpos := background_slope_pos_on_negative_cone hn hu hV₀ hsol hcenter hr₀.le hs₀ hV
    exact (background_pullback_or_negative hn hu hV₀ hsol hcenter hr₀.le hV hpos
      (hVr.trans_lt hEnd)).resolve_right hneg

private theorem background_domain_subset_closure_interior {n : ℕ} (hn : 1 ≤ n)
    {u V₀ : ℝ} (hu : u < 0) (hV₀ : 0 < V₀) :
    b0P n u V₀ ⊆ closure (interior (b0P n u V₀)) := by
  let a := b0VGamma n
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, a p.1 + (V₀ - a p.1) * p.2)
  let Q := Ioo u 0 ×ˢ Ioo (0 : ℝ) 1
  have ha : Continuous a := (continuous_abs.rpow_const (fun _ => Or.inr (chartExp_pos hn).le)).neg
  have hF : Continuous F :=
    continuous_fst.prodMk ((ha.comp continuous_fst).add
      ((continuous_const.sub (ha.comp continuous_fst)).mul continuous_snd))
  let G := {p : ℝ × ℝ | u < p.1 ∧ p.1 < 0 ∧ a p.1 < p.2 ∧ p.2 < V₀}
  have hopen : IsOpen G :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt (ha.comp continuous_fst) continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)))
  have hG : G ⊆ b0P n u V₀ := fun p hp => by
    change u < p.1 ∧ p.1 < 0 ∧ a p.1 < p.2 ∧ p.2 < V₀ at hp
    exact ⟨hp.1.le, hp.2.1, hp.2.2.1.le, hp.2.2.2.le⟩
  have himage : F '' Q ⊆ interior (b0P n u V₀) := by
    refine Subset.trans ?_ (interior_maximal hG hopen)
    rintro _ ⟨p, hp, rfl⟩
    have hp' : p.1 ∈ Ioo u 0 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := hp
    have hd : 0 < V₀ - a p.1 := sub_pos.mpr ((b0Vchart_neg hp'.1.2).trans hV₀)
    exact ⟨hp'.1.1, hp'.1.2, lt_add_of_pos_right _ (mul_pos hd hp'.2.1),
      by dsimp [F]; nlinarith [mul_pos hd (sub_pos.mpr hp'.2.2)]⟩
  intro p hp
  have hp' : u ≤ p.1 ∧ p.1 < 0 ∧ a p.1 ≤ p.2 ∧ p.2 ≤ V₀ := hp
  have hd : 0 < V₀ - a p.1 := sub_pos.mpr ((b0Vchart_neg hp'.2.1).trans hV₀)
  let t := (p.2 - a p.1) / (V₀ - a p.1)
  have ht : t ∈ Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hp'.2.2.1) hd.le,
    (div_le_one hd).mpr (sub_le_sub_right hp'.2.2.2 _)⟩
  have hpre : (p.1, t) ∈ closure Q := by
    simp only [Q, closure_prod_eq, closure_Ioo hu.ne, closure_Ioo zero_ne_one]
    exact ⟨⟨hp'.1, hp'.2.1.le⟩, ht⟩
  have heq : F (p.1, t) = p := by
    refine Prod.ext ?_ ?_
    · rfl
    change a p.1 + (V₀ - a p.1) * ((p.2 - a p.1) / (V₀ - a p.1)) = p.2
    rw [mul_comm (V₀ - a p.1), div_mul_cancel₀ _ hd.ne']
    ring
  exact closure_mono himage (image_closure_subset_closure_image hF ⟨_, hpre, heq⟩)

private theorem background_center_incoming_slope {n : ℕ} (hn : 4 ≤ n)
    {Λ u V₀ : ℝ} (hu : u < 0) (hV₀ : 0 < V₀) {Ω r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n u V₀) Ω r φ)
    (hcenter : HasCenterData (b0D u) F (B0x287.paperLapse n Ω)
      (r ∘ toUV n) (φ ∘ toUV n)) :
    partialU (b0P n u V₀) r (u, b0VGamma n u) = -(1 / 2) := by
  let P := b0P n u V₀
  let a := b0VGamma n
  let p := (u, a u)
  have hp : p ∈ P := ⟨le_rfl, hu, le_rfl, (b0Vchart_neg hu).le.trans hV₀.le⟩
  have huI : u ∈ Ico u 0 := ⟨le_rfl, hu⟩
  have hdiag : MapsTo (fun t => (t, a t)) (Ico u 0) P := fun t ht =>
    ⟨ht.1, ht.2, le_rfl, (b0Vchart_neg ht.2).le.trans hV₀.le⟩
  have hdiff := (hsol.2.2.2.1.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  obtain ⟨hJ, hChart, hJac⟩ := CovRootA.centreChartJacobian hn hu
  have hpath := (hasDerivWithinAt_id u (Ico u 0)).prodMk hChart.hasDerivWithinAt
  have hr : HasDerivWithinAt (fun t => r (t, a t))
      (fderivWithin ℝ r P p (1, deriv a u)) (Ico u 0) u :=
    hdiff.comp_hasDerivWithinAt u hpath hdiag
  have hr0 : HasDerivWithinAt (fun t => r (t, a t)) 0 (Ico u 0) u := by
    apply (hasDerivWithinAt_const u (Ico u 0) (0 : ℝ)).congr
    · intro t ht
      exact (hcenter.1 (t, t) ⟨ht.1, le_rfl, ht.2⟩).2.mpr rfl
    · exact (hcenter.1 (u, u) ⟨le_rfl, le_rfl, hu⟩).2.mpr rfl
  have huniq := uniqueDiffOn_Ico u 0 u huI
  have hsum := (hr.derivWithin huniq).symm.trans (hr0.derivWithin huniq)
  have he : ((1, deriv a u) : ℝ × ℝ) = (1, 0) + deriv a u • (0, 1) := by
    ext <;> simp
  rw [he, map_add, map_smul] at hsum
  change partialU P r p + deriv a u * partialV P r p = 0 at hsum
  have hs := (B0ChainB.paperChart_solutionAndPartialV hn hu hV₀ hsol).2 (u, u)
    ⟨le_rfl, le_rfl, hu⟩
  have hc := (hcenter.2 (u, u) ⟨le_rfl, le_rfl, hu⟩ rfl).1
  have hv : 1 / 2 = partialV P r p / (2 * (n : ℝ) * |a u| ^ (2 * (n : ℝ) - 1)) :=
    hc.symm.trans hs
  change (2 * (n : ℝ) * |a u| ^ (2 * (n : ℝ) - 1)) * deriv a u = 1 at hJac
  have hscaled : deriv a u * partialV P r p = 1 / 2 := by
    rw [← (eq_div_iff hJ.ne').mp hv]
    calc
      _ = (1 / 2) * ((2 * (n : ℝ) * |a u| ^ (2 * (n : ℝ) - 1)) * deriv a u) := by ring
      _ = _ := by rw [hJac, mul_one]
  rw [hscaled] at hsum
  linarith only [hsum]

/-- If a CIN background becomes negative on the incoming cone, it first reaches
an exterior zero with both null radius derivatives strictly negative. Its
Hawking mass there exceeds one. -/
theorem cin_exterior_first_zero_is_trapped {n : ℕ} (hn : 4 ≤ n)
    {Λ u V₀ : ℝ} (hΛ : Λ < 0) (hu : u < 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n u V₀) Ω r φ)
    (hcenter : HasCenterData (b0D u) F (B0x287.paperLapse n Ω)
      (r ∘ toUV n) (φ ∘ toUV n))
    (hr₀ : 0 < r (u, 0)) (hneg : ∃ V ∈ Ioo 0 V₀, r (u, V) < 0) :
    let P := b0P n u V₀
    ∃ Z ∈ Ioo 0 V₀, (∀ V ∈ Ico 0 Z, 0 < r (u, V)) ∧ r (u, Z) = 0 ∧
      partialU P r (u, Z) < 0 ∧ partialV P r (u, Z) < 0 ∧
      1 < hawkingMass Λ P Ω r (u, Z) := by
  intro P
  obtain ⟨W, hW, hrW⟩ := hneg
  let a := b0VGamma n u
  have ha : a < 0 := b0Vchart_neg hu
  have hmap {b : ℝ} (hb : b ≤ V₀) : MapsTo (fun V => (u, V)) (Icc a b) P :=
    fun V hV => ⟨le_rfl, hu, hV.1, hV.2.trans hb⟩
  have hmap₀ {b : ℝ} (hb : b ≤ V₀) : MapsTo (fun V => (u, V)) (Icc 0 b) P :=
    (hmap hb).mono (Icc_subset_Icc ha.le le_rfl) (Subset.rfl)
  have hcont : ContinuousOn (fun V => r (u, V)) (Icc 0 W) :=
    hsol.2.2.2.1.continuousOn.comp (by fun_prop) (hmap₀ hW.2.le)
  let zeros := Icc 0 W ∩ (fun V => r (u, V)) ⁻¹' {0}
  have hcompact : IsCompact zeros := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hnonempty : zeros.Nonempty := intermediate_value_Icc' hW.1.le hcont
    (show (0 : ℝ) ∈ Icc (r (u, W)) (r (u, 0)) from ⟨hrW.le, hr₀.le⟩)
  obtain ⟨Z, ⟨hZ, hrZ⟩, hmin⟩ := hcompact.exists_isMinOn hnonempty continuousOn_id
  have hz : r (u, Z) = 0 := hrZ
  have hz₀ : 0 < Z := lt_of_le_of_ne hZ.1 (fun he => hr₀.ne' (he ▸ hz))
  have hzW : Z < W := lt_of_le_of_ne hZ.2 (fun he => hrW.ne (he ▸ hz))
  have hzV := hzW.trans hW.2
  have hpositive (V : ℝ) (hV : V ∈ Ico 0 Z) : 0 < r (u, V) := by
    by_contra! hnr
    obtain ⟨S, hS, hSr⟩ := intermediate_value_Icc' hV.1
      (hcont.mono (Icc_subset_Icc le_rfl (hV.2.le.trans hZ.2)))
      (show (0 : ℝ) ∈ Icc (r (u, V)) (r (u, 0)) from ⟨hnr, hr₀.le⟩)
    have hminS : Z ≤ S := hmin ⟨⟨hS.1, hS.2.trans (hV.2.le.trans hZ.2)⟩, hSr⟩
    exact hV.2.not_ge (hminS.trans hS.2)
  have hr_nonneg (V : ℝ) (hV : V ∈ Icc a Z) : 0 ≤ r (u, V) := by
    rcases le_or_gt V 0 with hVneg | hVpos
    · exact background_radius_nonneg_on_negative_cone (by omega) hu hcenter hr₀.le ⟨hV.1, hVneg⟩
    · rcases lt_or_eq_of_le hV.2 with hVlt | rfl
      · exact (hpositive V ⟨hVpos.le, hVlt⟩).le
      · exact hz.ge
  have hUdiff := Calc.contDiffOn_partialU (n := 1) hsol.2.1
    (hsol.2.2.2.1.of_le (by norm_num))
  have hUder (V : ℝ) (hV : V ∈ Icc a Z) :=
    cone_derivative (hmap hzV.le) (hUdiff.differentiableOn one_ne_zero) hV
  have hUanti : AntitoneOn (fun V => partialU P r (u, V)) (Icc a Z) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun V hV => (hUder V hV).continuousWithinAt)
      (fun V hV => (hUder V (interior_subset hV)).mono interior_subset) ?_
    intro V hV
    have hq := hmap hzV.le (interior_subset hV)
    rw [Calc.partialV_partialU_comm hsol.2.1
      (background_domain_subset_closure_interior (by omega) hu hV₀)
      (hsol.2.2.2.1.of_le (by norm_num)) hq]
    have hrhs : Λ * Ω (u, V) * r (u, V) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hΛ.le (hsol.2.2.2.2.2.1 _ hq).le)
      (hr_nonneg V (interior_subset hV))
    linarith only [(hsol.2.2.2.2.2.2 _ hq).2.1, hrhs]
  have hUneg : partialU P r (u, Z) < 0 := by
    have haz := ha.le.trans hz₀.le
    have hbound : partialU P r (u, Z) ≤ partialU P r (u, a) :=
      hUanti (left_mem_Icc.mpr haz) (right_mem_Icc.mpr haz) haz
    exact (hbound.trans_eq (background_center_incoming_slope hn hu hV₀ hsol hcenter)).trans_lt
      (by norm_num)
  have hVneg : partialV P r (u, Z) < 0 := by
    by_contra! hVs
    let g := fun V => (Ω (u, V))⁻¹ * partialV P r (u, V)
    have hΩ (V : ℝ) (hV : V ∈ Icc 0 Z) : 0 < Ω (u, V) :=
      hsol.2.2.2.2.2.1 _ (hmap₀ hzV.le hV)
    have hgZ : 0 ≤ g Z := mul_nonneg (inv_pos.mpr (hΩ Z ⟨hz₀.le, le_rfl⟩)).le hVs
    have hanti := cone_normalized_slope_antitone hsol (hmap₀ hzV.le)
      (fun V hV => hr_nonneg V ⟨ha.le.trans hV.1, hV.2⟩)
    have hder (V : ℝ) (hV : V ∈ Icc 0 Z) := cone_derivative (hmap₀ hzV.le)
      (hsol.2.2.2.1.differentiableOn (by norm_num)) hV
    have hmono : MonotoneOn (fun V => r (u, V)) (Icc 0 Z) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun V hV => (hder V hV).continuousWithinAt)
        (fun V hV => (hder V (interior_subset hV)).mono interior_subset) ?_
      intro V hV
      have hVi := interior_subset hV
      have hg : 0 ≤ g V := hgZ.trans (hanti hVi ⟨hz₀.le, le_rfl⟩ hVi.2)
      exact nonneg_of_mul_nonneg_right hg (inv_pos.mpr (hΩ V hVi))
    exact hr₀.not_ge (hz ▸ hmono ⟨le_rfl, hz₀.le⟩ ⟨hz₀.le, le_rfl⟩ hz₀.le)
  refine ⟨Z, ⟨hz₀, hzV⟩, hpositive, hz, hUneg, hVneg, ?_⟩
  have hΩ := hsol.2.2.2.2.2.1 _ (hmap₀ hzV.le (right_mem_Icc.mpr hz₀.le))
  have hprod := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (inv_pos.mpr hΩ))
    (mul_pos_of_neg_of_neg hUneg hVneg)
  unfold hawkingMass
  rw [hz]
  linarith only [show 0 < 4 * (Ω (u, Z))⁻¹ * partialU P r (u, Z) * partialV P r (u, Z) by
    simpa only [mul_assoc] using hprod]

/-- Failure of the full-width CIN pullback forces a trapped exterior zero of
radius with Hawking mass greater than one on that same cone. -/
theorem cin_background_pullback_or_trapped_zero {n : ℕ} (hn : 4 ≤ n)
    {Λ u V₀ d : ℝ} (hΛ : Λ < 0) (hu : u < 0) (hV₀ : 0 < V₀) (hd : 0 < d)
    {Ω r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n u V₀) Ω r φ)
    (hcenter : HasCenterData (b0D u) F (B0x287.paperLapse n Ω)
      (r ∘ toUV n) (φ ∘ toUV n))
    (hmargin : ∀ v ∈ Icc (u / 2) 0,
      d ≤ r (u, b0Vchart n v) ∧ r (u, b0Vchart n v) ≤ r (u, V₀) - d)
    (hpos : ∀ v ∈ Icc (u / 2) 0, 0 < partialV (b0P n u V₀) r (u, b0Vchart n v)) :
    (∀ v ∈ Ico (u / 2) 0,
      backgroundConeData n u V₀ r φ (r (u, b0Vchart n v)) = φ (u, b0Vchart n v)) ∨
    ∃ Z ∈ Ioo 0 V₀, (∀ V ∈ Ico 0 Z, 0 < r (u, V)) ∧ r (u, Z) = 0 ∧
      partialU (b0P n u V₀) r (u, Z) < 0 ∧ partialV (b0P n u V₀) r (u, Z) < 0 ∧
      1 < hawkingMass Λ (b0P n u V₀) Ω r (u, Z) := by
  by_cases h : ∃ V ∈ Ioo 0 V₀, r (u, V) < 0
  · have hchart0 : b0Vchart n 0 = 0 := by
      unfold b0Vchart
      rw [abs_zero, Real.zero_rpow (chartExp_pos (by omega : 1 ≤ n)).ne', neg_zero]
    have hr₀ := hd.trans_le (hmargin 0 ⟨by linarith, le_rfl⟩).1
    rw [hchart0] at hr₀
    exact Or.inr (cin_exterior_first_zero_is_trapped hn hΛ hu hV₀ hsol hcenter hr₀ h)
  · left
    intro v hv
    exact (cin_background_pullback_or_negative (by omega) hu hV₀ hd hsol hcenter hmargin hv
      (hpos v ⟨hv.1, hv.2.le⟩)).resolve_right h

end CriticalCollapse.Cond
