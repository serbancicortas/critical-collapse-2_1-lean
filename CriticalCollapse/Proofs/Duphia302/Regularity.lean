module

public import Mathlib
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section3.ZC
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.CurveC
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.ThetaA
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.Rii153.RegionGeometry
public import CriticalCollapse.Proofs.Rii295.ScalarApprox
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Proofs.Rii283.ScalarRegularity

@[expose] public section

/-!
# `C²` regularity and mixed-partial symmetry of `φ_a` on `ℛ^II`

Infrastructure for graph node `P:dv-phi-a-leading-asymptotic#du-phi-a-asymptotic`
(`source/amendments/main-2026-12-04.tex`, L.1468).

When `θ_𝒞` is `C¹` on `[v_𝒞(u_in), 0)` and `φ_𝒞` is `C²` on `[u_in, 0)`, the approximate
scalar field `CriticalCollapse.phiA c Λ θ_𝒞 φ_𝒞` is `C²` on `ℛ^II = regionII c Λ uIn`,
so its within-domain mixed partials `∂_v ∂_u φ_a` and `∂_u ∂_v φ_a` agree on `ℛ^II` and
`∂_u φ_a` satisfies the Fundamental Theorem of Calculus along outgoing segments `[v_𝒞(u), v]`.
-/

namespace CriticalCollapse.Duphia302

open Set MeasureTheory Filter Topology
open scoped ContDiff

/-! ### Left extensions of `C¹` and `C²` functions from `[a, 0)` to `(-∞, 0)` -/

private noncomputable def c1LeftExt (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < a then f a + derivWithin f (Ico a 0) a * (t - a) else f t

private lemma c1LeftExt_contDiffOn {a : ℝ} (ha : a < 0) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ico a 0)) :
    ContDiffOn ℝ 1 (c1LeftExt a f) (Iio 0) ∧ EqOn (c1LeftExt a f) f (Ico a 0) := by
  have heq : EqOn (c1LeftExt a f) f (Ico a 0) := fun t ht => by
    simp only [c1LeftExt, ite_eq_right_iff]
    intro hlt
    exact False.elim ((not_lt_of_ge ht.1) hlt)
  let d₀ := derivWithin f (Ico a 0) a
  let f' : ℝ → ℝ := fun t => if t < a then d₀ else derivWithin f (Ico a 0) t
  have hf_deriv : ∀ t ∈ Ico a 0, HasDerivWithinAt f (derivWithin f (Ico a 0) t) (Ico a 0) t :=
    fun t ht => ((hf.differentiableOn (by norm_num)) t ht).hasDerivWithinAt
  have hdc_right : ContinuousOn (derivWithin f (Ico a 0)) (Ico a 0) :=
    (hf.continuousOn_fderivWithin (uniqueDiffOn_Ico a 0) le_rfl).clm_apply continuousOn_const
  have hf'_cont : ContinuousOn f' (Iio 0) := by
    intro t ht
    rcases lt_trichotomy t a with hlt | hteq | hgt
    · have hev : f' =ᶠ[𝓝[Iio 0] t] fun _ => d₀ := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
        have hs' : s < a := hs
        simp [f', hs']
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [f', hlt])
    · subst hteq
      have hc_left : ContinuousWithinAt f' (Iic t ∩ Iio 0) t := by
        have he : EqOn f' (fun _ => d₀) (Iic t ∩ Iio 0) := by
          intro s hs
          rcases eq_or_lt_of_le hs.1 with rfl | hs_lt
          · simp [f', d₀]
          · simp [f', hs_lt]
        exact continuousWithinAt_const.congr he (by simp [f', d₀])
      have hc_right : ContinuousWithinAt f' (Ico t 0) t := by
        have he : EqOn f' (derivWithin f (Ico t 0)) (Ico t 0) := fun s hs => by
          simp [f', not_lt_of_ge hs.1]
        exact (hdc_right t ⟨le_rfl, ha⟩).congr he (by simp [f', d₀])
      have hmem : (Iic t ∩ Iio 0) ∪ Ico t 0 = Iio 0 := by
        ext s
        simp only [mem_union, mem_inter_iff, mem_Iic, mem_Iio, mem_Ico]
        constructor
        · rintro (⟨_, hs0⟩ | ⟨_, hs0⟩) <;> exact hs0
        · intro hs0
          rcases le_or_gt t s with h | h
          · exact Or.inr ⟨h, hs0⟩
          · exact Or.inl ⟨h.le, hs0⟩
      rw [← hmem]
      exact hc_left.union hc_right
    · have hmem : Ico a 0 ∈ 𝓝[Iio 0] t :=
        nhdsWithin_le_nhds (Ico_mem_nhds hgt ht)
      have hc := (hdc_right t ⟨hgt.le, ht⟩).mono_of_mem_nhdsWithin hmem
      refine hc.congr_of_eventuallyEq ?_ (by simp [f', not_lt_of_gt hgt])
      filter_upwards [hmem] with s hs
      simp [f', not_lt_of_ge hs.1]
  have hderiv : ∀ t ∈ Iio 0, HasDerivAt (c1LeftExt a f) (f' t) t := by
    intro t ht
    rcases lt_trichotomy t a with hlt | hteq | hgt
    · have hlin : HasDerivAt (fun s => f a + d₀ * (s - a)) d₀ t := by
        have h1 := ((hasDerivAt_id t).sub_const a).const_mul d₀
        simpa using h1.const_add (f a)
      have hev : (fun s => f a + d₀ * (s - a)) =ᶠ[𝓝 t] c1LeftExt a f := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        have hs' : s < a := hs
        simp [c1LeftExt, hs', d₀]
      simpa [f', hlt] using hlin.congr_of_eventuallyEq hev.symm
    · subst hteq
      have hleft : HasDerivWithinAt (c1LeftExt t f) d₀ (Iic t) t := by
        have hlin : HasDerivWithinAt (fun s => f t + d₀ * (s - t)) d₀ (Iic t) t := by
          have h1 := (((hasDerivAt_id t).sub_const t).const_mul d₀).hasDerivWithinAt (s := Iic t)
          simpa using h1.const_add (f t)
        refine hlin.congr_of_mem (fun s hs => ?_) le_rfl
        rcases eq_or_lt_of_le hs with rfl | hs_lt
        · simp [c1LeftExt]
        · dsimp [c1LeftExt, d₀]
          simp [hs_lt]
      have hright : HasDerivWithinAt (c1LeftExt t f) d₀ (Ici t) t := by
        have hr := hf_deriv t ⟨le_rfl, ha⟩
        have hmem : Ico t 0 ∈ 𝓝[Ici t] t := by
          rw [mem_nhdsWithin]
          exact ⟨Iio 0, isOpen_Iio, ha, fun s hs => ⟨hs.2, hs.1⟩⟩
        have hr' := hr.mono_of_mem_nhdsWithin hmem
        refine hr'.congr_of_eventuallyEq ?_ (by simp [c1LeftExt])
        filter_upwards [hmem] with s hs
        exact heq hs
      have hfull := hleft.union hright
      rw [Iic_union_Ici] at hfull
      simpa [f', d₀, hasDerivWithinAt_univ] using hfull
    · have hmem : Ico a 0 ∈ 𝓝 t := Ico_mem_nhds hgt ht
      have hr := (hf_deriv t ⟨hgt.le, ht⟩).hasDerivAt hmem
      have hev : f =ᶠ[𝓝 t] c1LeftExt a f := by
        filter_upwards [hmem] with s hs
        exact (heq hs).symm
      simpa [f', not_lt_of_gt hgt] using hr.congr_of_eventuallyEq hev.symm
  refine ⟨?_, heq⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin isOpen_Iio.uniqueDiffOn]
  refine ⟨fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hf'_cont.congr (fun t ht =>
    (hderiv t ht).hasDerivWithinAt.derivWithin (isOpen_Iio.uniqueDiffWithinAt ht))

private noncomputable def c2LeftExt (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < a then
    f a + derivWithin f (Ico a 0) a * (t - a) +
      (derivWithin (derivWithin f (Ico a 0)) (Ico a 0) a / 2) * (t - a) ^ 2
  else f t

private lemma c2LeftExt_contDiffOn {a : ℝ} (ha : a < 0) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ico a 0)) :
    ContDiffOn ℝ 2 (c2LeftExt a f) (Iio 0) ∧ EqOn (c2LeftExt a f) f (Ico a 0) := by
  have heq : EqOn (c2LeftExt a f) f (Ico a 0) := fun t ht => by
    simp only [c2LeftExt, ite_eq_right_iff]
    intro hlt
    exact False.elim ((not_lt_of_ge ht.1) hlt)
  let g : ℝ → ℝ := derivWithin f (Ico a 0)
  have hg_sm : ContDiffOn ℝ 1 g (Ico a 0) := by
    have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ f (Ico a 0)) (Ico a 0) :=
      hf.fderivWithin (uniqueDiffOn_Ico a 0) (by norm_num)
    exact hfd.clm_apply contDiffOn_const
  obtain ⟨hgE_sm, hgE_eq⟩ := c1LeftExt_contDiffOn ha hg_sm
  let d₀ := g a
  let d₁ := derivWithin g (Ico a 0) a
  have hf_deriv : ∀ t ∈ Ico a 0, HasDerivWithinAt f (g t) (Ico a 0) t :=
    fun t ht => ((hf.differentiableOn (by norm_num)) t ht).hasDerivWithinAt
  have hderiv : ∀ t ∈ Iio 0, HasDerivAt (c2LeftExt a f) (c1LeftExt a g t) t := by
    intro t ht
    rcases lt_trichotomy t a with hlt | hteq | hgt
    · have hpoly : HasDerivAt
          (fun s => f a + d₀ * (s - a) + (d₁ / 2) * (s - a) ^ 2)
          (d₀ + d₁ * (t - a)) t := by
        have h1 : HasDerivAt (fun s => f a + d₀ * (s - a)) d₀ t := by
          simpa using (((hasDerivAt_id t).sub_const a).const_mul d₀).const_add (f a)
        have h2 : HasDerivAt (fun s => (d₁ / 2) * (s - a) ^ 2) (d₁ * (t - a)) t := by
          have hp := (((hasDerivAt_id t).sub_const a).pow 2).const_mul (d₁ / 2)
          convert hp using 1
          · ext s; simp only [Pi.pow_apply, id_eq]
          · simp only [id_eq]; ring
        exact h1.add h2
      have hev : (fun s => f a + d₀ * (s - a) + (d₁ / 2) * (s - a) ^ 2) =ᶠ[𝓝 t] c2LeftExt a f := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        have hs' : s < a := hs
        simp [c2LeftExt, hs', d₀, d₁, g]
      simpa [c1LeftExt, hlt, d₀, d₁, g] using hpoly.congr_of_eventuallyEq hev.symm
    · subst hteq
      have hleft : HasDerivWithinAt (c2LeftExt t f) d₀ (Iic t) t := by
        have hpoly : HasDerivWithinAt
            (fun s => f t + d₀ * (s - t) + (d₁ / 2) * (s - t) ^ 2) d₀ (Iic t) t := by
          have h1 : HasDerivWithinAt (fun s => f t + d₀ * (s - t)) d₀ (Iic t) t := by
            simpa using
              (((hasDerivAt_id t).sub_const t).const_mul d₀).hasDerivWithinAt.const_add (f t)
          have h2 : HasDerivWithinAt (fun s => (d₁ / 2) * (s - t) ^ 2) 0 (Iic t) t := by
            have hp := ((((hasDerivAt_id t).sub_const t).pow 2).const_mul (d₁ / 2)).hasDerivWithinAt
              (s := Iic t)
            convert hp using 1
            · ext s; simp only [Pi.pow_apply, id_eq]
            · simp only [id_eq, sub_self]; norm_num
          convert h1.add h2 using 1
          simp only [add_zero]
        refine hpoly.congr_of_mem (fun s hs => ?_) le_rfl
        rcases eq_or_lt_of_le hs with rfl | hs_lt
        · simp [c2LeftExt]
        · dsimp [c2LeftExt, d₀, d₁, g]
          simp [hs_lt]
      have hright : HasDerivWithinAt (c2LeftExt t f) d₀ (Ici t) t := by
        have hr := hf_deriv t ⟨le_rfl, ha⟩
        have hmem : Ico t 0 ∈ 𝓝[Ici t] t := by
          rw [mem_nhdsWithin]
          exact ⟨Iio 0, isOpen_Iio, ha, fun s hs => ⟨hs.2, hs.1⟩⟩
        have hr' := hr.mono_of_mem_nhdsWithin hmem
        refine hr'.congr_of_eventuallyEq ?_ (by simp [c2LeftExt])
        filter_upwards [hmem] with s hs
        exact heq hs
      have hfull := hleft.union hright
      rw [Iic_union_Ici] at hfull
      simpa [c1LeftExt, d₀, g, hasDerivWithinAt_univ] using hfull
    · have hmem : Ico a 0 ∈ 𝓝 t := Ico_mem_nhds hgt ht
      have hr := (hf_deriv t ⟨hgt.le, ht⟩).hasDerivAt hmem
      have hev : f =ᶠ[𝓝 t] c2LeftExt a f := by
        filter_upwards [hmem] with s hs
        exact (heq hs).symm
      have hg_eq : c1LeftExt a g t = g t := hgE_eq ⟨hgt.le, ht⟩
      rw [hg_eq]
      exact hr.congr_of_eventuallyEq hev.symm
  refine ⟨?_, heq⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin isOpen_Iio.uniqueDiffOn]
  refine ⟨fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hgE_sm.congr (fun t ht =>
    (hderiv t ht).hasDerivWithinAt.derivWithin (isOpen_Iio.uniqueDiffWithinAt ht))

/-! ### `C¹` and `C²` regularity of parametric rectangle integrals -/

private lemma exists_compact_box_subset {U₁ U₂ : Set ℝ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hU₂_conv : Convex ℝ U₂) {a₁ u w : ℝ} (ha₁ : a₁ ∈ U₂) (hu : u ∈ U₁) (hw : w ∈ U₂) :
    ∃ r₁ > 0, ∃ r₂ > 0,
      Metric.closedBall u r₁ ⊆ U₁ ∧
      Metric.closedBall a₁ r₂ ⊆ U₂ ∧
      Metric.closedBall w r₂ ⊆ U₂ ∧
      Icc (min a₁ w - r₂) (max a₁ w + r₂) ⊆ U₂ := by
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp hU₁ u hu
  obtain ⟨δa, hδa, hBa⟩ := Metric.isOpen_iff.mp hU₂ a₁ ha₁
  obtain ⟨δw, hδw, hBw⟩ := Metric.isOpen_iff.mp hU₂ w hw
  let r₁ := δ₁ / 2
  let r₂ := min δa δw / 2
  have hr₁ : 0 < r₁ := half_pos hδ₁
  have hr₂ : 0 < r₂ := half_pos (lt_min hδa hδw)
  have hK₁ : Metric.closedBall u r₁ ⊆ U₁ :=
    (Metric.closedBall_subset_ball (half_lt_self hδ₁)).trans hB₁
  have hKa : Metric.closedBall a₁ r₂ ⊆ U₂ :=
    (Metric.closedBall_subset_ball (lt_of_lt_of_le (half_lt_self (lt_min hδa hδw)) (min_le_left _ _))).trans hBa
  have hKw : Metric.closedBall w r₂ ⊆ U₂ :=
    (Metric.closedBall_subset_ball (lt_of_lt_of_le (half_lt_self (lt_min hδa hδw)) (min_le_right _ _))).trans hBw
  have hlo : min a₁ w - r₂ ∈ U₂ := by
    rcases min_cases a₁ w with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; exact hKa (by simp [Metric.mem_closedBall, abs_of_pos hr₂])
    · rw [hmin]; exact hKw (by simp [Metric.mem_closedBall, abs_of_pos hr₂])
  have hhi : max a₁ w + r₂ ∈ U₂ := by
    rcases max_cases a₁ w with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rw [hmax]; exact hKa (by simp [Metric.mem_closedBall, abs_of_pos hr₂])
    · rw [hmax]; exact hKw (by simp [Metric.mem_closedBall, abs_of_pos hr₂])
  exact ⟨r₁, hr₁, r₂, hr₂, hK₁, hKa, hKw, hU₂_conv.ordConnected.out hlo hhi⟩

private lemma rect_intervalIntegrable {U₁ U₂ : Set ℝ} (hU₂_conv : Convex ℝ U₂)
    {q : ℝ × ℝ → ℝ} (hq_cont : ContinuousOn q (U₁ ×ˢ U₂))
    {u b c : ℝ} (hu : u ∈ U₁) (hb : b ∈ U₂) (hc : c ∈ U₂) :
    IntervalIntegrable (fun v' => q (u, v')) volume b c := by
  have hsub : uIcc b c ⊆ U₂ := hU₂_conv.ordConnected.uIcc_subset hb hc
  have hc_seg : ContinuousOn (fun v' => q (u, v')) (uIcc b c) :=
    hq_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun v' hv' => ⟨hu, hsub hv'⟩)
  exact hc_seg.intervalIntegrable

private lemma continuousOn_rect_integral {U₁ U₂ : Set ℝ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hU₂_conv : Convex ℝ U₂) {a₁ : ℝ} (ha₁ : a₁ ∈ U₂) {f : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f (U₁ ×ˢ U₂)) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ v' in a₁..p.2, f (p.1, v')) (U₁ ×ˢ U₂) := by
  rw [continuousOn_iff_continuous_domRestrict]
  rw [Metric.continuous_iff]
  rintro ⟨⟨u, w⟩, hu, hw⟩ ε hε
  obtain ⟨r₁, hr₁, r₂, hr₂, hK₁, _, hKw, hK₂⟩ :=
    exists_compact_box_subset hU₁ hU₂ hU₂_conv ha₁ hu hw
  let K₁ := Metric.closedBall u r₁
  let K₂ := Icc (min a₁ w - r₂) (max a₁ w + r₂)
  have hK_sub : K₁ ×ˢ K₂ ⊆ U₁ ×ˢ U₂ := prod_mono hK₁ hK₂
  have hK_comp : IsCompact (K₁ ×ˢ K₂) := (isCompact_closedBall u r₁).prod isCompact_Icc
  have hf_K : ContinuousOn f (K₁ ×ˢ K₂) := hf_cont.mono hK_sub
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hf_K
  let M := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_unif : UniformContinuousOn f (K₁ ×ˢ K₂) :=
    hK_comp.uniformContinuousOn_of_continuous hf_K
  let ε' := ε / (2 * (|w - a₁| + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ₁, hδ₁, hU⟩ := Metric.uniformContinuousOn_iff.mp hf_unif ε' hε'
  let δ := min r₁ (min r₂ (min δ₁ (ε / (2 * M))))
  have hδ : 0 < δ := lt_min hr₁ (lt_min hr₂ (lt_min hδ₁ (by positivity)))
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨⟨u', w'⟩, hu', hw'⟩ hdist
  change dist (u', w') (u, w) < δ at hdist
  have hdist_n : ‖(u' - u, w' - w)‖ < δ := by
    simpa [dist_eq_norm, Prod.norm_def] using hdist
  have hdu : |u' - u| < δ := by
    simpa [Real.norm_eq_abs] using (norm_fst_le (u' - u, w' - w)).trans_lt hdist_n
  have hdw : |w' - w| < δ := by
    simpa [Real.norm_eq_abs] using (norm_snd_le (u' - u, w' - w)).trans_lt hdist_n
  have hu'_K₁ : u' ∈ K₁ := Metric.mem_closedBall.mpr (by
    rw [Real.dist_eq]
    exact (hdu.le.trans (min_le_left _ _)))
  have hu_K₁ : u ∈ K₁ := Metric.mem_closedBall_self hr₁.le
  have hw'_K₂ : w' ∈ K₂ := by
    have h1 : |w' - w| ≤ r₂ := hdw.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [abs_le] at h1
    exact ⟨by linarith [min_le_right a₁ w], by linarith [le_max_right a₁ w]⟩
  have hw_K₂ : w ∈ K₂ := ⟨by linarith [min_le_right a₁ w], by linarith [le_max_right a₁ w]⟩
  have ha₁_K₂ : a₁ ∈ K₂ := ⟨by linarith [min_le_left a₁ w], by linarith [le_max_left a₁ w]⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (rect_intervalIntegrable hU₂_conv hf_cont hu' ha₁ hw)
    (rect_intervalIntegrable hU₂_conv hf_cont hu' hw hw')
  have hsplit : (∫ v' in a₁..w', f (u', v')) - (∫ v' in a₁..w, f (u, v')) =
      (∫ v' in a₁..w, (f (u', v') - f (u, v'))) + ∫ v' in w..w', f (u', v') := by
    rw [← hadj, intervalIntegral.integral_sub
      (rect_intervalIntegrable hU₂_conv hf_cont hu' ha₁ hw)
      (rect_intervalIntegrable hU₂_conv hf_cont hu ha₁ hw)]
    ring
  change dist (∫ v' in a₁..w', f (u', v')) (∫ v' in a₁..w, f (u, v')) < ε
  rw [Real.dist_eq, hsplit]
  have h1 : |∫ v' in a₁..w, (f (u', v') - f (u, v'))| ≤ ε' * |w - a₁| := by
    have hbd : ∀ v' ∈ uIcc a₁ w, ‖f (u', v') - f (u, v')‖ ≤ ε' := by
      intro v' hv'
      have hv'_K₂ : v' ∈ K₂ := (convex_Icc _ _).ordConnected.uIcc_subset ha₁_K₂ hw_K₂ hv'
      have hdist_uv : dist (u', v') (u, v') < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, by simpa using hδ₁⟩
        exact hdu.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      exact (hU (u', v') ⟨hu'_K₁, hv'_K₂⟩ (u, v') ⟨hu_K₁, hv'_K₂⟩ hdist_uv).le
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (fun v' hv' => hbd v' (Ioc_subset_Icc_self hv'))
  have h2 : |∫ v' in w..w', f (u', v')| ≤ M * |w' - w| := by
    have hbd : ∀ v' ∈ uIcc w w', ‖f (u', v')‖ ≤ M := by
      intro v' hv'
      have hv'_K₂ : v' ∈ K₂ := (convex_Icc _ _).ordConnected.uIcc_subset hw_K₂ hw'_K₂ hv'
      exact (hM₀ (u', v') ⟨hu'_K₁, hv'_K₂⟩).trans (le_max_left _ _)
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (fun v' hv' => hbd v' (Ioc_subset_Icc_self hv'))
  have h1' : ε' * |w - a₁| < ε / 2 := by
    have hlt : |w - a₁| < |w - a₁| + 1 := by linarith
    dsimp [ε']
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hε]
  have h2' : M * |w' - w| < ε / 2 := by
    have hdw_lt : |w' - w| < ε / (2 * M) :=
      hdw.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc M * |w' - w| < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hdw_lt hM
      _ = ε / 2 := by field_simp [hM.ne']
  exact (abs_add_le _ _).trans_lt (by linarith [h1', h2'])

/-- Parametric rectangle integral `G (u, w) = ∫ v' in a₁..w, q (u, v')` is `C¹` on `U₁ ×ˢ U₂`
when `q` and its `u`-partial `q_u` are continuous on `U₁ ×ˢ U₂`. -/
lemma integral_rect_contDiffOn_one {U₁ U₂ : Set ℝ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hU₂_conv : Convex ℝ U₂) {a₁ : ℝ} (ha₁ : a₁ ∈ U₂) {q q_u : ℝ × ℝ → ℝ}
    (hq_cont : ContinuousOn q (U₁ ×ˢ U₂)) (hqu_cont : ContinuousOn q_u (U₁ ×ˢ U₂))
    (hqu_deriv : ∀ u ∈ U₁, ∀ v' ∈ U₂, HasDerivAt (fun t => q (t, v')) (q_u (u, v')) u) :
    let G : ℝ × ℝ → ℝ := fun p => ∫ v' in a₁..p.2, q (p.1, v')
    let A : ℝ × ℝ → ℝ := fun p => ∫ v' in a₁..p.2, q_u (p.1, v')
    ContDiffOn ℝ 1 G (U₁ ×ˢ U₂) ∧
    (∀ p ∈ U₁ ×ˢ U₂,
      HasFDerivAt G (A p • ContinuousLinearMap.fst ℝ ℝ ℝ + q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p) := by
  intro G A
  have hfd : ∀ p ∈ U₁ ×ˢ U₂,
      HasFDerivAt G (A p • ContinuousLinearMap.fst ℝ ℝ ℝ + q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    obtain ⟨r₁, hr₁, r₂, hr₂, hK₁, _, _, hK₂⟩ :=
      exists_compact_box_subset hU₁ hU₂ hU₂_conv ha₁ hu hw
    let K₁ := Metric.closedBall u r₁
    let K₂ := Icc (min a₁ w - r₂) (max a₁ w + r₂)
    have hK_sub : K₁ ×ˢ K₂ ⊆ U₁ ×ˢ U₂ := prod_mono hK₁ hK₂
    have hK_comp : IsCompact (K₁ ×ˢ K₂) := (isCompact_closedBall u r₁).prod isCompact_Icc
    have hqu_unif : UniformContinuousOn q_u (K₁ ×ˢ K₂) :=
      hK_comp.uniformContinuousOn_of_continuous (hqu_cont.mono hK_sub)
    have hq_K : ContinuousWithinAt q (K₁ ×ˢ K₂) (u, w) :=
      (hq_cont.mono hK_sub) (u, w) ⟨Metric.mem_closedBall_self hr₁.le,
        ⟨by linarith [min_le_right a₁ w], by linarith [le_max_right a₁ w]⟩⟩
    let L : (ℝ × ℝ) →L[ℝ] ℝ :=
      A (u, w) • ContinuousLinearMap.fst ℝ ℝ ℝ + q (u, w) • ContinuousLinearMap.snd ℝ ℝ ℝ
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let ε := c / 2
    have hε : 0 < ε := half_pos hc
    let ε' := ε / (|w - a₁| + 1)
    have hε' : 0 < ε' := by positivity
    obtain ⟨δ₁, hδ₁, hU⟩ := Metric.uniformContinuousOn_iff.mp hqu_unif ε' hε'
    obtain ⟨δ₂, hδ₂, hQ⟩ := Metric.continuousWithinAt_iff.mp hq_K ε hε
    let δ := min r₁ (min r₂ (min δ₁ δ₂))
    have hδ : 0 < δ := lt_min hr₁ (lt_min hr₂ (lt_min hδ₁ hδ₂))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with h hh
    rcases h with ⟨du, dw⟩
    have hnorm : ‖(du, dw)‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hdu_lt : |du| < δ := by
      simpa [Real.norm_eq_abs] using (norm_fst_le (du, dw)).trans_lt hnorm
    have hdw_lt : |dw| < δ := by
      simpa [Real.norm_eq_abs] using (norm_snd_le (du, dw)).trans_lt hnorm
    have hu_K₁ : u ∈ K₁ := Metric.mem_closedBall_self hr₁.le
    have hudu_K₁ : u + du ∈ K₁ := Metric.mem_closedBall.mpr (by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact hdu_lt.le.trans (min_le_left _ _))
    have hw_K₂ : w ∈ K₂ := ⟨by linarith [min_le_right a₁ w], by linarith [le_max_right a₁ w]⟩
    have ha₁_K₂ : a₁ ∈ K₂ := ⟨by linarith [min_le_left a₁ w], by linarith [le_max_left a₁ w]⟩
    have hwdw_K₂ : w + dw ∈ K₂ := by
      have h1 : |dw| ≤ r₂ := hdw_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [abs_le] at h1
      exact ⟨by linarith [min_le_right a₁ w], by linarith [le_max_right a₁ w]⟩
    have hu_U₁ : u + du ∈ U₁ := hK₁ hudu_K₁
    have hw_U₂ : w + dw ∈ U₂ := hK₂ hwdw_K₂
    have hmvt : ∀ v' ∈ uIcc a₁ w,
        ‖q (u + du, v') - q (u, v') - q_u (u, v') * du‖ ≤ ε' * |du| := by
      intro v' hv'
      have hv'_K₂ : v' ∈ K₂ := (convex_Icc _ _).ordConnected.uIcc_subset ha₁_K₂ hw_K₂ hv'
      let g : ℝ → ℝ := fun t => q (t, v') - q_u (u, v') * t
      have hg_deriv : ∀ t ∈ uIcc u (u + du),
          HasDerivWithinAt g (q_u (t, v') - q_u (u, v')) (uIcc u (u + du)) t := by
        intro t ht
        have ht_K₁ : t ∈ K₁ := (convex_closedBall u r₁).ordConnected.uIcc_subset hu_K₁ hudu_K₁ ht
        have hd1 := hqu_deriv t (hK₁ ht_K₁) v' (hK₂ hv'_K₂)
        have hd2 := (hasDerivAt_id t).const_mul (q_u (u, v'))
        convert (hd1.sub hd2).hasDerivWithinAt using 1
        · ext s; simp only [g, Pi.sub_apply, id_eq]
        · simp only [mul_one]
      have hg_bd : ∀ t ∈ uIcc u (u + du), ‖q_u (t, v') - q_u (u, v')‖ ≤ ε' := by
        intro t ht
        have ht_K₁ : t ∈ K₁ := (convex_closedBall u r₁).ordConnected.uIcc_subset hu_K₁ hudu_K₁ ht
        have htu : |t - u| ≤ |du| := by
          rw [mem_uIcc] at ht
          rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        have hdist_tv : dist (t, v') (u, v') < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨?_, by simpa using hδ₁⟩
          rw [Real.dist_eq]
          exact htu.trans_lt (hdu_lt.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        exact (hU (t, v') ⟨ht_K₁, hv'_K₂⟩ (u, v') ⟨hu_K₁, hv'_K₂⟩ hdist_tv).le
      have hm := (convex_uIcc u (u + du)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hg_deriv hg_bd (right_mem_uIcc) (left_mem_uIcc)
      rw [norm_sub_rev] at hm
      have hge : g (u + du) - g u = q (u + du, v') - q (u, v') - q_u (u, v') * du := by
        dsimp [g]; ring
      simpa [hge, Real.norm_eq_abs] using hm
    have hint1 : ‖G (u + du, w) - G (u, w) - A (u, w) * du‖ ≤ ε * |du| := by
      have hi1 := rect_intervalIntegrable hU₂_conv hq_cont hu_U₁ ha₁ hw
      have hi2 := rect_intervalIntegrable hU₂_conv hq_cont hu ha₁ hw
      have hi3 := (rect_intervalIntegrable hU₂_conv hqu_cont hu ha₁ hw).mul_const du
      have heq_int : G (u + du, w) - G (u, w) - A (u, w) * du =
          ∫ v' in a₁..w, (q (u + du, v') - q (u, v') - q_u (u, v') * du) := by
        dsimp [G, A]
        rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hi1 hi2,
          ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
      rw [heq_int]
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun v' hv' => hmvt v' (Ioc_subset_Icc_self hv'))
      have hmul_le : ε' * |du| * |w - a₁| ≤ ε * |du| := by
        have h1 : ε' * |w - a₁| ≤ ε := by
          dsimp [ε']
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [hε]
        calc ε' * |du| * |w - a₁| = (ε' * |w - a₁|) * |du| := by ring
          _ ≤ ε * |du| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      exact hnorm_int.trans hmul_le
    have hint2 : ‖G (u + du, w + dw) - G (u + du, w) - q (u, w) * dw‖ ≤ ε * |dw| := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (rect_intervalIntegrable hU₂_conv hq_cont hu_U₁ ha₁ hw)
        (rect_intervalIntegrable hU₂_conv hq_cont hu_U₁ hw hw_U₂)
      have heq_int : G (u + du, w + dw) - G (u + du, w) - q (u, w) * dw =
          ∫ v' in w..w + dw, (q (u + du, v') - q (u, w)) := by
        dsimp [G]
        rw [← hadj, add_sub_cancel_left]
        rw [intervalIntegral.integral_sub
          (rect_intervalIntegrable hU₂_conv hq_cont hu_U₁ hw hw_U₂)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
        simp only [add_sub_cancel_left]
        ring
      rw [heq_int]
      have hbd : ∀ v' ∈ uIcc w (w + dw), ‖q (u + du, v') - q (u, w)‖ ≤ ε := by
        intro v' hv'
        have hv'_K₂ : v' ∈ K₂ := (convex_Icc _ _).ordConnected.uIcc_subset hw_K₂ hwdw_K₂ hv'
        have hvw : |v' - w| ≤ |dw| := by
          rw [mem_uIcc] at hv'
          rcases hv' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        have hdist_uv : dist (u + du, v') (u, w) < δ₂ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, max_lt_iff]
          have hδ_le : δ ≤ δ₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
          exact ⟨hdu_lt.trans_le hδ_le, hvw.trans_lt (hdw_lt.trans_le hδ_le)⟩
        exact (hQ ⟨hudu_K₁, hv'_K₂⟩ hdist_uv).le
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (fun v' hv' => hbd v' (Ioc_subset_Icc_self hv'))
    have hsum : G ((u, w) + (du, dw)) - G (u, w) - L (du, dw) =
        (G (u + du, w + dw) - G (u + du, w) - q (u, w) * dw) +
        (G (u + du, w) - G (u, w) - A (u, w) * du) := by
      change G (u + du, w + dw) - G (u, w) - (A (u, w) * du + q (u, w) * dw) = _
      ring
    rw [hsum]
    have hdu_n : |du| ≤ ‖(du, dw)‖ := by simp [Real.norm_eq_abs]
    have hdw_n : |dw| ≤ ‖(du, dw)‖ := by simp [Real.norm_eq_abs]
    calc ‖(G (u + du, w + dw) - G (u + du, w) - q (u, w) * dw) +
            (G (u + du, w) - G (u, w) - A (u, w) * du)‖
        ≤ ‖G (u + du, w + dw) - G (u + du, w) - q (u, w) * dw‖ +
            ‖G (u + du, w) - G (u, w) - A (u, w) * du‖ := norm_add_le _ _
      _ ≤ ε * |dw| + ε * |du| := add_le_add hint2 hint1
      _ ≤ ε * ‖(du, dw)‖ + ε * ‖(du, dw)‖ := add_le_add
            (mul_le_mul_of_nonneg_left hdw_n hε.le)
            (mul_le_mul_of_nonneg_left hdu_n hε.le)
      _ = c * ‖(du, dw)‖ := by dsimp [ε]; ring
  have hO : IsOpen (U₁ ×ˢ U₂) := hU₁.prod hU₂
  have hA_cont : ContinuousOn A (U₁ ×ˢ U₂) :=
    continuousOn_rect_integral hU₁ hU₂ hU₂_conv ha₁ hqu_cont
  have hL_cont : ContinuousOn
      (fun p : ℝ × ℝ => A p • ContinuousLinearMap.fst ℝ ℝ ℝ + q p • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (U₁ ×ˢ U₂) :=
    (hA_cont.smul continuousOn_const).add (hq_cont.smul continuousOn_const)
  refine ⟨?_, hfd⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hO.uniqueDiffOn]
  refine ⟨by simp, _, contDiffOn_zero.mpr hL_cont, fun p hp => (hfd p hp).hasFDerivWithinAt⟩

/-- Applying `integral_rect_contDiffOn_one` twice yields `C²` regularity of
`G(u, w) = ∫ v' in a₁..w, θ(v') * H(u, v')` when `θ ∈ C¹(U₂)` and `H ∈ C²(U₁ ×ˢ U₂)`. -/
lemma integral_rect_contDiffOn_two {U₁ U₂ : Set ℝ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hU₂_conv : Convex ℝ U₂) {a₁ : ℝ} (ha₁ : a₁ ∈ U₂) {θ : ℝ → ℝ} {H : ℝ × ℝ → ℝ}
    (hθ : ContDiffOn ℝ 1 θ U₂) (hH : ContDiffOn ℝ 2 H (U₁ ×ˢ U₂)) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => ∫ v' in a₁..p.2, θ v' * H (p.1, v')) (U₁ ×ˢ U₂) := by
  have hO : IsOpen (U₁ ×ˢ U₂) := hU₁.prod hU₂
  let q : ℝ × ℝ → ℝ := fun p => θ p.2 * H p
  have hq_sm : ContDiffOn ℝ 1 q (U₁ ×ˢ U₂) :=
    (hθ.comp contDiffOn_snd (fun _ hp => hp.2)).mul (hH.of_le (by norm_num))
  let Hu : ℝ × ℝ → ℝ := fun p => fderiv ℝ H p (1, 0)
  have hH_fd1 : ContDiffOn ℝ 1 (fderiv ℝ H) (U₁ ×ˢ U₂) := by
    have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ H (U₁ ×ˢ U₂)) (U₁ ×ˢ U₂) :=
      hH.fderivWithin hO.uniqueDiffOn (by norm_num)
    exact hfd.congr (fun p hp => (fderivWithin_of_isOpen hO hp).symm)
  have hHu_sm : ContDiffOn ℝ 1 Hu (U₁ ×ˢ U₂) := hH_fd1.clm_apply contDiffOn_const
  let Huu : ℝ × ℝ → ℝ := fun p => fderiv ℝ Hu p (1, 0)
  have hHu_fd0 : ContinuousOn (fderiv ℝ Hu) (U₁ ×ˢ U₂) := by
    have hfd : ContinuousOn (fderivWithin ℝ Hu (U₁ ×ˢ U₂)) (U₁ ×ˢ U₂) :=
      hHu_sm.continuousOn_fderivWithin hO.uniqueDiffOn le_rfl
    exact hfd.congr (fun p hp => (fderivWithin_of_isOpen hO hp).symm)
  have hHuu_cont : ContinuousOn Huu (U₁ ×ˢ U₂) := hHu_fd0.clm_apply continuousOn_const
  let q_u : ℝ × ℝ → ℝ := fun p => θ p.2 * Hu p
  let q_uu : ℝ × ℝ → ℝ := fun p => θ p.2 * Huu p
  have hqu_deriv : ∀ u ∈ U₁, ∀ v' ∈ U₂,
      HasDerivAt (fun t => q (t, v')) (q_u (u, v')) u := by
    intro u hu v' hv'
    have hH_at : DifferentiableAt ℝ H (u, v') :=
      ((hH.differentiableOn (by norm_num)) (u, v') ⟨hu, hv'⟩).differentiableAt
        (hO.mem_nhds ⟨hu, hv'⟩)
    have hline : HasDerivAt (fun t : ℝ => (t, v')) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u v')
    have hc : HasDerivAt (fun t => H (t, v')) (Hu (u, v')) u :=
      hH_at.hasFDerivAt.comp_hasDerivAt u hline
    exact hc.const_mul (θ v')
  have hquu_deriv : ∀ u ∈ U₁, ∀ v' ∈ U₂,
      HasDerivAt (fun t => q_u (t, v')) (q_uu (u, v')) u := by
    intro u hu v' hv'
    have hHu_at : DifferentiableAt ℝ Hu (u, v') :=
      ((hHu_sm.differentiableOn (by norm_num)) (u, v') ⟨hu, hv'⟩).differentiableAt
        (hO.mem_nhds ⟨hu, hv'⟩)
    have hline : HasDerivAt (fun t : ℝ => (t, v')) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u v')
    have hc : HasDerivAt (fun t => Hu (t, v')) (Huu (u, v')) u := by
      simpa [Function.comp_def] using hHu_at.hasFDerivAt.comp_hasDerivAt u hline
    exact hc.const_mul (θ v')
  have hq_cont : ContinuousOn q (U₁ ×ˢ U₂) := hq_sm.continuousOn
  have hqu_cont : ContinuousOn q_u (U₁ ×ˢ U₂) :=
    (hθ.continuousOn.comp continuousOn_snd (fun _ hp => hp.2)).mul hHu_sm.continuousOn
  have hquu_cont : ContinuousOn q_uu (U₁ ×ˢ U₂) :=
    (hθ.continuousOn.comp continuousOn_snd (fun _ hp => hp.2)).mul hHuu_cont
  obtain ⟨_, hG_fd⟩ := integral_rect_contDiffOn_one hU₁ hU₂ hU₂_conv ha₁ hq_cont hqu_cont hqu_deriv
  obtain ⟨hA_sm, _⟩ := integral_rect_contDiffOn_one hU₁ hU₂ hU₂_conv ha₁ hqu_cont hquu_cont hquu_deriv
  let G : ℝ × ℝ → ℝ := fun p => ∫ v' in a₁..p.2, q (p.1, v')
  let A : ℝ × ℝ → ℝ := fun p => ∫ v' in a₁..p.2, q_u (p.1, v')
  let L : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ :=
    fun p => A p • ContinuousLinearMap.fst ℝ ℝ ℝ + q p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL_sm : ContDiffOn ℝ 1 L (U₁ ×ˢ U₂) :=
    (hA_sm.smul contDiffOn_const).add (hq_sm.smul contDiffOn_const)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hO.uniqueDiffOn]
  exact ⟨by simp, L, hL_sm, fun p hp => (hG_fd p hp).hasFDerivWithinAt⟩

/-! ### `C²` regularity of `phiA` on `regionII` -/

private lemma sourceG_contDiffOn_open {Λ q : ℝ} (hΛ : Λ < 0) (hq : 0 < q) (hq1 : q < 1) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => RiiX2.sourceG |Λ| q (fun _ => 0) p.2 p.1)
      {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} := by
  let L := |Λ|
  have hL : 0 < L := abs_pos.mpr hΛ.ne
  let β := 2 - RiiX2.regionAlpha q
  have hβ : 0 < β := sub_pos.mpr (RiiX2.regionAlpha_lt_two hq hq1)
  have hK : 0 < RiiX2.curveK L q := RiiX2.curveK_pos hL
  let k : ℝ → ℝ := fun u => |u| ^ (q + 1) * Real.exp (|u| ^ β / β)
  let F : ℝ → ℝ := fun u => ∫ t in (-1 : ℝ)..u, k t
  have hkc : Continuous k :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ q + 1)).comp continuous_abs).mul
      ((((Real.continuous_rpow_const hβ.le).comp continuous_abs).div_const _).rexp)
  have hFd (u : ℝ) : HasDerivAt F (k u) u :=
    intervalIntegral.integral_hasDerivAt_right (hkc.intervalIntegrable (-1) u)
      (hkc.stronglyMeasurableAtFilter _ _) hkc.continuousAt
  have ha : ContDiffOn ℝ ∞ (fun u : ℝ => |u|) (Iio 0) :=
    contDiffOn_id.neg.congr (fun u hu => abs_of_neg hu)
  have hne : ∀ u ∈ Iio (0 : ℝ), |u| ≠ 0 := fun u hu => abs_ne_zero.mpr hu.ne
  have hk : ContDiffOn ℝ ∞ k (Iio 0) :=
    (ha.rpow_const_of_ne hne).mul (((ha.rpow_const_of_ne hne).div_const β).exp)
  have hF : ContDiffOn ℝ ∞ F (Iio 0) := by
    apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio).2
    exact ⟨fun u _ => (hFd u).differentiableAt.differentiableWithinAt,
      hk.congr (fun u _ => (hFd u).deriv)⟩
  have hcurve : ContDiffOn ℝ ∞ (RiiX2.curveU L q) (Iio 0) :=
    (((ha.div_const (RiiX2.curveK L q)).rpow_const_of_ne
      (fun u hu => div_ne_zero (hne u hu) hK.ne')).neg)
  let O : Set (ℝ × ℝ) := {p | p.1 < 0 ∧ p.2 < 0}
  have hV : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => |p.2|) O :=
    ha.comp contDiffOn_snd (fun _ hp => hp.2)
  have hnV : ∀ p ∈ O, |p.2| ≠ 0 := fun _ hp => abs_ne_zero.mpr hp.2.ne
  have hS : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => RiiX2.curveU L q p.2) O :=
    hcurve.comp contDiffOn_snd (fun _ hp => hp.2)
  have hSn : ∀ p ∈ O, RiiX2.curveU L q p.2 < 0 := fun _ hp => RiiX2.curveU_neg hL hp.2
  have hAS : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => |RiiX2.curveU L q p.2|) O :=
    ha.comp hS hSn
  have hnS : ∀ p ∈ O, |RiiX2.curveU L q p.2| ≠ 0 := fun p hp => abs_ne_zero.mpr (hSn p hp).ne
  have hFU : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1) O :=
    hF.comp contDiffOn_fst (fun _ hp => hp.1)
  have hFS : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F (RiiX2.curveU L q p.2)) O :=
    hF.comp hS hSn
  have ht : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
      (4 : ℝ) ^ (2 * q - 1 / 2) * |p.2| ^ q * Real.exp (|RiiX2.curveU L q p.2| ^ β / β) -
        L / 4 * (F p.1 - F (RiiX2.curveU L q p.2))) O :=
    ((contDiffOn_const.mul (hV.rpow_const_of_ne hnV)).mul
      (((hAS.rpow_const_of_ne hnS).div_const β).exp)).sub
        (contDiffOn_const.mul (hFU.sub hFS))
  refine ht.congr fun p _ => ?_
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hkc.intervalIntegrable (μ := volume) (-1) (RiiX2.curveU L q p.2))
    (hkc.intervalIntegrable (μ := volume) (RiiX2.curveU L q p.2) p.1)
  have he : (∫ t in RiiX2.curveU L q p.2..p.1, k t) = F p.1 - F (RiiX2.curveU L q p.2) := by
    dsimp [F]; linarith
  simp only [RiiX2.sourceG, RiiX2.solutionKernel, RiiX2.errorPrimitive,
    intervalIntegral.integral_zero, add_zero]
  change _ - L / 4 * (∫ t in RiiX2.curveU L q p.2..p.1, k t) = _
  rw [he]

private lemma vCurve_neg_of_neg {c Λ u : ℝ} (hΛ : Λ < 0) (hu : u < 0) :
    vCurve c Λ u < 0 := by
  unfold vCurve
  exact neg_neg_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _))
      (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _))

private lemma vCurve_contDiffOn_infty {c Λ : ℝ} (hc : c ≠ 0) :
    ContDiffOn ℝ ∞ (vCurve c Λ) (Iio 0) := by
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hexp : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
    unfold alphaC; field_simp [hc0.ne']; ring
  have ha : ContDiffOn ℝ ∞ (fun u : ℝ => |u|) (Iio 0) :=
    contDiffOn_id.neg.congr (fun u hu => abs_of_neg hu)
  have hne : ∀ u ∈ Iio (0 : ℝ), |u| ≠ 0 := fun u hu => abs_ne_zero.mpr hu.ne
  have hpow : ContDiffOn ℝ ∞ (fun u : ℝ => -(4 ^ zC c * |Λ| ^ (1 / c ^ 2) * |u| ^ (c ^ 2 + 2))) (Iio 0) :=
    (contDiffOn_const.mul (ha.rpow_const_of_ne hne)).neg
  exact hpow.congr (fun u _ => by unfold vCurve; rw [hexp])

/-- Graph node `P:dv-phi-a-leading-asymptotic#du-phi-a-asymptotic` (arXiv v1 L.1527):
for `0 < c^2 < 1`, `Λ < 0`, `uIn < 0`, `C¹` `θC` on `[v_𝒞(u_in), 0)` and `C²` `φC` on
`[u_in, 0)`, the approximate field `CriticalCollapse.phiA c Λ θC φC` is `ContDiffOn ℝ 2` on `ℛ^II`. -/
theorem phiA_contDiffOn_two {c Λ uIn : ℝ} (hc : c ≠ 0) (hc1 : c ^ 2 < 1)
    (hΛ : Λ < 0) (huIn : uIn < 0) (θC φC : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0))
    (hφ : ContDiffOn ℝ 2 φC (Ico uIn 0)) :
    ContDiffOn ℝ 2 (CriticalCollapse.phiA c Λ θC φC) (regionII c Λ uIn) := by
  suffices hpos : ∀ {c₀ : ℝ}, 0 < c₀ → c₀ ^ 2 < 1 →
      ContDiffOn ℝ 1 θC (Ico (vCurve c₀ Λ uIn) 0) →
      ContDiffOn ℝ 2 (CriticalCollapse.phiA c₀ Λ θC φC) (regionII c₀ Λ uIn) by
    have hθ' : ContDiffOn ℝ 1 θC (Ico (vCurve |c| Λ uIn) 0) := by
      rwa [Rii283.vCurve_abs_parameter]
    have hres := hpos (abs_pos.mpr hc) (by simpa only [sq_abs] using hc1) hθ'
    rwa [Rii283.regionII_abs_parameter, Rii283.phiA_abs_parameter] at hres
  intro c₀ hc₀ hc₀1 hθ₀
  let R := regionII c₀ Λ uIn
  have hc2 : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hvc_uIn : vCurve c₀ Λ uIn < 0 := vCurve_neg_of_neg hΛ huIn
  obtain ⟨hθE_sm, hθE_eq⟩ := c1LeftExt_contDiffOn hvc_uIn hθ₀
  obtain ⟨hφE_sm, hφE_eq⟩ := c2LeftExt_contDiffOn huIn hφ
  let θE := c1LeftExt (vCurve c₀ Λ uIn) θC
  let φE := c2LeftExt uIn φC
  let G : ℝ × ℝ → ℝ := fun p => RiiX2.sourceG |Λ| (c₀ ^ 2) (fun _ => 0) p.2 p.1
  let G₀ : ℝ → ℝ := fun v => RiiX2.sourceG |Λ| (c₀ ^ 2) (fun _ => 0) v (RiiX2.curveU |Λ| (c₀ ^ 2) v)
  let O₀ : Set (ℝ × ℝ) := {p | p.1 < 0 ∧ p.2 < 0}
  have hO₀ : IsOpen O₀ :=
    (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const)
  have hG_sm : ContDiffOn ℝ ∞ G O₀ := sourceG_contDiffOn_open hΛ hc2 hc₀1
  let O_G : Set (ℝ × ℝ) := {q | q.1 < 0 ∧ q.2 < 0 ∧ 0 < G q}
  have hO_G : IsOpen O_G := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have hq0 : q ∈ O₀ := ⟨hq.1, hq.2.1⟩
    have hG_at : ContinuousAt G q :=
      (hG_sm.continuousOn q hq0).continuousAt (hO₀.mem_nhds hq0)
    have hmem := Filter.inter_mem (hO₀.mem_nhds hq0) (hG_at.eventually (lt_mem_nhds hq.2.2))
    filter_upwards [hmem] with r hr
    exact ⟨hr.1.1, hr.1.2, hr.2⟩
  have hG₀_sm : ContDiffOn ℝ ∞ G₀ (Iio 0) := by
    have ha : ContDiffOn ℝ ∞ (fun v : ℝ => |v|) (Iio 0) :=
      contDiffOn_id.neg.congr (fun v hv => abs_of_neg hv)
    have hne : ∀ v ∈ Iio (0 : ℝ), |v| ≠ 0 := fun v hv => abs_ne_zero.mpr hv.ne
    have hK : 0 < RiiX2.curveK |Λ| (c₀ ^ 2) := RiiX2.curveK_pos hL
    have hcu : ContDiffOn ℝ ∞ (RiiX2.curveU |Λ| (c₀ ^ 2)) (Iio 0) :=
      (((ha.div_const (RiiX2.curveK |Λ| (c₀ ^ 2))).rpow_const_of_ne
        (fun v hv => div_ne_zero (hne v hv) hK.ne')).neg)
    have hmap : MapsTo (fun v : ℝ => (RiiX2.curveU |Λ| (c₀ ^ 2) v, v)) (Iio 0) O₀ :=
      fun v hv => ⟨RiiX2.curveU_neg hL hv, hv⟩
    exact hG_sm.comp (hcu.prodMk contDiffOn_id) hmap
  let H : ℝ × ℝ → ℝ := fun q =>
    (G₀ q.2 / G q) * CriticalCollapse.dvRA c₀ Λ q / Real.sqrt (-q.1 / 2)
  have hH_sm : ContDiffOn ℝ 2 H O_G := by
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => G₀ q.2) O_G :=
      hG₀_sm.comp contDiffOn_snd (fun _ hq => hq.2.1)
    have h3 : ContDiffOn ℝ ∞ G O_G := hG_sm.mono (fun _ hq => ⟨hq.1, hq.2.1⟩)
    have h4 : ContDiffOn ℝ ∞ (CriticalCollapse.dvRA c₀ Λ) O_G := by
      have ha1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => |q.1|) O_G :=
        contDiffOn_fst.neg.congr (fun q hq => abs_of_neg hq.1)
      have ha2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => |q.2|) O_G :=
        contDiffOn_snd.neg.congr (fun q hq => abs_of_neg hq.2.1)
      have hn1 : ∀ q ∈ O_G, |q.1| ≠ 0 := fun _ hq => abs_ne_zero.mpr hq.1.ne
      have hn2 : ∀ q ∈ O_G, |q.2| ≠ 0 := fun _ hq => abs_ne_zero.mpr hq.2.1.ne
      unfold CriticalCollapse.dvRA
      exact contDiffOn_const.add
        ((contDiffOn_const.mul (ha2.rpow_const_of_ne hn2)).mul (ha1.rpow_const_of_ne hn1))
    have h5 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Real.sqrt (-q.1 / 2)) O_G :=
      (contDiffOn_fst.neg.div_const 2).sqrt (fun _ hq => by linarith [hq.1])
    have hinfty : ContDiffOn ℝ ∞ H O_G :=
      ((h2.div h3 (fun _ hq => hq.2.2.ne')).mul h4).div h5
        (fun _ hq => (Real.sqrt_pos.mpr (by linarith [hq.1])).ne')
    exact hinfty.of_le (by simp)
  have hH_eq : EqOn (fun q => θE q.2 * H q)
      (fun q => CriticalCollapse.thetaA c₀ Λ θC q * CriticalCollapse.dvRA c₀ Λ q / Real.sqrt (-q.1 / 2)) R := by
    intro q hq
    have hvc : vCurve c₀ Λ uIn ≤ q.2 := by
      have hle : |q.1| ≤ |uIn| := by
        rw [abs_of_neg hq.2.1, abs_of_neg (hq.1.trans_lt hq.2.1)]
        linarith [hq.1]
      have hexp : 1 + alphaC c₀ / c₀ ^ 2 = c₀ ^ 2 + 2 := by
        unfold alphaC; field_simp [hc2.ne']; ring
      have hvc_le : vCurve c₀ Λ uIn ≤ vCurve c₀ Λ q.1 := by
        unfold vCurve
        rw [hexp, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hle (by positivity)) (by positivity)
      exact hvc_le.trans hq.2.2.1
    have hθ_eq : θE q.2 = θC q.2 := hθE_eq ⟨hvc, hq.2.2.2⟩
    have hθa := Rii295.thetaA_eq_sourceG_ratio_arbitraryC hc₀ hc₀1 hΛ θC hq
    rw [Mixed204.uCurve_eq_curveU hΛ.ne hc2 hq.2.2.2] at hθa
    dsimp only [H]
    rw [hθ_eq, hθa]
    ring
  have hvc_sm : ContDiffOn ℝ ∞ (vCurve c₀ Λ) (Iio 0) := vCurve_contDiffOn_infty hc₀.ne'
  have hvc_cont : Continuous (vCurve c₀ Λ) := by
    have hαc : 0 < alphaC c₀ := by unfold alphaC; positivity
    have hα : 0 ≤ 1 + alphaC c₀ / c₀ ^ 2 := by positivity
    unfold vCurve
    exact (continuous_const.mul ((Real.continuous_rpow_const hα).comp continuous_abs)).neg
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨u₀, v₀⟩ hp₀
  let a₁ := vCurve c₀ Λ u₀
  have ha₁_le : a₁ ≤ v₀ := hp₀.2.2.1
  have hseg_sub : ∀ v' ∈ Icc a₁ v₀, (u₀, v') ∈ O_G := by
    intro v' hv'
    have hmem : (u₀, v') ∈ R := ⟨hp₀.1, hp₀.2.1, hv'.1, hv'.2.trans_lt hp₀.2.2.2⟩
    have hG_p : 0 < G (u₀, v') :=
      RiiX2.riiR42b_sourceG_pos hL hc2 hmem.2.2.2
        ((CompRem183.mem_regionII_iff hΛ hc2 hmem.2.2.2).1 hmem).2
    exact ⟨hp₀.2.1, hmem.2.2.2, hG_p⟩
  have hfam : ∀ v' ∈ Icc a₁ v₀, ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
      Metric.ball u₀ r₁ ×ˢ Metric.ball v' r₂ ⊆ O_G := by
    intro v' hv'
    obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp hO_G (u₀, v') (hseg_sub v' hv')
    refine ⟨δ, δ, hδ, hδ, fun q hq => hB ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hq.1, hq.2⟩
  choose r₁ r₂ hfam' using fun v' (hv' : v' ∈ Icc a₁ v₀) => hfam v' hv'
  let hr₁ := fun v' (hv' : v' ∈ Icc a₁ v₀) => (hfam' v' hv').1
  let hr₂ := fun v' (hv' : v' ∈ Icc a₁ v₀) => (hfam' v' hv').2.1
  let hbox := fun v' (hv' : v' ∈ Icc a₁ v₀) => (hfam' v' hv').2.2
  have hIcc : Icc a₁ v₀ ⊆ ⋃ v' : Icc a₁ v₀, Metric.ball v'.1 (r₂ v'.1 v'.2) :=
    fun v' hv' => mem_iUnion.mpr ⟨⟨v', hv'⟩, Metric.mem_ball_self (hr₂ v' hv')⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
    (fun v' : Icc a₁ v₀ => Metric.ball v'.1 (r₂ v'.1 v'.2))
    (fun _ => Metric.isOpen_ball) hIcc
  let W : Set ℝ := ⋃ v' ∈ t, Metric.ball v'.1 (r₂ v'.1 v'.2)
  have hW_open : IsOpen W := isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
  have hW_sub : Icc a₁ v₀ ⊆ W := fun v' hv' => ht hv'
  let δ_u₀ : ℝ := t.inf' (by
    by_cases hne : t.Nonempty
    · exact hne
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have ha₁_mem := hW_sub ⟨le_rfl, ha₁_le⟩
      simp [W, hne] at ha₁_mem) (fun v' => r₁ v'.1 v'.2)
  have hδ_u₀ : 0 < δ_u₀ := by
    rw [Finset.lt_inf'_iff]
    intro v' _
    exact hr₁ v'.1 v'.2
  have hball_W_sub : Metric.ball u₀ δ_u₀ ×ˢ W ⊆ O_G := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    simp only [W, mem_iUnion, exists_prop] at hv
    obtain ⟨v', hv't, hvv'⟩ := hv
    have hu' : u ∈ Metric.ball u₀ (r₁ v'.1 v'.2) :=
      Metric.ball_subset_ball (Finset.inf'_le (fun x => r₁ x.1 x.2) hv't) hu
    exact hbox v'.1 v'.2 ⟨hu', hvv'⟩
  obtain ⟨εa, hεa, hBa⟩ := Metric.isOpen_iff.mp hW_open a₁ (hW_sub ⟨le_rfl, ha₁_le⟩)
  obtain ⟨εb, hεb, hBb⟩ := Metric.isOpen_iff.mp hW_open v₀ (hW_sub ⟨ha₁_le, le_rfl⟩)
  let δ₂ := min (min εa εb) (-v₀)
  have hδ₂ : 0 < δ₂ := lt_min (lt_min hεa hεb) (neg_pos.mpr hp₀.2.2.2)
  let U₂ : Set ℝ := Ioo (a₁ - δ₂) (v₀ + δ₂)
  have hU₂_open : IsOpen U₂ := isOpen_Ioo
  have hU₂_conv : Convex ℝ U₂ := convex_Ioo _ _
  have hU₂_W : U₂ ⊆ W := by
    intro v hv
    rcases lt_or_ge v a₁ with hlt | hge
    · apply hBa
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
      linarith [hv.1, min_le_left εa εb, min_le_left (min εa εb) (-v₀)]
    · rcases le_or_gt v v₀ with hle | hgt
      · exact hW_sub ⟨hge, hle⟩
      · apply hBb
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        linarith [hv.2, min_le_right εa εb, min_le_left (min εa εb) (-v₀)]
  have hU₂_neg : U₂ ⊆ Iio 0 := fun v hv =>
    show v < 0 from lt_of_lt_of_le hv.2 (by linarith [min_le_right (min εa εb) (-v₀)])
  have ha₁_U₂ : a₁ ∈ U₂ := ⟨by linarith, by linarith⟩
  have hv₀_U₂ : v₀ ∈ U₂ := ⟨by linarith, by linarith⟩
  let U₁_pre : Set ℝ := (Metric.ball u₀ δ_u₀ ∩ Iio 0) ∩ (vCurve c₀ Λ ⁻¹' U₂)
  have hU₁_open : IsOpen U₁_pre :=
    (Metric.isOpen_ball.inter isOpen_Iio).inter (hU₂_open.preimage hvc_cont)
  have hu₀_U₁ : u₀ ∈ U₁_pre := ⟨⟨Metric.mem_ball_self hδ_u₀, hp₀.2.1⟩, ha₁_U₂⟩
  have hU₁U₂_sub : U₁_pre ×ˢ U₂ ⊆ O_G := fun q hq =>
    hball_W_sub ⟨hq.1.1.1, hU₂_W hq.2⟩
  have hF_sm : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => ∫ v' in a₁..p.2, θE v' * H (p.1, v'))
      (U₁_pre ×ˢ U₂) := by
    refine integral_rect_contDiffOn_two hU₁_open hU₂_open hU₂_conv ha₁_U₂ ?_ ?_
    · exact hθE_sm.mono hU₂_neg
    · exact hH_sm.mono hU₁U₂_sub
  let F : ℝ × ℝ → ℝ := fun p => ∫ v' in a₁..p.2, θE v' * H (p.1, v')
  let Φ : ℝ × ℝ → ℝ := fun p => φE p.1 + (F p - F (p.1, vCurve c₀ Λ p.1))
  have hΦ_sm : ContDiffOn ℝ 2 Φ (U₁_pre ×ˢ U₂) := by
    have h1 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => φE p.1) (U₁_pre ×ˢ U₂) :=
      hφE_sm.comp contDiffOn_fst (fun p hp => hp.1.1.2)
    have hvc_U₁ : ContDiffOn ℝ 2 (vCurve c₀ Λ) U₁_pre :=
      (hvc_sm.of_le (by simp)).mono (fun u hu => hu.1.2)
    have hmap : MapsTo (fun p : ℝ × ℝ => (p.1, vCurve c₀ Λ p.1)) (U₁_pre ×ˢ U₂) (U₁_pre ×ˢ U₂) :=
      fun p hp => ⟨hp.1, hp.1.2⟩
    have h2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => F (p.1, vCurve c₀ Λ p.1)) (U₁_pre ×ˢ U₂) :=
      hF_sm.comp (contDiffOn_fst.prodMk (hvc_U₁.comp contDiffOn_fst (fun _ hp => hp.1))) hmap
    exact h1.add (hF_sm.sub h2)
  have hΦ_eq : EqOn Φ (CriticalCollapse.phiA c₀ Λ θC φC) ((U₁_pre ×ˢ U₂) ∩ R) := by
    rintro ⟨u, v⟩ ⟨⟨hu₁, hv₂⟩, hpR⟩
    have hφ_eq : φE u = φC u := hφE_eq ⟨hpR.1, hpR.2.1⟩
    have hseg_cont : ContinuousOn (fun v' => θE v' * H (u, v')) U₂ := by
      have hq_cont : ContinuousOn (fun q : ℝ × ℝ => θE q.2 * H q) (U₁_pre ×ˢ U₂) :=
        ((hθE_sm.mono hU₂_neg).continuousOn.comp continuousOn_snd (fun _ h => h.2)).mul
          (hH_sm.mono hU₁U₂_sub).continuousOn
      exact hq_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun v' hv' => ⟨hu₁, hv'⟩)
    have hint_eq : ∫ v' in vCurve c₀ Λ u..v,
        CriticalCollapse.thetaA c₀ Λ θC (u, v') * CriticalCollapse.dvRA c₀ Λ (u, v') /
          Real.sqrt (-u / 2) =
        F (u, v) - F (u, vCurve c₀ Λ u) := by
      have hcongr : ∫ v' in vCurve c₀ Λ u..v,
          CriticalCollapse.thetaA c₀ Λ θC (u, v') * CriticalCollapse.dvRA c₀ Λ (u, v') /
            Real.sqrt (-u / 2) =
          ∫ v' in vCurve c₀ Λ u..v, θE v' * H (u, v') := by
        refine intervalIntegral.integral_congr fun v' hv' => ?_
        have hab' : vCurve c₀ Λ u ≤ v := hpR.2.2.1
        rw [uIcc_of_le hab'] at hv'
        have hmem : (u, v') ∈ R := ⟨hpR.1, hpR.2.1, hv'.1, hv'.2.trans_lt hpR.2.2.2⟩
        exact (hH_eq hmem).symm
      rw [hcongr]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hseg_cont.mono (hU₂_conv.ordConnected.uIcc_subset ha₁_U₂ hu₁.2)).intervalIntegrable (μ := volume))
        ((hseg_cont.mono (hU₂_conv.ordConnected.uIcc_subset hu₁.2 hv₂)).intervalIntegrable (μ := volume))
      dsimp [F]
      linarith
    dsimp [Φ, CriticalCollapse.phiA]
    rw [hφ_eq, hint_eq]
  refine ⟨U₁_pre ×ˢ U₂, hU₁_open.prod hU₂_open, ⟨hu₀_U₁, hv₀_U₂⟩, ?_⟩
  exact (hΦ_sm.mono inter_subset_right).congr (fun p hp => (hΦ_eq ⟨hp.2, hp.1⟩).symm)

/-- Graph node `P:dv-phi-a-leading-asymptotic#du-phi-a-asymptotic` (arXiv v1 L.1527):
commutativity of mixed within-domain partials of `phiA` on `ℛ^II`. -/
lemma phiA_mixed_partial_comm {c Λ uIn : ℝ} (hc : c ≠ 0) (hc1 : c ^ 2 < 1)
    (hΛ : Λ < 0) (huIn : uIn < 0) (θC φC : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0))
    (hφ : ContDiffOn ℝ 2 φC (Ico uIn 0))
    {p : ℝ × ℝ} (hp : p ∈ regionII c Λ uIn) :
    partialV (regionII c Λ uIn) (partialU (regionII c Λ uIn) (CriticalCollapse.phiA c Λ θC φC)) p =
      partialU (regionII c Λ uIn) (partialV (regionII c Λ uIn) (CriticalCollapse.phiA c Λ θC φC)) p := by
  have hsm := phiA_contDiffOn_two hc hc1 hΛ huIn θC φC hθ hφ
  have hEq : regionII c Λ uIn = XiOde.regionII uIn (XiOde.paperCurve Λ c) := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hexp : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
      unfold alphaC; field_simp [hc2.ne']; ring
    ext ⟨u, v⟩
    simp only [regionII, XiOde.regionII, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨huIn', hu0, hvlo, hv0⟩
      refine ⟨⟨huIn', hu0⟩, ?_, hv0⟩
      unfold XiOde.paperCurve XiOde.sourceCurve
      unfold zC at hvlo
      rw [hexp, abs_of_neg hu0] at hvlo
      linarith [hvlo]
    · rintro ⟨⟨huIn', hu0⟩, hvlo, hv0⟩
      refine ⟨huIn', hu0, ?_, hv0⟩
      unfold XiOde.paperCurve XiOde.sourceCurve at hvlo
      unfold zC
      rw [hexp, abs_of_neg hu0]
      linarith [hvlo]
  have hcalc := Rii153.sourceRegionII_calculus uIn Λ c hΛ
  rw [← hEq] at hcalc
  exact (DoubleNull.partialU_partialV_comm hsm hcalc.1 hp (hcalc.2 hp)).symm

/-- Graph node `P:dv-phi-a-leading-asymptotic#du-phi-a-asymptotic` (arXiv v1 L.1527):
Fundamental Theorem of Calculus for `∂_u φ_a` along `{u} × [v_𝒞(u), v]` in `ℛ^II`. -/
lemma phiA_partialU_ftc {c Λ uIn : ℝ} (hc : c ≠ 0) (hc1 : c ^ 2 < 1)
    (hΛ : Λ < 0) (huIn : uIn < 0) (θC φC : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0))
    (hφ : ContDiffOn ℝ 2 φC (Ico uIn 0))
    {u v : ℝ} (hp : (u, v) ∈ regionII c Λ uIn) :
    partialU (regionII c Λ uIn) (CriticalCollapse.phiA c Λ θC φC) (u, v) -
        partialU (regionII c Λ uIn) (CriticalCollapse.phiA c Λ θC φC) (u, vCurve c Λ u) =
      ∫ v' in vCurve c Λ u..v,
        partialV (regionII c Λ uIn)
          (partialU (regionII c Λ uIn) (CriticalCollapse.phiA c Λ θC φC)) (u, v') := by
  let R := regionII c Λ uIn
  let φa := CriticalCollapse.phiA c Λ θC φC
  have hsm := phiA_contDiffOn_two hc hc1 hΛ huIn θC φC hθ hφ
  have hEq : R = XiOde.regionII uIn (XiOde.paperCurve Λ c) := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hexp : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
      unfold alphaC; field_simp [hc2.ne']; ring
    ext ⟨u', v'⟩
    simp only [R, regionII, XiOde.regionII, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨huIn', hu0, hvlo, hv0⟩
      refine ⟨⟨huIn', hu0⟩, ?_, hv0⟩
      unfold XiOde.paperCurve XiOde.sourceCurve
      unfold zC at hvlo
      rw [hexp, abs_of_neg hu0] at hvlo
      linarith [hvlo]
    · rintro ⟨⟨huIn', hu0⟩, hvlo, hv0⟩
      refine ⟨huIn', hu0, ?_, hv0⟩
      unfold XiOde.paperCurve XiOde.sourceCurve at hvlo
      unfold zC
      rw [hexp, abs_of_neg hu0]
      linarith [hvlo]
  have hD : UniqueDiffOn ℝ R := by
    have hcalc := Rii153.sourceRegionII_calculus uIn Λ c hΛ
    rw [← hEq] at hcalc
    exact hcalc.1
  have hdu_sm : ContDiffOn ℝ 1 (partialU R φa) R :=
    DoubleNull.contDiffOn_partialU (n := 1) (hsm.of_le (by norm_num)) hD
  let a := vCurve c Λ u
  have hab : a ≤ v := hp.2.2.1
  have hIcc : uIcc a v = Icc a v := uIcc_of_le hab
  have hmap : MapsTo (fun v' : ℝ => (u, v')) (Icc a v) R :=
    fun v' hv' => ⟨hp.1, hp.2.1, hv'.1, hv'.2.trans_lt hp.2.2.2⟩
  have hderiv : ∀ v' ∈ uIcc a v,
      HasDerivWithinAt (fun t => partialU R φa (u, t))
        (partialV R (partialU R φa) (u, v')) (Icc a v) v' := by
    intro v' hv'
    rw [hIcc] at hv'
    have hf := (hdu_sm.differentiableOn (by norm_num) (u, v') (hmap hv')).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun t : ℝ => (u, t)) (0, 1) (Icc a v) v' :=
      (hasDerivWithinAt_const v' (Icc a v) u).prodMk (hasDerivWithinAt_id v' (Icc a v))
    have hc := hf.comp_hasDerivWithinAt v' hline hmap
    simpa only [Function.comp_def, partialV] using hc
  have hcont : ContinuousOn (fun v' => partialV R (partialU R φa) (u, v')) (uIcc a v) := by
    rw [hIcc]
    have hdv_du : ContinuousOn (partialV R (partialU R φa)) R :=
      (DoubleNull.contDiffOn_partialV (n := 0) hdu_sm hD).continuousOn
    exact hdv_du.comp (continuousOn_const.prodMk continuousOn_id) hmap
  rcases eq_or_lt_of_le hab with h_eq | h_lt
  · simp [a, h_eq]
  · have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (a := a) (b := v) (f := fun t => partialU R φa (u, t))
      (f' := fun t => partialV R (partialU R φa) (u, t))
      hab
      (hdu_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hmap)
      (fun t ht => (hderiv t (by rw [hIcc]; exact Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))
      hcont.intervalIntegrable
    exact hFTC.symm

/-- Graph node `P:dv-phi-a-leading-asymptotic#du-phi-a-asymptotic` (arXiv v1 L.1527):
`C²` regularity of the curve trace `φ_𝒞(u) = φ(u, v_𝒞(u))` from `IsDoubleNullSolution 2`. -/
lemma phiC_contDiffOn_two {c Λ uIn : ℝ} (hc : c ≠ 0)
    (RI : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiffOn ℝ 2 φ RI)
    (hmap : MapsTo (fun u : ℝ => (u, vCurve c Λ u)) (Ico uIn 0) RI) :
    ContDiffOn ℝ 2 (fun u => φ (u, vCurve c Λ u)) (Ico uIn 0) := by
  have hvc : ContDiffOn ℝ 2 (vCurve c Λ) (Ico uIn 0) :=
    ((vCurve_contDiffOn_infty hc).of_le (by simp)).mono (fun _ hu => hu.2)
  exact hφ.comp (contDiffOn_id.prodMk hvc) hmap

end CriticalCollapse.Duphia302
