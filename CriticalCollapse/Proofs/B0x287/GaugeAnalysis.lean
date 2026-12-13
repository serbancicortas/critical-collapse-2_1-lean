module

public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section

namespace CriticalCollapse.B0x287

open Set Filter Topology DoubleNull

/-- Graph node B0-GAUGE, part (b): a continuous
strictly increasing map on the half-open source interval, starting at zero and
converging to b, has image exactly [0,b). -/
theorem gauge_halfOpen_image {a b : ℝ} {f : ℝ → ℝ} (ha : a < 0)
    (hc : ContinuousOn f (Ico a 0)) (hm : StrictMonoOn f (Ico a 0))
    (hf0 : f a = 0) (hlim : Tendsto f (𝓝[<] 0) (𝓝 b)) :
    f '' Ico a 0 = Ico 0 b := by
  have hbound : ∀ u ∈ Ico a 0, f u ≤ b := by
    intro u hu
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT hu.2] with v hv
    exact hm.monotoneOn hu ⟨hu.1.trans hv.1.le, hv.2⟩ hv.1.le
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa only [hf0] using hm.monotoneOn ⟨le_rfl, ha⟩ hu hu.1
    · have hv : (u / 2) ∈ Ico a 0 := ⟨by linarith [hu.1, hu.2], by linarith [hu.2]⟩
      exact (hm hu hv (by linarith [hu.2])).trans_le (hbound _ hv)
  · intro y hy
    have he : ∀ᶠ u in 𝓝[<] 0, y < f u :=
      (hlim.eventually (Ioi_mem_nhds hy.2))
    obtain ⟨u, hyu, hu⟩ := (he.and (Ioo_mem_nhdsLT ha)).exists
    have hsub : Icc a u ⊆ Ico a 0 := fun v hv => ⟨hv.1, hv.2.trans_lt hu.2⟩
    obtain ⟨v, hv, heq⟩ := intermediate_value_Icc hu.1.le (hc.mono hsub)
      (show y ∈ Icc (f a) (f u) by simpa [hf0] using ⟨hy.1, hyu.le⟩)
    exact ⟨v, hsub hv, heq⟩

/-- Graph node B0-GAUGE, part (b) (L.451-458): finite-order inverse function
construction on the half-open interval, using within-domain derivatives at its left end. -/
theorem gauge_halfOpen_diffeo {a b : ℝ} {f : ℝ → ℝ} {k : ℕ} (ha : a < 0)
    (hk : 1 ≤ k) (hc : ContDiffOn ℝ k f (Ico a 0))
    (hd : ∀ u ∈ Ico a 0, 1 ≤ derivWithin f (Ico a 0) u)
    (hf0 : f a = 0) (hlim : Tendsto f (𝓝[<] 0) (𝓝 b)) :
    IsIncrDiffeoOn k f (Function.invFunOn f (Ico a 0)) (Ico a 0) (Ico 0 b) := by
  have hpos : ∀ u ∈ Ico a 0, 0 < derivWithin f (Ico a 0) u :=
    fun u hu => lt_of_lt_of_le zero_lt_one (hd u hu)
  have hnt : (Ico a 0).Nontrivial := by
    refine ⟨a, ⟨le_rfl, ha⟩, a / 2, ⟨by linarith, by linarith⟩, ?_⟩
    linarith
  have h := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Ico hnt hc hk hpos
  rwa [gauge_halfOpen_image ha hc.continuousOn h.strictMonoOn hf0 hlim] at h

/-- Graph node B0-BLOWUP: the inverse of the
increasing half-open gauge diffeomorphism converges to the missing endpoint from below. -/
theorem gauge_inverse_tendsto {a b : ℝ} {f fi : ℝ → ℝ} {k : ℕ}
    (ha : a < 0) (hb : 0 < b)
    (h : IsIncrDiffeoOn k f fi (Ico a 0) (Ico 0 b)) :
    Tendsto fi (𝓝[<] b) (𝓝[<] 0) := by
  have he : ∀ᶠ s in 𝓝[<] b, s ∈ Ico 0 b := by
    filter_upwards [Ioo_mem_nhdsLT hb] with s hs using ⟨hs.1.le, hs.2⟩
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_order.mpr ⟨?_, ?_⟩, he.mono fun s hs => (h.mapsTo_inv hs).2⟩
  · intro l hl
    let u := max (a / 2) (l / 2)
    have hu : u ∈ Ico a 0 := by
      refine ⟨?_, max_lt (by linarith) (by linarith)⟩
      exact le_trans (by linarith) (le_max_left _ _)
    have hlu : l < u := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hfb : f u < b := (h.mapsTo hu).2
    filter_upwards [he, Ioo_mem_nhdsLT hfb] with s hs hsu
    have hi : fi (f u) < fi s := h.symm.strictMonoOn (h.mapsTo hu) hs hsu.1
    rw [h.leftInvOn hu] at hi
    exact hlu.trans hi
  · intro l hl
    filter_upwards [he] with s hs using ((h.mapsTo_inv hs).2.trans hl)

/-- Graph node B0-BLOWUP: the source logarithmic
centre profile, transported by an increasing gauge diffeomorphism, diverges to positive infinity. -/
theorem b0Blowup_fromDiffeomorphism {a b c : ℝ} {f fi : ℝ → ℝ} {k : ℕ}
    {φ : ℝ × ℝ → ℝ} (ha : a < 0) (hb : 0 < b) (hc : 0 < c)
    (h : IsIncrDiffeoOn k f fi (Ico a 0) (Ico 0 b))
    (hcentre : ∀ u ∈ Ico a 0, φ (u, u) = -c * Real.log (-u)) :
    (∀ s ∈ Ico 0 b, φ (fi s, fi s) = -c * Real.log (-fi s)) ∧
    Tendsto (fun s => φ (fi s, fi s)) (𝓝[<] b) atTop := by
  have hi := gauge_inverse_tendsto ha hb h
  have hlog : Tendsto (fun s => Real.log (-fi s)) (𝓝[<] b) atBot := by
    have hh := Real.tendsto_log_nhdsLT_zero.comp hi
    simpa only [Real.log_neg_eq_log, Function.comp_def] using hh
  have hdiv : Tendsto (fun s => -c * Real.log (-fi s)) (𝓝[<] b) atTop := by
    have hh := (tendsto_neg_atBot_atTop.comp hlog).const_mul_atTop hc
    simpa only [Function.comp_apply, mul_neg, neg_mul] using hh
  refine ⟨fun s hs => hcentre _ (h.mapsTo_inv hs), hdiv.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hb] with s hs
  exact (hcentre _ (h.mapsTo_inv ⟨hs.1.le, hs.2⟩)).symm

end CriticalCollapse.B0x287
