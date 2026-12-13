module

public import CriticalCollapse.Proofs.BpMon4.BPMON

@[expose] public section

namespace CriticalCollapse.BpTsc

open Set Filter

/-- Graph node BP-FUT, analytic input (BRANCH-POSITIVE L.259-260):
nonpositive incoming partials imply decrease along a contained segment. -/
theorem incoming_le {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    {a b v : ℝ} (hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, (t,v) ∈ D)
    (hsign : ∀ t ∈ Icc a b, partialU D f (t,v) ≤ 0) :
    f (b,v) ≤ f (a,v) := by
  have hi := Energy2.integral_partialU_segment hD hf (a := a) (b := b) (V := v) (by simpa [uIcc_of_le hab] using hseg)
  have hn : (∫ t in a..b, partialU D f (t,v)) ≤ 0 := by
    have h := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hab (f := fun t => -partialU D f (t,v))
      (by intro t ht; exact neg_nonneg.mpr (hsign t ht))
    simpa only [intervalIntegral.integral_neg, neg_nonneg] using h
  linarith

/-- Graph node BP-FUT, analytic input (BRANCH-POSITIVE L.259):
nonpositive outgoing partials imply decrease along a contained segment. -/
theorem outgoing_le {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    {a b u : ℝ} (hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, (u,t) ∈ D)
    (hsign : ∀ t ∈ Icc a b, partialV D f (u,t) ≤ 0) :
    f (u,b) ≤ f (u,a) := by
  have hi := Energy2.integral_partialV_segment hD hf (a := a) (b := b) (u := u) (by simpa [uIcc_of_le hab] using hseg)
  have hn : (∫ t in a..b, partialV D f (u,t)) ≤ 0 := by
    have h := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hab (f := fun t => -partialV D f (u,t))
      (by intro t ht; exact neg_nonneg.mpr (hsign t ht))
    simpa only [intervalIntegral.integral_neg, neg_nonneg] using h
  linarith

/-- Graph node BP-MARG, analytic input (BRANCH-POSITIVE L.253-254):
strictly negative incoming partials imply strict decrease. -/
theorem incoming_lt {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    {a b v : ℝ} (hab : a < b) (hseg : ∀ t ∈ Icc a b, (t,v) ∈ D)
    (hsign : ∀ t ∈ Ioo a b, partialU D f (t,v) < 0) :
    f (b,v) < f (a,v) := by
  have hmaps : ∀ t ∈ uIcc a b, (t,v) ∈ D := by
    simpa [uIcc_of_le hab.le] using hseg
  have hc := (DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hf) hD).continuousOn
  have hint : IntervalIntegrable (fun t => -partialU D f (t,v)) MeasureTheory.volume a b :=
    (hc.comp (continuous_id.prodMk continuous_const).continuousOn hmaps).neg.intervalIntegrable
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on hint
    (fun t ht => neg_pos.mpr (hsign t ht)) hab
  rw [intervalIntegral.integral_neg, Energy2.integral_partialU_segment hD hf hmaps] at hp
  linarith

/-- Graph nodes BP-FUT and BP-MARG, regularity input (BRANCH-POSITIVE L.211):
the outgoing radius partial is C¹ within every development. -/
theorem dvRadius_regular {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) :
    ContDiffOn ℝ 1 (partialV D r) D := by
  have hs := hdev.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by
    have hk := hs.1; norm_cast at hk ⊢; omega)
  exact DoubleNull.contDiffOn_partialV hr2 hs.2.1

/-- Graph node BP-FUT (BRANCH-POSITIVE L.255-261):
every point in the causal future in D of a trapped point is trapped. -/
theorem bpFut {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {x y : ℝ × ℝ} (hx : x ∈ D) (hy : y ∈ D)
    (hxy : x ≤ y) (htrap : partialV D r x < 0) :
    partialV D r y < 0 := by
  have hs := hdev.2.2.2.2.2.1
  have hxd := hdev.2.1 hx
  have hyd := hdev.2.1 hy
  have hsegV : ∀ t ∈ Icc x.2 y.2, (x.1,t) ∈ D := by
    intro t ht
    exact hdev.2.2.2.1 y hy (x.1,t)
      ⟨hxd.1, hxd.2.1.trans ht.1, ht.2.trans hyd.2.2⟩ hxy.1 ht.2
  have hsegU : ∀ t ∈ Icc x.1 y.1, (t,y.2) ∈ D := by
    intro t ht
    exact hdev.2.2.2.1 y hy (t,y.2)
      ⟨hxd.1.trans ht.1, ht.2.trans hyd.2.1, hyd.2.2⟩ ht.2 le_rfl
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hs.2.2.1.of_le (by
    have hk := hs.1; norm_cast at hk ⊢; omega)
  have hqreg : ContDiffOn ℝ 1 (fun p => (Ω2 p)⁻¹ * partialV D r p) D :=
    (hΩ1.inv (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).mul (dvRadius_regular hdev)
  have hq := outgoing_le hs.2.1 hqreg hxy.2 hsegV (by
    intro t ht
    rw [(hs.2.2.2.2.2.2 _ (hsegV t ht)).2.2.2.2]
    exact neg_nonpos.mpr (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (hs.2.2.2.2.2.1 _ (hsegV t ht)).le)
        (hdev.2.2.2.2.2.2.1 _ (hsegV t ht)).1) (sq_nonneg _)))
  have hstart : (Ω2 x)⁻¹ * partialV D r x < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.mpr (hs.2.2.2.2.2.1 x hx)) htrap
  have hmid : partialV D r (x.1,y.2) < 0 := by
    have hneg : (Ω2 (x.1,y.2))⁻¹ * partialV D r (x.1,y.2) < 0 := lt_of_le_of_lt hq hstart
    have hpos := inv_pos.mpr (hs.2.2.2.2.2.1 _ (hsegV y.2 ⟨hxy.2,le_rfl⟩))
    nlinarith
  exact lt_of_le_of_lt (incoming_le hs.2.1 (dvRadius_regular hdev) hxy.1 hsegU
    (fun t ht => (BpMon4.gt08_radiusMixedEquation hdev hΛ (hsegU t ht)).2.1)) hmid

/-- Graph node BP-MARG (BRANCH-POSITIVE L.249-254):
a marginal or trapped off-centre point has strictly trapped points at all
sufficiently small positive incoming displacements. -/
theorem bpMarg {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {u v : ℝ} (hp : (u,v) ∈ D) (huv : u < v)
    (hmarg : partialV D r (u,v) ≤ 0) :
    ∃ ε > 0, ∀ σ ∈ Ioo 0 ε,
      (u+σ,v) ∈ D ∧ partialV D r (u+σ,v) < 0 := by
  obtain ⟨U,hU,hDU⟩ := hdev.2.2.1
  have hpU : (u,v) ∈ U := by rw [hDU] at hp; exact hp.1
  have hopen : IsOpen {t : ℝ | (t,v) ∈ U} := hU.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen u hpU
  refine ⟨min ε (v-u), lt_min hε (sub_pos.mpr huv), ?_⟩
  intro σ hσ
  have hσe : σ < ε := lt_of_lt_of_le hσ.2 (min_le_left _ _)
  have hσv : σ < v-u := lt_of_lt_of_le hσ.2 (min_le_right _ _)
  have hseg : ∀ t ∈ Icc u (u+σ), (t,v) ∈ D := by
    intro t ht
    rw [hDU]
    refine ⟨hball ?_, ?_⟩
    · change dist t u < ε
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    · have hd := hdev.2.1 hp
      exact ⟨hd.1.trans ht.1, by change t ≤ v; linarith [ht.2], hd.2.2⟩
  refine ⟨hseg _ ⟨by linarith [hσ.1],le_rfl⟩, ?_⟩
  have hlt := incoming_lt hdev.2.2.2.2.2.1.2.1 (dvRadius_regular hdev)
    (by linarith [hσ.1] : u < u+σ) hseg (by
      intro t ht
      apply (BpMon4.gt08_radiusMixedEquation hdev hΛ
        (hseg t ⟨ht.1.le,ht.2.le⟩)).2.2
      change ¬ t = v
      linarith [ht.2])
  exact lt_of_lt_of_le hlt hmarg

end CriticalCollapse.BpTsc
