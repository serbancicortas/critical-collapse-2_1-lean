module

public import CriticalCollapse.Proofs.BpMon4.GT08

@[expose] public section

namespace CriticalCollapse.CentreGauge2

open Set

/-- Graph node GT-09(b,c): Ray-v makes the
lapse-weighted outgoing expansion nonincreasing along each outgoing segment. -/
theorem gt09_outgoingFlux_nonincreasing
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ)
    {u a b : ℝ} (hab : a ≤ b) (hseg : ∀ s ∈ Icc a b, (u, s) ∈ D) :
    (Ω2 (u, b))⁻¹ * partialV D r (u, b) ≤
      (Ω2 (u, a))⁻¹ * partialV D r (u, a) := by
  have hs := h.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D :=
    hs.2.2.2.1.of_le (by have hk := hs.1; norm_cast at hk ⊢; omega)
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D :=
    hs.2.2.1.of_le (by have hk := hs.1; norm_cast at hk ⊢; omega)
  have hflux : ContDiffOn ℝ 1 (fun q => (Ω2 q)⁻¹ * partialV D r q) D :=
    (hΩ1.inv (fun q hq => ne_of_gt (hs.2.2.2.2.2.1 q hq))).mul
      (DoubleNull.contDiffOn_partialV (n := 1) hr2 hs.2.1)
  have hftc := Energy2.integral_partialV_segment hs.2.1 hflux (a := a) (b := b)
    (u := u) (by simpa [uIcc_of_le hab] using hseg)
  have hi : 0 ≤ ∫ s in a..b,
      -partialV D (fun q => (Ω2 q)⁻¹ * partialV D r q) (u, s) := by
    apply intervalIntegral.integral_nonneg hab
    intro s hsi
    have hp := hseg s hsi
    rw [(hs.2.2.2.2.2.2 (u, s) hp).2.2.2.2]
    have hΩ := (hs.2.2.2.2.2.1 (u, s) hp).le
    have hr := (h.2.2.2.2.2.2.1 (u, s) hp).1
    simpa only [neg_neg] using
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr hΩ) hr) (sq_nonneg (partialV D φ (u, s))))
  rw [intervalIntegral.integral_neg, hftc] at hi
  linarith

/-- Graph node GT-09(b,c): the outgoing
expansion decreases on an incoming segment, strictly when its length is positive.
The strict derivative is only used in the open segment, away from the centre. -/
theorem gt09_incomingExpansion_decreasing
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hΛ : Λ < 0) {a b v : ℝ} (hab : a ≤ b)
    (hseg : ∀ s ∈ Icc a b, (s, v) ∈ D) :
    partialV D r (b, v) ≤ partialV D r (a, v) ∧
      (a < b → partialV D r (b, v) < partialV D r (a, v)) := by
  have hs := h.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D :=
    hs.2.2.2.1.of_le (by have hk := hs.1; norm_cast at hk ⊢; omega)
  have hdv : ContDiffOn ℝ 1 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hr2 hs.2.1
  have hcont : ContinuousOn (fun s => partialV D r (s, v)) (Icc a b) :=
    hdv.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hseg
  have hanti : StrictAntiOn (fun s => partialV D r (s, v)) (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro s hsi
    rw [interior_Icc] at hsi
    have hp := hseg s ⟨hsi.1.le, hsi.2.le⟩
    have hd := hdv.differentiableOn (by norm_num) (s, v) hp
    have hpath : HasDerivWithinAt (fun x : ℝ => ((x, v) : ℝ × ℝ))
        (1, 0) (Icc a b) s :=
      (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ v)
    have hc0 := hd.hasFDerivWithinAt.comp_hasDerivWithinAt
      (f := fun x : ℝ => (x, v)) s hpath hseg
    have hc : HasDerivWithinAt (fun x => partialV D r (x, v))
        (partialU D (partialV D r) (s, v)) (Icc a b) s := hc0
    rw [(hc.hasDerivAt (Icc_mem_nhds hsi.1 hsi.2)).deriv]
    apply (BpMon4.gt08_radiusMixedEquation h hΛ hp).2.2
    intro hcentre
    have hb := (h.2.1 (hseg b ⟨hab, le_rfl⟩)).2.1
    change s = v at hcentre
    linarith [hsi.2]
  have hstrict : a < b → partialV D r (b, v) < partialV D r (a, v) :=
    fun hlt => hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hlt
  refine ⟨?_, hstrict⟩
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst b; exact le_rfl
  · exact (hstrict hlt).le

/-- Graph node GT-09(b,c): the two-leg future
path lies in a development by its past-set property. -/
theorem gt09_twoLegPath
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ)
    {p q : ℝ × ℝ} (hp : p ∈ D) (hq : q ∈ D) (hpq : p ≤ q) :
    (∀ s ∈ Icc p.2 q.2, (p.1, s) ∈ D) ∧
      (∀ s ∈ Icc p.1 q.1, (s, q.2) ∈ D) := by
  have hpd := h.2.1 hp
  have hqd := h.2.1 hq
  constructor
  · intro s hs
    apply h.2.2.2.1 q hq (p.1, s) _ hpq.1 hs.2
    exact ⟨hpd.1, hpd.2.1.trans hs.1, hs.2.trans hqd.2.2⟩
  · intro s hs
    apply h.2.2.2.1 q hq (s, q.2) _ hs.2 le_rfl
    exact ⟨hpd.1.trans hs.1, hs.2.trans hqd.2.1, hqd.2.2⟩

end CriticalCollapse.CentreGauge2
