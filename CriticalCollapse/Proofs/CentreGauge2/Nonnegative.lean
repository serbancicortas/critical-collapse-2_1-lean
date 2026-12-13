module

public import CriticalCollapse.Proofs.CentreGauge2.Transport
public import CriticalCollapse.Proofs.Gt06b.GT06

@[expose] public section

namespace CriticalCollapse.CentreGauge2

open Set

/-- Graph node GT-09, unrestricted-contract
case: when Λ≥0 the radius wave equation makes the outgoing expansion at least
one half everywhere in any development. -/
theorem gt09_expansion_of_nonneg
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hΛ : 0 ≤ Λ) {u v : ℝ} (hp : (u, v) ∈ D) :
    1 / 2 ≤ partialV D r (u, v) := by
  have hdom := h.2.1 hp
  have hs := h.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D :=
    hs.2.2.2.1.of_le (by have hk := hs.1; norm_cast at hk ⊢; omega)
  have hdv : ContDiffOn ℝ 1 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hr2 hs.2.1
  have hseg : ∀ s ∈ uIcc 0 u, (s, v) ∈ D := by
    intro s hsi
    rw [uIcc_of_le hdom.1] at hsi
    exact h.2.2.2.1 (u, v) hp (s, v)
      ⟨hsi.1, hsi.2.trans hdom.2.1, hdom.2.2⟩ hsi.2 le_rfl
  have hftc := Energy2.integral_partialU_segment hs.2.1 hdv hseg
  have hi : 0 ≤ ∫ s in (0 : ℝ)..u, partialU D (partialV D r) (s, v) := by
    apply intervalIntegral.integral_nonneg hdom.1
    intro s hsi
    have hsp := hseg s (by simpa [uIcc_of_le hdom.1] using hsi)
    have hw := (hs.2.2.2.2.2.2 (s, v) hsp).2.1
    have hΩ := (hs.2.2.2.2.2.1 (s, v) hsp).le
    have hr := (h.2.2.2.2.2.2.1 (s, v) hsp).1
    have hn := mul_nonneg (mul_nonneg hΛ hΩ) hr
    linarith
  have hc := Gt06b.gt06_coneRadiusDerivative h
    ⟨hdom.1.trans hdom.2.1, hdom.2.2⟩
  rw [hftc, hc] at hi
  linarith

/-- Graph node GT-09, unrestricted-contract
case: Ray-v and the normalized cone expansion make the cone lapse nondecreasing,
without a sign condition on Λ. -/
theorem gt09_coneLapse_monotone
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ) :
    MonotoneOn (fun v => Ω2 (0, v)) (Icc 0 (2 * R)) := by
  intro a ha b hb hab
  have hseg : ∀ s ∈ Icc a b, (0, s) ∈ D := by
    intro s hs
    exact h.2.2.2.2.1 ⟨rfl, ha.1.trans hs.1, hs.2.trans hb.2⟩
  have hw := gt09_outgoingFlux_nonincreasing h hab hseg
  rw [Gt06b.gt06_coneRadiusDerivative h ha, Gt06b.gt06_coneRadiusDerivative h hb] at hw
  have hΩ := h.2.2.2.2.2.1.2.2.2.2.2.1
  have hpa : (0, a) ∈ D := h.2.2.2.2.1 ⟨rfl, ha.1, ha.2⟩
  have hpb : (0, b) ∈ D := h.2.2.2.2.1 ⟨rfl, hb.1, hb.2⟩
  apply (inv_le_inv₀ (hΩ _ hpb) (hΩ _ hpa)).mp
  linarith

/-- Graph node GT-09, unrestricted-contract
case: the signed radius-wave integration formula on the closed initial cone.
This is the calculation of before replacing Λ by −|Λ|. -/
theorem gt09_coneIncoming_signed
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ)
    {v : ℝ} (hv : v ∈ Icc 0 (2 * R)) :
    partialU D r (0, v) = -1 / 2 + Λ / 4 * ∫ s in (0 : ℝ)..v, Ω2 (0, s) * s := by
  have hs := h.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D :=
    hs.2.2.2.1.of_le (by have hk := hs.1; norm_cast at hk ⊢; omega)
  have hru : ContDiffOn ℝ 1 (partialU D r) D :=
    DoubleNull.contDiffOn_partialU (n := 1) hr2 hs.2.1
  have hseg : ∀ s ∈ uIcc 0 v, (0, s) ∈ D := by
    intro s hsi
    rw [uIcc_of_le hv.1] at hsi
    exact h.2.2.2.2.1 ⟨rfl, hsi.1, hsi.2.trans hv.2⟩
  have hftc := Energy2.integral_partialV_segment hs.2.1 hru hseg
  have hzero : (0, 0) ∈ D := hseg 0 (by simp)
  have hfirst := BPIds2.gt04_centre_firstOrder
    (BPIds2.gt04_regularCentre_of_isDevelopment h) hzero
  have hhalf := Gt06b.gt06_coneRadiusDerivative h
    (show (0 : ℝ) ∈ Icc 0 (2 * R) from ⟨le_rfl, by linarith [h.1]⟩)
  have hcorner : partialU D r (0, 0) = -1 / 2 := by linarith [hfirst.1]
  have heq : (∫ s in (0 : ℝ)..v, partialV D (partialU D r) (0, s)) =
      Λ / 4 * ∫ s in (0 : ℝ)..v, Ω2 (0, s) * s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hsi
    have hp := hseg s hsi
    have hsI : s ∈ Icc 0 (2 * R) := by
      rw [uIcc_of_le hv.1] at hsi
      exact ⟨hsi.1, hsi.2.trans hv.2⟩
    have hcomm := DoubleNull.partialU_partialV_comm hr2 hs.2.1 hp
      (DoubleNull.mem_closure_interior_of_isDevelopment h hp)
    have hw := (hs.2.2.2.2.2.2 (0, s) hp).2.1
    have hr := (Gt06b.gt06_coneRadiusAndScalar h (p := (0, s))
      ⟨rfl, hsI.1, hsI.2⟩).1
    change r (0, s) = s / 2 at hr
    dsimp only
    rw [← hcomm]
    rw [hr] at hw
    nlinarith [hw]
  rw [heq, hcorner] at hftc
  linarith

/-- Graph node GT-09, unrestricted-contract
case: for Λ≥0 the cone mass is strictly less than one. The signed cone formula
and monotone cone lapse bound the integral by Ω²(0,v)v²/2. -/
theorem gt09_coneMass_lt_one_of_nonneg
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hΛ : 0 ≤ Λ) {v : ℝ} (hv : v ∈ Icc 0 (2 * R)) :
    hawkingMass Λ D Ω2 r (0, v) < 1 := by
  have hs := h.2.2.2.2.2.1
  have hp : (0, v) ∈ D := h.2.2.2.2.1 ⟨rfl, hv.1, hv.2⟩
  have hΩ := hs.2.2.2.2.2.1 (0, v) hp
  have hseg : ∀ s ∈ Icc 0 v, (0, s) ∈ D :=
    fun s hs => h.2.2.2.2.1 ⟨rfl, hs.1, hs.2.trans hv.2⟩
  have hcont : ContinuousOn (fun s => Ω2 (0, s) * s) (Icc 0 v) :=
    (hs.2.2.1.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hseg).mul continuousOn_id
  have hconstcont : ContinuousOn (fun s => Ω2 (0, v) * s) (Icc 0 v) :=
    continuousOn_const.mul continuousOn_id
  have hInt : (∫ s in (0 : ℝ)..v, Ω2 (0, s) * s) ≤ Ω2 (0, v) * (v ^ 2 / 2) := by
    have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hv.1
      (hcont.intervalIntegrable_of_Icc hv.1) (hconstcont.intervalIntegrable_of_Icc hv.1)
      (fun s hsI => mul_le_mul_of_nonneg_right
        (gt09_coneLapse_monotone h ⟨hsI.1, hsI.2.trans hv.2⟩ hv hsI.2) hsI.1)
    convert hi using 1
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hru := gt09_coneIncoming_signed h hv
  have hbound : partialU D r (0, v) ≤ -1 / 2 + Λ * Ω2 (0, v) * v ^ 2 / 8 := by
    have hi := mul_le_mul_of_nonneg_left hInt (show 0 ≤ Λ / 4 by positivity)
    rw [hru]
    nlinarith
  have hr := (Gt06b.gt06_coneRadiusAndScalar h (p := (0, v)) ⟨rfl, hv.1, hv.2⟩).1
  have hdv := Gt06b.gt06_coneRadiusDerivative h hv
  have halg : Ω2 (0, v) * (hawkingMass Λ D Ω2 r (0, v) - 1) =
      2 * partialU D r (0, v) - Λ * Ω2 (0, v) * v ^ 2 / 4 := by
    unfold hawkingMass
    rw [hr, hdv]
    field_simp [ne_of_gt hΩ]
    ring
  have hm : Ω2 (0, v) * (hawkingMass Λ D Ω2 r (0, v) - 1) ≤ -1 := by
    rw [halg]
    linarith
  by_contra! hnot
  have hn := mul_nonneg hΩ.le (sub_nonneg.mpr hnot)
  linarith

/-- Graph node GT-09, unrestricted-contract
case: for Λ≥0 every development is regular, and its mass is strictly below one. -/
theorem gt09_regular_of_nonneg
    {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hΛ : 0 ≤ Λ) {u v : ℝ} (hp : (u, v) ∈ D) :
    0 < partialV D r (u, v) ∧ hawkingMass Λ D Ω2 r (u, v) < 1 := by
  have hvpos : 0 < partialV D r (u, v) :=
    lt_of_lt_of_le (by norm_num) (gt09_expansion_of_nonneg h hΛ hp)
  refine ⟨hvpos, ?_⟩
  have hd := h.2.1 hp
  have hs := h.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D :=
    hs.2.2.2.1.of_le (by have hk := hs.1; norm_cast at hk ⊢; omega)
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D :=
    hs.2.2.1.of_le (by have hk := hs.1; norm_cast at hk ⊢; omega)
  have hmass : ContDiffOn ℝ 1 (fun q => hawkingMass Λ D Ω2 r q) D := by
    have hi : ContDiffOn ℝ 1 (fun q => (Ω2 q)⁻¹) D :=
      hΩ1.inv (fun q hq => ne_of_gt (hs.2.2.2.2.2.1 q hq))
    have hu := DoubleNull.contDiffOn_partialU (n := 1) hr2 hs.2.1
    have hv := DoubleNull.contDiffOn_partialV (n := 1) hr2 hs.2.1
    have hr1 : ContDiffOn ℝ 1 r D := hr2.of_le (by norm_num)
    unfold hawkingMass
    fun_prop
  have hseg : ∀ s ∈ uIcc 0 u, (s, v) ∈ D := by
    intro s hsi
    rw [uIcc_of_le hd.1] at hsi
    exact h.2.2.2.1 (u, v) hp (s, v)
      ⟨hsi.1, hsi.2.trans hd.2.1, hd.2.2⟩ hsi.2 le_rfl
  have hftc := Energy2.integral_partialU_segment hs.2.1 hmass hseg
  have hi : 0 ≤ ∫ s in (0 : ℝ)..u,
      -partialU D (fun q => hawkingMass Λ D Ω2 r q) (s, v) := by
    apply intervalIntegral.integral_nonneg hd.1
    intro s hsi
    have hp' := hseg s (by simpa [uIcc_of_le hd.1] using hsi)
    rw [Ident.gt01_hawkingMass_du hs hp']
    have hrv : 0 < partialV D r (s, v) :=
      lt_of_lt_of_le (by norm_num) (gt09_expansion_of_nonneg h hΛ hp')
    have hΩp := hs.2.2.2.2.2.1 (s, v) hp'
    have hrp := (h.2.2.2.2.2.2.1 (s, v) hp').1
    have hprod : 0 ≤ 4 * (Ω2 (s, v))⁻¹ * partialV D r (s, v) * r (s, v) *
        partialU D φ (s, v) ^ 2 := by positivity
    nlinarith [hprod]
  rw [intervalIntegral.integral_neg, hftc] at hi
  have hc := gt09_coneMass_lt_one_of_nonneg h hΛ ⟨hd.1.trans hd.2.1, hd.2.2⟩
  linarith

end CriticalCollapse.CentreGauge2
