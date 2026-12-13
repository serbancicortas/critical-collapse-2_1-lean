module

public import CriticalCollapse.Proofs.CentreGauge2.ConeMono
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section

namespace CriticalCollapse.Mg155

open Set

/-- The Hawking mass of a `C^k` double-null solution (`k ≥ 2`) is `C^1` within `D`. -/
theorem hawkingMass_contDiffOn_one {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) :
    ContDiffOn ℝ 1 (fun q => hawkingMass Λ D Ω2 r q) D := by
  have huni := hsol.2.1
  have hk := hsol.1
  have hrad3 : ContDiffOn ℝ 3 r D := hsol.2.2.2.1.of_le (by norm_cast; omega)
  have hrad2 : ContDiffOn ℝ 2 r D := hrad3.of_le (by norm_num)
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hsol.2.2.1.of_le (by norm_cast; omega)
  have hΩinv : ContDiffOn ℝ 1 (fun q => (Ω2 q)⁻¹) D :=
    ContDiffOn.inv hΩ1 (fun q hq => ne_of_gt (hsol.2.2.2.2.2.1 q hq))
  have hdu : ContDiffOn ℝ 1 (partialU D r) D :=
    DoubleNull.contDiffOn_partialU (n := 1) hrad2 huni
  have hdv : ContDiffOn ℝ 1 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hrad2 huni
  have hr1 : ContDiffOn ℝ 1 r D := hrad2.of_le (by norm_num)
  unfold hawkingMass
  fun_prop

/-- Along an incoming segment `[a,b] × {v} ⊆ D` on which `∂_v r ≥ 0`, the Hawking mass is
nonincreasing: `m(b,v) ≤ m(a,v)` (from `∂_u m = -4 Ω⁻² ∂_v r r (∂_u φ)² ≤ 0`, GT-01). -/
theorem massNonincreasingU {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hr0 : ∀ p ∈ D, 0 ≤ r p) {a b v : ℝ} (hab : a ≤ b)
    (hseg : ∀ t ∈ Icc a b, (t, v) ∈ D)
    (hv : ∀ t ∈ Icc a b, 0 ≤ partialV D r (t, v)) :
    hawkingMass Λ D Ω2 r (b, v) ≤ hawkingMass Λ D Ω2 r (a, v) := by
  have hseg' : ∀ t ∈ uIcc a b, (t, v) ∈ D := by
    intro t ht; rw [uIcc_of_le hab] at ht; exact hseg t ht
  have hftc := Energy2.integral_partialU_segment hsol.2.1
    (hawkingMass_contDiffOn_one hsol) hseg'
  have hnp : ∫ t in a..b, partialU D (fun q => hawkingMass Λ D Ω2 r q) (t, v) ≤ 0 := by
    have hneg : 0 ≤ ∫ t in a..b,
        -partialU D (fun q => hawkingMass Λ D Ω2 r q) (t, v) := by
      apply intervalIntegral.integral_nonneg hab
      intro t ht
      rw [Ident.gt01_hawkingMass_du hsol (hseg t ht)]
      have hΩ := inv_pos.mpr (hsol.2.2.2.2.2.1 _ (hseg t ht))
      have h1 : 0 ≤ (Ω2 (t, v))⁻¹ * partialV D r (t, v) * r (t, v) *
          partialU D φ (t, v) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg hΩ.le (hv t ht)) (hr0 _ (hseg t ht)))
          (sq_nonneg _)
      nlinarith
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  rw [hftc] at hnp
  linarith

/-- Graph node MG-REG (proof L226-L233; WCC2 l.884-887): for
`Λ < 0`, any development of `φ_d` (class `IsDevelopment`, `R > 0` built in) and `ρ₀ ∈ (0,R]`
with `𝔪(φ_d,ρ₀) < 1`, setting `δ := 1 - 𝔪(φ_d,ρ₀)`: `0 < δ ≤ 1`, and at every point of
`D ∩ {v ≤ 2ρ₀}`: `∂_v r > 0`, `∂_u r < 0`, `0 ≤ m ≤ 1 - δ`. No regularity of `φ_d` is
needed (the node's `C^3` hypothesis is dropped; `ρ`-regularity enters only through the
`dataMass` formula). -/
theorem mgReg_regularRegion {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1) :
    0 < 1 - Elem.dataMass Λ R φd ρ₀ ∧ 1 - Elem.dataMass Λ R φd ρ₀ ≤ 1 ∧
    ∀ p ∈ D, p.2 ≤ 2 * ρ₀ →
      0 < partialV D r p ∧ partialU D r p < 0 ∧
      0 ≤ hawkingMass Λ D Ω2 r p ∧
      hawkingMass Λ D Ω2 r p ≤ 1 - (1 - Elem.dataMass Λ R φd ρ₀) := by
  have hsol := h.2.2.2.2.2.1
  have huni := hsol.2.1
  have hr0 : ∀ p ∈ D, 0 ≤ r p := fun p hp => (h.2.2.2.2.2.2.1 p hp).1
  have hρ0R : ρ₀ ∈ Icc 0 R := ⟨hρ₀.1.le, hρ₀.2⟩
  have hmono := (CentreGauge2.mgConeMono_of_neg hΛ h).2
  have hD02 : (0, 2 * ρ₀) ∈ D :=
    h.2.2.2.2.1 ⟨rfl, by linarith [hρ₀.1], by linarith [hρ₀.2]⟩
  -- delta <= 1
  have hm0 : 0 ≤ Elem.dataMass Λ R φd ρ₀ := by
    have := BpMon4.gt08_massNonnegative h hΛ hD02
    rw [CentreGauge2.mgConeMono_mass_eq hΛ h
      ⟨by linarith [hρ₀.1], by linarith [hρ₀.2]⟩] at this
    simpa using this
  refine ⟨by linarith, by linarith, ?_⟩
  intro p hp hpv
  obtain ⟨u, v⟩ := p
  simp only at hpv
  have hdom := h.2.1 hp
  have hu0 : 0 ≤ u := hdom.1
  have huv : u ≤ v := hdom.2.1
  have hvR : v ≤ 2 * R := by linarith [hρ₀.2]
  have hseg : ∀ s ∈ Icc 0 u, (s, v) ∈ D := by
    intro s hs
    exact h.2.2.2.1 (u, v) hp (s, v) ⟨hs.1, hs.2.trans huv, hvR⟩ hs.2 le_rfl
  have hvI : v ∈ Icc 0 (2 * R) := ⟨hu0.trans huv, hvR⟩
  have hconem : hawkingMass Λ D Ω2 r (0, v) ≤ Elem.dataMass Λ R φd ρ₀ := by
    rw [CentreGauge2.mgConeMono_mass_eq hΛ h hvI]
    exact hmono ⟨by linarith [hvI.1], by linarith⟩ hρ0R (by linarith)
  have hcontV : ContinuousOn (fun s => partialV D r (s, v)) (Icc 0 u) := by
    have hrad2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by
      have hk := hsol.1; norm_cast; omega)
    have hdv : ContinuousOn (partialV D r) D :=
      (DoubleNull.contDiffOn_partialV (n := 1) hrad2 huni).continuousOn
    exact hdv.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => hseg s hs)
  have hpos : ∀ s ∈ Icc 0 u, 0 < partialV D r (s, v) := by
    by_contra hcon
    push Not at hcon
    set B : Set ℝ := Icc 0 u ∩ (fun s => partialV D r (s, v)) ⁻¹' Iic 0 with hB
    have hBc : IsClosed B :=
      hcontV.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    obtain ⟨s₀, hs₀, hs₀'⟩ := hcon
    have hBne : B.Nonempty := ⟨s₀, hs₀, hs₀'⟩
    have hBbdd : BddBelow B := ⟨0, fun x hx => hx.1.1⟩
    set s₁ := sInf B with hs₁
    have hs₁B : s₁ ∈ B := hBc.csInf_mem hBne hBbdd
    have hs₁I : s₁ ∈ Icc 0 u := hs₁B.1
    have hs₁le : partialV D r (s₁, v) ≤ 0 := hs₁B.2
    have hs₁pos : 0 < s₁ := by
      rcases hs₁I.1.eq_or_lt with h0 | h0
      · exfalso
        rw [← h0, Gt06b.gt06_coneRadiusDerivative h hvI] at hs₁le
        linarith
      · exact h0
    have hbefore : ∀ t ∈ Ico 0 s₁, 0 < partialV D r (t, v) := by
      intro t ht
      by_contra hne
      push Not at hne
      have htB : t ∈ B := ⟨⟨ht.1, ht.2.le.trans hs₁I.2⟩, hne⟩
      exact absurd (csInf_le hBbdd htB) (not_le.mpr ht.2)
    have hge : 0 ≤ partialV D r (s₁, v) := by
      have hcl : s₁ ∈ closure (Ico 0 s₁) := by
        rw [closure_Ico hs₁pos.ne]; exact ⟨hs₁pos.le, le_rfl⟩
      exact ContinuousWithinAt.closure_le hcl continuousWithinAt_const
        ((hcontV s₁ hs₁I).mono (fun t ht => ⟨ht.1, ht.2.le.trans hs₁I.2⟩))
        (fun t ht => (hbefore t ht).le)
    have hnn : ∀ t ∈ Icc 0 s₁, 0 ≤ partialV D r (t, v) := by
      intro t ht
      rcases ht.2.eq_or_lt with h1 | h1
      · rw [h1]; exact hge
      · exact (hbefore t ⟨ht.1, h1⟩).le
    have hmass := massNonincreasingU hsol hr0 hs₁pos.le
      (fun t ht => hseg t ⟨ht.1, ht.2.trans hs₁I.2⟩) hnn
    have hmem := hseg s₁ hs₁I
    have hdu := BpMon4.gt08_duRadiusNegative h hΛ hmem
    have hΩ := inv_pos.mpr (hsol.2.2.2.2.2.1 _ hmem)
    have hv0 : partialV D r (s₁, v) = 0 := le_antisymm hs₁le hge
    have hmeq : hawkingMass Λ D Ω2 r (s₁, v) = -Λ * r (s₁, v) ^ 2 + 1 := by
      unfold hawkingMass; rw [hv0]; ring
    have hrs : 0 ≤ -Λ * r (s₁, v) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hfin := massNonincreasingU hsol hr0 hu0 hseg (fun t ht => (hpos t ht).le)
  refine ⟨hpos u ⟨hu0, le_rfl⟩, BpMon4.gt08_duRadiusNegative h hΛ hp,
    BpMon4.gt08_massNonnegative h hΛ hp, ?_⟩
  linarith

end CriticalCollapse.Mg155
