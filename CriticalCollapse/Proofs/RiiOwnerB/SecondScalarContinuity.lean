module

public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalarMajorant
public import CriticalCollapse.Proofs.RiiOwnerB.BoundaryBounds

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.2): the literal seven-monomial
majorant is integrable uniformly on the source carrier, including its moving
endpoint coefficient. Thus the extended integrand has a joint continuous
moving integral through C0-minus. -/
theorem secondScalar_integral_continuous_of_majorant {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn G : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1 : ℝ) 0) (hG : 0 ≤ G) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hbound : ∀ p ∈ regionIIV n c Λ uIn, |g p| ≤ G *
      (|p.1| ^ (2 * c ^ 2 + 3 / 2) + |p.2| ^ (4 * (n : ℝ) - 2) * |p.1| ^ (-(5 / 2) : ℝ) +
        (|p.2| ^ ((n : ℝ) - 1) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-(1 / 2) : ℝ)) *
          |p.1| ^ (c ^ 2 + 1 / 2) +
        |p.2| ^ (2 * (n : ℝ) - 2) * |p.1| ^ (-(3 / 2) : ℝ) +
        |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (c ^ 2) +
        |p.2| ^ (3 * (n : ℝ) - 2) * |p.1| ^ (-2 : ℝ) +
        |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (c ^ 2 - 1 / 2))) :
    ContinuousOn (fun p => ∫ t in p.1..uCurve c Λ (-|p.2| ^ (2 * n)), g (t, p.2))
      (regionIIV n c Λ uIn ∪ coneC0Minus uIn) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hβeq : 2 - alphaC c = (6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) := by
    dsimp [alphaC]
    rw [hc]
    field_simp
    ring
  have hex := secondScalar_majorant_exponents (n : ℝ) hnR
  dsimp only at hex
  rw [← hc, ← hβeq] at hex
  obtain ⟨K₁, _, HK₁⟩ := regionII_monomial_bounded hn hc hΛ (a := 2 * c ^ 2 + 3 / 2)
    (b := 0) (by norm_num) (by simpa using hex.1.le)
  obtain ⟨K₂, _, HK₂⟩ := regionII_monomial_bounded hn hc hΛ (a := -(5 / 2 : ℝ))
    (b := 4 * (n : ℝ) - 2) (by linarith) hex.2.1.le
  obtain ⟨K₃, hK₃, HK₃⟩ := regionII_monomial_bounded hn hc hΛ (a := c ^ 2 + 1 / 2)
    (b := 0) (by norm_num) (by simpa using hex.2.2.1.le)
  obtain ⟨K₄, _, HK₄⟩ := regionII_monomial_bounded hn hc hΛ (a := -(3 / 2 : ℝ))
    (b := 2 * (n : ℝ) - 2) (by linarith) hex.2.2.2.1.le
  obtain ⟨K₅, _, HK₅⟩ := regionII_monomial_bounded hn hc hΛ (a := c ^ 2)
    (b := (n : ℝ) - 1) (by linarith) (by nlinarith [hex.2.2.2.2.1])
  obtain ⟨K₆, _, HK₆⟩ := regionII_monomial_bounded hn hc hΛ (a := -2)
    (b := 3 * (n : ℝ) - 2) (by linarith) hex.2.2.2.2.2.1.le
  obtain ⟨K₇, _, HK₇⟩ := regionII_monomial_bounded hn hc hΛ (a := c ^ 2 - 1 / 2)
    (b := 2 * (n : ℝ) - 1) (by linarith) hex.2.2.2.2.2.2.le
  obtain ⟨KM, hKM, HKM⟩ := regionII_monomial_bounded hn hc hΛ (a := -(1 / 2 : ℝ))
    (b := (n : ℝ) - 1) (by linarith) (by
      have H : 0 < (n : ℝ) - 1 := by linarith
      have Hβ := (SmallB151.two_sub_alphaC_mem n hn c hc).1
      nlinarith [hex.2.2.2.1])
  have hbP : ∀ p ∈ regionIIV n c Λ uIn,
      |g p| ≤ G * (K₁ + K₂ + KM * K₃ + K₄ + K₅ + K₆ + K₇) := by
    intro p hp
    have h₁ := HK₁ uIn huIn p (Or.inl hp)
    have h₂ := HK₂ uIn huIn p (Or.inl hp)
    have h₃ := HK₃ uIn huIn p (Or.inl hp)
    have h₄ := HK₄ uIn huIn p (Or.inl hp)
    have h₅ := HK₅ uIn huIn p (Or.inl hp)
    have h₆ := HK₆ uIn huIn p (Or.inl hp)
    have h₇ := HK₇ uIn huIn p (Or.inl hp)
    have hhor := regionIIV_horizontal hn hc hΛ hp
    have hM := HKM uIn huIn (uCurve c Λ (-|p.2| ^ (2 * n)), p.2)
      (Or.inl (hhor.2 _ ⟨hhor.1, le_rfl⟩))
    simp only [Real.rpow_zero, one_mul] at h₁ h₃
    exact (hbound p hp).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂)
        (mul_le_mul hM h₃ (by positivity) hKM.le)) h₄) h₅) h₆) h₇) hG)
  have hbQ := regionII_boundary_le hn hc hΛ hg.abs continuousOn_const hbP
  exact regionII_moving_integral_continuous hn hc hΛ hg
    (fun p hp => by simpa only [Real.norm_eq_abs] using hbQ p hp)
    (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.2): all five extended coefficient
fields and the source estimates construct the joint extension of the actual
I2 integral. The integrable source majorant is proved inside the adapter. -/
theorem secondScalar_actual_integral_extension {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn C A B : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1 : ℝ) 0) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {O R Φ R₀ V₀ VV₀ A₀ H₀ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (regionIIV n c Λ uIn) O R Φ)
    (hR : ContinuousOn R₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hV : ContinuousOn V₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hVV : ContinuousOn VV₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hAu : ContinuousOn A₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hH : ContinuousOn H₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hRpos : ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn, 0 < R₀ p)
    (eR : EqOn R₀ R (regionIIV n c Λ uIn))
    (eV : EqOn V₀ (partialV (regionIIV n c Λ uIn) R) (regionIIV n c Λ uIn))
    (eVV : EqOn VV₀ (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) R))
      (regionIIV n c Λ uIn))
    (eA : EqOn A₀ (partialU (regionIIV n c Λ uIn) Φ) (regionIIV n c Λ uIn))
    (eH : EqOn H₀ (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ))
      (regionIIV n c Λ uIn)) :
    let P := regionIIV n c Λ uIn
    (∀ p ∈ P, |p.1| / 4 ≤ R p) →
    (∀ p ∈ P, |partialV P R p| ≤ C *
      (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) →
    (∀ p ∈ P, |partialV P (partialV P R) p| ≤ C *
      (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) *
        (|p.2| ^ ((n : ℝ) - 1) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-(1 / 2) : ℝ)) +
        |p.2| ^ (2 * (n : ℝ) - 2))) →
    (∀ p ∈ P, |partialU P Φ p| ≤ A * |p.1| ^ (-1 : ℝ)) →
    (∀ p ∈ P, |partialU P (partialV P Φ) p| ≤ B *
      (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c ^ 2))) →
    ∃ I : ℝ × ℝ → ℝ, ContinuousOn I (P ∪ coneC0Minus uIn) ∧
      EqOn I (fun p => ∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1,
        partialV P (fun q => (1 / (2 * Real.sqrt (R q))) * partialV P R q * partialU P Φ q)
          (t, p.2)) P := by
  intro P hrad hrv hvv hpu hpuv
  obtain ⟨g, hg, eg⟩ := secondScalar_integrand_continuous_extension hsol subset_union_left
    (regionIIV_calculus hn hc hΛ).2 hR hV hVV hAu hH hRpos eR eV eVV eA eH
  have hI := secondScalar_integral_continuous_of_majorant hn hc hΛ huIn
    (by positivity : 0 ≤ 4 * C ^ 2 * A + C * A + C * B) hg (by
      intro p hp
      rw [eg hp, secondScalar_integrand_expansion hsol hp ((regionIIV_calculus hn hc hΛ).2 hp)
        (eR hp ▸ hRpos p (Or.inl hp))]
      have hneg := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
      exact secondScalar_pointwise_majorant (abs_pos.mpr hneg.2.1.ne)
        (abs_pos.mpr hneg.2.2.2.ne) (hrad p hp) hC hA hB (by positivity)
        (hrv p hp) (hvv p hp) (hpu p hp) (hpuv p hp))
  refine ⟨fun p => -(∫ t in p.1..uCurve c Λ (-|p.2| ^ (2 * n)), g (t, p.2)), hI.neg, ?_⟩
  intro p hp
  dsimp only
  rw [← intervalIntegral.integral_symm]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_comm, uIcc_of_le (regionIIV_horizontal hn hc hΛ hp).1] at ht
  exact eg ((regionIIV_horizontal hn hc hΛ hp).2 t ht)

end CriticalCollapse.RiiOwnerB
