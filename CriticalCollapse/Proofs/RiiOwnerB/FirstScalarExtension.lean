module

public import CriticalCollapse.Proofs.RiiOwnerB.SourceMajorants
public import CriticalCollapse.Proofs.RiiOwnerB.VanishingTrace
public import CriticalCollapse.Proofs.RiiOwnerB.MixedScalarBound
public import CriticalCollapse.Proofs.RiiOwnerB.BoundaryBounds

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory DoubleNull

/-- Graph node P:main-proposition-region-ii#dV-phi-first-derivatives
(arXiv v1 L.1752–1759): the source first-scalar bounds and the extended C0
coefficients construct joint continuous extensions of both outgoing scalar
derivatives. The actual matching trace is proved to vanish; the actual
integral majorant is derived from the source strip, rather than assumed. -/
theorem firstScalar_continuous_extensions {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn C A B : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1 : ℝ) 0) (hC : 0 ≤ C) (hA : 0 ≤ A)
    {O R Φ R₀ U₀ V₀ A₀ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (regionIIV n c Λ uIn) O R Φ)
    (hR : ContinuousOn R₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hU : ContinuousOn U₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hV : ContinuousOn V₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hAu : ContinuousOn A₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (eR : EqOn R₀ R (regionIIV n c Λ uIn))
    (eU : EqOn U₀ (partialU (regionIIV n c Λ uIn) R) (regionIIV n c Λ uIn))
    (eV : EqOn V₀ (partialV (regionIIV n c Λ uIn) R) (regionIIV n c Λ uIn))
    (eA : EqOn A₀ (partialU (regionIIV n c Λ uIn) Φ) (regionIIV n c Λ uIn))
    (hRpos : ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn, 0 < R₀ p)
    (hrad : ∀ p ∈ regionIIV n c Λ uIn, |p.1| / 4 ≤ R p ∧ R p ≤ |p.1|)
    (hrv : ∀ p ∈ regionIIV n c Λ uIn,
      |partialV (regionIIV n c Λ uIn) R p| ≤
        C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)))
    (hpu : ∀ p ∈ regionIIV n c Λ uIn,
      |partialU (regionIIV n c Λ uIn) Φ p| ≤ A * |p.1| ^ (-1 : ℝ))
    (hpv : ∀ p ∈ regionIIV n c Λ uIn,
      |partialV (regionIIV n c Λ uIn) Φ p| ≤
        B * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c ^ 2 + 1))) :
    ∃ B₀ H₀ : ℝ × ℝ → ℝ,
      ContinuousOn B₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn B₀ (partialV (regionIIV n c Λ uIn) Φ) (regionIIV n c Λ uIn) ∧
      ContinuousOn H₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn H₀ (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ))
        (regionIIV n c Λ uIn) := by
  let P := regionIIV n c Λ uIn
  let Q := P ∪ coneC0Minus uIn
  let a : ℝ → ℝ := fun V => uCurve c Λ (-|V| ^ (2 * n))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : Continuous a ∧ a 0 = 0 ∧ ∀ V, a V ≤ 0 := matching_endpoint_continuous hn hc hΛ
  have hneg (p : ℝ × ℝ) (hp : p ∈ P) : p.1 < 0 ∧ p.2 < 0 := by
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    exact ⟨H.2.1, H.2.2.2⟩
  have hQneg (p : ℝ × ℝ) (hp : p ∈ Q) : p.2 ≤ 0 := by
    rcases hp with hp | hp
    · exact (hneg p hp).2.le
    · exact hp.2.2.le
  have hPQ : Q ∩ {p | p.2 < 0} = P := by
    ext p
    constructor
    · rintro ⟨hp | hp, hV⟩
      · exact hp
      · exact False.elim ((not_lt_of_ge hp.2.2.ge) hV)
    · exact fun hp => ⟨Or.inl hp, (hneg p hp).2⟩
  have htraceMap : MapsTo (fun p : ℝ × ℝ => (a p.2, p.2)) P P := by
    intro p hp
    have H := regionIIV_horizontal hn hc hΛ hp
    exact H.2 _ ⟨H.1, le_rfl⟩
  let T : ℝ × ℝ → ℝ := fun p => Real.sqrt (R (a p.2, p.2)) * partialV P Φ (a p.2, p.2)
  have hT : ContinuousOn T (Q ∩ {p | p.2 < 0}) := by
    rw [hPQ]
    apply (hsol.2.2.2.1.continuousOn.sqrt.mul
      (contDiffOn_partialV (n := 1) hsol.2.2.2.2.1 hsol.2.1).continuousOn).comp
      ((ha.1.comp continuous_snd).prodMk continuous_snd).continuousOn htraceMap
  let H : ℝ × ℝ → ℝ := fun p => B *
    (|p.2| ^ ((n : ℝ) - 1) + |a p.2| ^ (c ^ 2 + 3 / 2))
  have hHC : ContinuousOn H Q := by
    exact ((((Real.continuous_rpow_const (by linarith : 0 ≤ (n : ℝ) - 1)).comp continuous_snd.abs).add
      ((Real.continuous_rpow_const (by positivity : 0 ≤ c ^ 2 + 3 / 2)).comp
        (ha.1.comp continuous_snd).abs)).const_mul B).continuousOn
  obtain ⟨T₀, hT₀, eT₀, zT₀⟩ := vanishing_trace_extension_of_majorant hQneg hT hHC
    (fun p _ hp => by
      dsimp [H]
      rw [hp, ha.2.1]
      simp only [abs_zero, Real.zero_rpow (by linarith : (n : ℝ) - 1 ≠ 0),
        Real.zero_rpow (by positivity : c ^ 2 + 3 / 2 ≠ 0), zero_add, mul_zero]) (by
      intro p hp hVneg
      have hpP : p ∈ P := by rw [← hPQ]; exact ⟨hp, hVneg⟩
      have ht := htraceMap hpP
      have hm : 0 < |a p.2| := abs_pos.mpr (hneg _ ht).1.ne
      dsimp only [T, H]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      apply (mul_le_mul (Real.sqrt_le_sqrt (hrad _ ht).2) (hpv _ ht)
        (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      have he₁ : Real.sqrt |a p.2| * |a p.2| ^ (-(1 / 2) : ℝ) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm]
        norm_num
      have he₂ : Real.sqrt |a p.2| * |a p.2| ^ (c ^ 2 + 1) = |a p.2| ^ (c ^ 2 + 3 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm]
        congr 1
        ring
      calc
        _ = B * (|p.2| ^ ((n : ℝ) - 1) *
            (Real.sqrt |a p.2| * |a p.2| ^ (-(1 / 2) : ℝ)) +
            Real.sqrt |a p.2| * |a p.2| ^ (c ^ 2 + 1)) := by ring
        _ = _ := by rw [he₁, he₂, mul_one])
  let g : ℝ × ℝ → ℝ := fun p => (1 / (2 * Real.sqrt (R₀ p))) * V₀ p * A₀ p
  have hg : ContinuousOn g Q :=
    ((continuousOn_const.div (hR.sqrt.const_mul 2)
      (fun p hp => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hRpos p hp)).ne')).mul hV).mul hAu
  have eg (p : ℝ × ℝ) (hp : p ∈ P) : g p =
      (1 / (2 * Real.sqrt (R p))) * partialV P R p * partialU P Φ p := by
    dsimp only [g]
    rw [eR hp, eV hp, eA hp]
  have hβ : 0 < 2 - alphaC c := (SmallB151.two_sub_alphaC_mem n hn c hc).1
  have hβeq : 2 - alphaC c = (6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) := by
    dsimp [alphaC]
    rw [hc]
    field_simp
    ring
  have hex := secondScalar_majorant_exponents (n : ℝ) hnR
  dsimp only at hex
  have he₂ : 0 ≤ -(3 / 2 : ℝ) + (2 * (n : ℝ) - 1) * (2 - alphaC c) := by
    rw [← hβeq] at hex
    nlinarith [hex.2.2.2.1]
  obtain ⟨K₁, _, HK₁⟩ := regionII_monomial_bounded hn hc hΛ
    (a := c ^ 2 + 1 / 2) (b := 0) (by norm_num) (by positivity)
  obtain ⟨K₂, _, HK₂⟩ := regionII_monomial_bounded hn hc hΛ
    (a := -(3 / 2 : ℝ)) (b := 2 * (n : ℝ) - 1) (by linarith) he₂
  have hbP (p : ℝ × ℝ) (hp : p ∈ P) : |g p| ≤ C * A * (K₁ + K₂) := by
    rw [eg p hp]
    have hh := dvPhi_integrand_bound (abs_pos.mpr (hneg p hp).1.ne)
      (abs_pos.mpr (hneg p hp).2.ne) (hrad p hp).1 hC (hrv p hp) (hpu p hp)
    apply hh.trans
    have h₁ := HK₁ uIn huIn p (Or.inl hp)
    simp only [Real.rpow_zero, one_mul] at h₁
    exact mul_le_mul_of_nonneg_left (add_le_add h₁ (HK₂ uIn huIn p (Or.inl hp))) (mul_nonneg hC hA)
  have hbQ := regionII_boundary_le hn hc hΛ hg.abs continuousOn_const hbP
  have hI := regionII_moving_integral_continuous hn hc hΛ hg
    (bound := fun _ => C * A * (K₁ + K₂))
    (fun p hp => by simpa only [Real.norm_eq_abs] using hbQ p hp)
    (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  let B₀ : ℝ × ℝ → ℝ := fun p =>
    (T₀ p + ∫ t in p.1..a p.2, g (t, p.2)) / Real.sqrt (R₀ p)
  have hB₀ : ContinuousOn B₀ Q := (hT₀.add hI).div hR.sqrt
    (fun p hp => (Real.sqrt_pos.mpr (hRpos p hp)).ne')
  have eB₀ : EqOn B₀ (partialV P Φ) P := by
    intro p hp
    have hh := regionIIV_horizontal hn hc hΛ hp
    have hid := weightedWave_integral hsol hh.1 hh.2
      (fun t ht => by rw [← eR (hh.2 t ht)]; exact hRpos _ (Or.inl (hh.2 t ht)))
    have heI : (∫ t in p.1..a p.2, g (t, p.2)) =
        ∫ t in p.1..a p.2, (1 / (2 * Real.sqrt (R (t, p.2)))) *
          partialV P R (t, p.2) * partialU P Φ (t, p.2) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hh.1] at ht
      exact eg _ (hh.2 t ht)
    change (T₀ p + _) / Real.sqrt (R₀ p) = _
    rw [eT₀ (by rw [hPQ]; exact hp), eR hp, heI]
    rw [intervalIntegral.integral_symm] at hid
    apply (div_eq_iff (Real.sqrt_pos.mpr (eR hp ▸ hRpos p (Or.inl hp))).ne').2
    dsimp only [T]
    linarith only [hid]
  obtain ⟨H₀, hH₀, eH₀⟩ := mixedScalar_continuous_extension hsol subset_union_left
    hR hU hV hAu hB₀ hRpos eR eU eV eA eB₀
  exact ⟨B₀, H₀, hB₀, eB₀, hH₀, eH₀⟩

end CriticalCollapse.RiiOwnerB
