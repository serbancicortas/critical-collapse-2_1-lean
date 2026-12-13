module

public import CriticalCollapse.Proofs.CondRIIE1_CIN.Jets
public import CriticalCollapse.Proofs.RiiEps.FirstStripPrimaryReparam
public import CriticalCollapse.Proofs.RiiEps.LogarithmicTransfer

@[expose] public section

namespace CriticalCollapse.Cond

open Set NCData RiiEps BondiConv2

set_option autoImplicit false

/-- The IIF-PHI slope and the scalar trace give the paired order-zero
estimate on the original chart interval. The integrable logarithm gives
a coefficient independent of the upper endpoint. -/
theorem cin_scalar_error_from_difference {n : ℕ} (hn : 4 ≤ n)
    {a b u ε A C₀ Cbg X Y : ℝ} {T P₀ : Set (ℝ × ℝ)} {Φ φb : ℝ × ℝ → ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b < 0) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hCbg : 0 ≤ Cbg)
    (hT : fixedUSlice T u = Icc a b)
    (hsub : T ⊆ P₀)
    (hmap : MapsTo (fun V : ℝ => (u, V)) (Icc a b) P₀)
    (hΦ : ContDiffOn ℝ 1 Φ T) (hφ : ContDiffOn ℝ 1 φb P₀)
    (hanchor : |Φ (u, a) - (1 - ε) * φb (u, a)| ≤ C₀ * ε)
    (hbd : ∀ V ∈ Icc a b, |partialV P₀ φb (u, V)| ≤ Cbg)
    (hP : ∀ V ∈ Icc a b,
      |differenceV T n ε Φ (fun p => (1 - ε) * φb p) (u, V)| ≤
        A * ε * (X + (1 + Real.log (1 / |V|)) * |V| ^ ((n : ℝ) - 1) * Y)) :
    ∀ V ∈ Icc a b, |Φ (u, V) - (1 - ε) * φb (u, V)| ≤
      (C₀ + 4 * ((4 * (n : ℝ) + 1) * A * (X + Y) + (4 * (n : ℝ) + 1) * Cbg)) * ε := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  let I := Icc a b
  let M := 4 * (n : ℝ) + 1
  let Z := M * A * (X + Y) + M * Cbg
  let F := fun V : ℝ => Φ (u, V) - (1 - ε) * φb (u, V)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hmapT : MapsTo (fun V : ℝ => (u, V)) I T := by
    intro V hV
    change V ∈ fixedUSlice T u
    rwa [hT]
  have hΦs : ContDiffOn ℝ 1 (fun V => Φ (u, V)) I :=
    hΦ.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmapT
  have hφs : ContDiffOn ℝ 1 (fun V => φb (u, V)) I :=
    hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap
  have hF : ContDiffOn ℝ 1 F I := hΦs.sub (contDiffOn_const.mul hφs)
  have hder (V : ℝ) (hV : V ∈ I) :
      |derivWithin F I V| ≤ (2 * Z * ε) * (1 - Real.log (-V)) := by
    have hVneg : V < 0 := hV.2.trans_lt hb
    have hVlow : -1 ≤ V := ha.trans hV.1
    have ht : 0 < -V := neg_pos.mpr hVneg
    have ht1 : -V ≤ 1 := by linarith only [hVlow]
    let ℓ := 1 - Real.log (-V)
    have hℓ : 1 ≤ ℓ := by dsimp [ℓ]; linarith [Real.log_nonpos ht.le ht1]
    let e := partialV T Φ (u, V)
    let g := partialV P₀ φb (u, V)
    let μ := firstChartFactor n ε V
    have hderE := cin_slice_derivative hab hmapT hV
      (hΦ.differentiableOn (by norm_num) _ (hmapT hV))
    have hderB := cin_slice_derivative hab hmap hV
      (hφ.differentiableOn (by norm_num) _ (hmap hV))
    have hScaled : partialV T (fun p => (1 - ε) * φb p) (u, V) = (1 - ε) * g := by
      have h := ((hφs.differentiableOn (by norm_num) V hV).hasDerivWithinAt.const_mul (1 - ε))
      have hbg : DifferentiableWithinAt ℝ (fun p => (1 - ε) * φb p) T (u, V) := by
        exact ((hφ.differentiableOn (by norm_num) _ (hmap hV)).mono hsub).const_mul (1 - ε)
      rw [← cin_slice_derivative hab hmapT hV hbg, h.derivWithin (uniqueDiffOn_Icc hab V hV), hderB]
    have hde : derivWithin F I V = e - (1 - ε) * g := by
      have h := ((hΦs.differentiableOn (by norm_num) V hV).hasDerivWithinAt.sub
        ((hφs.differentiableOn (by norm_num) V hV).hasDerivWithinAt.const_mul (1 - ε)))
      exact (h.derivWithin (uniqueDiffOn_Icc hab V hV)).trans (by rw [hderE, hderB])
    have hμ := first_chart_factor_bounds hnR hε hε1 hVlow hVneg
    have hrow := hP V hV
    rw [differenceV, ← first_chart_factor_inv_source hn hVneg, hScaled, abs_of_neg hVneg,
      one_div, Real.log_inv] at hrow
    have hdiff : |μ - 1| ≤ M * ε * (1 + ℓ) :=
      hμ.2.2.trans (mul_le_mul_of_nonneg_left (by dsimp [ℓ]; linarith) (mul_nonneg hM hε))
    rw [hde, first_chart_difference_identity hnR hε hε1 hVlow hVneg]
    have hh := logarithmic_chart_slope hnR ht ht1 (zero_le_one.trans hℓ) hε hε1
      hA hM hCbg hX hY hμ.2.1 hdiff hrow (hbd V hV)
    exact hh.trans (by
      change Z * ε * (1 + ℓ) ≤ (2 * Z * ε) * ℓ
      calc
        _ ≤ (Z * ε) * (2 * ℓ) := mul_le_mul_of_nonneg_left (by linarith only [hℓ]) (mul_nonneg hZ hε)
        _ = _ := by ring)
  intro V hV
  have hmove : |F V - F a| ≤ 4 * Z * ε := by
    rcases eq_or_lt_of_le hV.1 with rfl | hav
    · simp only [sub_self, abs_zero]; positivity
    · have hsub : Icc a V ⊆ I := fun _ hw => ⟨hw.1, hw.2.trans hV.2⟩
      have hb' := logarithmic_interval_bound ha hav.le (hV.2.trans_lt hb)
        (by positivity : 0 ≤ 2 * Z * ε) (hF.mono hsub) (by
          intro w hw
          have hd := (hF.differentiableOn (by norm_num) w (hsub hw)).hasDerivWithinAt.mono hsub
          rw [hd.derivWithin (uniqueDiffOn_Icc hav w hw)]
          exact hder w (hsub hw))
      linarith only [hb']
  change |F V| ≤ (C₀ + 4 * Z) * ε
  calc
    |F V| = |(F V - F a) + F a| := by rw [sub_add_cancel]
    _ ≤ |F V - F a| + |F a| := abs_add_le _ _
    _ ≤ (C₀ + 4 * Z) * ε := by have h : |F a| ≤ C₀ * ε := hanchor; linarith only [h, hmove]

end CriticalCollapse.Cond
