module

public import CriticalCollapse.Proofs.Paste1D.Paste1D

@[expose] public section

/-!
The perturbation profile used in the positive branch. Its carrier is the integral in
 L.176-179, extended by zero below the cutoff.
-/

namespace CriticalCollapse.Chi

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff
open scoped Pointwise
open scoped Interval

/-- The profile `2^p ∫_{ρ_*}^ρ (s-ρ_*)^p s^(-1/2) ds` above `ρ_*`, and zero below;
source: L.176-179. -/
noncomputable def profile (p : ℕ) (rhoStar x : ℝ) : ℝ :=
  if rhoStar ≤ x then
    (2 : ℝ) ^ p * ∫ s in rhoStar..x, (s - rhoStar) ^ p / Real.sqrt s
  else 0

/-- Graph node BP-chi ( L.176-179): the profile vanishes
at and below the cutoff. -/
theorem profile_eq_zero_of_le (p : ℕ) {rhoStar x : ℝ} (hx : x ≤ rhoStar) :
    profile p rhoStar x = 0 := by
  unfold profile
  by_cases h : rhoStar ≤ x
  · have hEq : x = rhoStar := le_antisymm hx h
    subst x
    simp
  · simp [h]

/-- Graph node BP-chi ( L.180-181): the integrand is smooth
on the closed upper interval, which stays strictly positive when the cutoff is positive. -/
theorem integrand_contDiffOn {p : ℕ} {rhoStar right : ℝ} (hpos : 0 < rhoStar)
    (_hr : rhoStar ≤ right) :
    ContDiffOn ℝ ⊤ (fun s : ℝ => (s - rhoStar) ^ p / Real.sqrt s) (Icc rhoStar right) := by
  have hs : ∀ s ∈ Icc rhoStar right, 0 < s := fun s hs => lt_of_lt_of_le hpos hs.1
  have hsn : ∀ s ∈ Icc rhoStar right, s ≠ 0 := fun s h => (hs s h).ne'
  have hsq : ∀ s ∈ Icc rhoStar right, Real.sqrt s ≠ 0 :=
    fun s h => (Real.sqrt_pos.2 (hs s h)).ne'
  fun_prop (disch := aesop)

/-- Graph node BP-chi ( L.180-181): above the cutoff the
first derivative of the integral profile is its source integrand. -/
theorem profile_hasDerivAt {p : ℕ} {rhoStar x : ℝ} (hpos : 0 < rhoStar)
    (hcut : rhoStar < x) :
    HasDerivAt (profile p rhoStar)
      ((2 : ℝ) ^ p * (x - rhoStar) ^ p / Real.sqrt x) x := by
  let g : ℝ → ℝ := fun s => (s - rhoStar) ^ p / Real.sqrt s
  have hxpos : 0 < x := hpos.trans hcut
  have hcont : ContinuousAt g x := by
    dsimp [g]
    have hsqrt : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hxpos).ne'
    fun_prop (disch := aesop)
  have hcontOn : ContinuousOn g (Ioi rhoStar) := by
    intro y hy
    dsimp [g]
    have hypos : 0 < y := hpos.trans hy
    have hsqrt : Real.sqrt y ≠ 0 := (Real.sqrt_pos.2 hypos).ne'
    fun_prop (disch := aesop)
  have hInt : IntervalIntegrable g volume rhoStar x :=
    (integrand_contDiffOn (p := p) hpos hcut.le).continuousOn
      |>.intervalIntegrable_of_Icc (μ := volume) hcut.le
  have hbase := intervalIntegral.integral_hasDerivAt_right hInt
    (hcontOn.stronglyMeasurableAtFilter isOpen_Ioi x hcut) hcont
  have heq : (fun y => profile p rhoStar y) =ᶠ[𝓝 x]
      (fun y => (2 : ℝ) ^ p * ∫ s in rhoStar..y, g s) := by
    filter_upwards [Ioi_mem_nhds hcut] with y hy
    simp [profile, g, le_of_lt hy]
  have hscaled := hbase.const_mul ((2 : ℝ) ^ p)
  have hout := hscaled.congr_of_eventuallyEq heq
  convert hout using 1
  · simp [g]
    ring

/-- Graph node BP-chi ( L.180-181): the integral profile is
smooth in the open region strictly above its positive cutoff. -/
theorem profile_contDiffOn_above {p : ℕ} {rhoStar : ℝ} (hpos : 0 < rhoStar) :
    ContDiffOn ℝ ∞ (profile p rhoStar) (Ioi rhoStar) := by
  have hd : DifferentiableOn ℝ (profile p rhoStar) (Ioi rhoStar) := by
    intro x hx
    exact (profile_hasDerivAt hpos hx).differentiableAt.differentiableWithinAt
  have hformula : EqOn (deriv (profile p rhoStar))
      (fun x => (2 : ℝ) ^ p * (x - rhoStar) ^ p / Real.sqrt x) (Ioi rhoStar) := by
    intro x hx
    exact (profile_hasDerivAt hpos hx).deriv
  have hsmooth : ContDiffOn ℝ ∞
      (fun x => (2 : ℝ) ^ p * (x - rhoStar) ^ p / Real.sqrt x) (Ioi rhoStar) := by
    intro x hx
    have hxpos : 0 < x := hpos.trans hx
    have hsqrt : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hxpos).ne'
    fun_prop (disch := aesop)
  have hderiv : ContDiffOn ℝ ∞ (deriv (profile p rhoStar)) (Ioi rhoStar) :=
    hsmooth.congr hformula
  exact (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).2 ⟨hd, hderiv⟩

/-- Graph node BP-chi ( L.180-183): on a closed upper interval,
the within derivative is the profile integrand, including the one-sided derivative at both ends. -/
theorem profile_derivWithin_upper {p : ℕ} {rhoStar right x : ℝ}
    (hpos : 0 < rhoStar) (hr : rhoStar < right) (hx : x ∈ Icc rhoStar right) :
    derivWithin (profile p rhoStar) (Icc rhoStar right) x =
      (2 : ℝ) ^ p * (x - rhoStar) ^ p / Real.sqrt x := by
  let g : ℝ → ℝ := fun s => (s - rhoStar) ^ p / Real.sqrt s
  have hg : ContinuousOn g (Icc rhoStar right) :=
    (integrand_contDiffOn (p := p) (right := right) hpos hr.le).continuousOn
  have hInt : IntervalIntegrable g volume rhoStar x :=
    (hg.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1
  have hmeas := hg.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc x
  have hcont := hg.continuousWithinAt hx
  haveI : Fact (x ∈ Icc rhoStar right) := ⟨hx⟩
  have hderiv := intervalIntegral.derivWithin_integral_right hInt hmeas hcont
    (uniqueDiffOn_Icc hr x hx)
  have heq : EqOn (profile p rhoStar)
      (fun y => (2 : ℝ) ^ p * ∫ s in rhoStar..y, g s) (Icc rhoStar right) := by
    intro y hy
    simp [profile, g, hy.1]
  rw [derivWithin_congr heq (heq hx), derivWithin_const_mul_field]
  rw [hderiv]
  simp [g]
  ring

/-- Graph node BP-chi ( L.180-183): the profile has its
one-sided derivative on the whole closed upper interval. -/
theorem profile_hasDerivWithinAt_upper {p : ℕ} {rhoStar right x : ℝ}
    (hpos : 0 < rhoStar) (hr : rhoStar < right) (hx : x ∈ Icc rhoStar right) :
    HasDerivWithinAt (profile p rhoStar)
      ((2 : ℝ) ^ p * (x - rhoStar) ^ p / Real.sqrt x) (Icc rhoStar right) x := by
  let g : ℝ → ℝ := fun s => (s - rhoStar) ^ p / Real.sqrt s
  have hg : ContinuousOn g (Icc rhoStar right) :=
    (integrand_contDiffOn (p := p) (right := right) hpos hr.le).continuousOn
  have hInt : IntervalIntegrable g volume rhoStar x :=
    (hg.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1
  have hmeas := hg.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc x
  have hcont := hg.continuousWithinAt hx
  haveI : Fact (x ∈ Icc rhoStar right) := ⟨hx⟩
  have hbase := intervalIntegral.integral_hasDerivWithinAt_right
    (s := Icc rhoStar right) (t := Icc rhoStar right) hInt hmeas hcont
  have hscale := hbase.const_mul ((2 : ℝ) ^ p)
  have hmem : Icc rhoStar right ∈ 𝓝[Icc rhoStar right] x := self_mem_nhdsWithin
  have heq : (fun y => profile p rhoStar y) =ᶠ[𝓝[Icc rhoStar right] x]
      (fun y => (2 : ℝ) ^ p * ∫ s in rhoStar..y, g s) := by
    filter_upwards [hmem] with y hy
    simp [profile, g, hy.1]
  have hxEq : profile p rhoStar x =
      (2 : ℝ) ^ p * ∫ s in rhoStar..x, g s := by simp [profile, g, hx.1]
  have hout := (hscale.congr_of_eventuallyEq heq) hxEq
  convert hout using 1 <;> simp [g] <;> ring

/-- Graph node BP-chi ( L.180-183): the profile is smooth up
to both ends of a closed upper interval. -/
theorem profile_contDiffOn_upper {p : ℕ} {rhoStar right : ℝ}
    (hpos : 0 < rhoStar) (hr : rhoStar < right) :
    ContDiffOn ℝ ∞ (profile p rhoStar) (Icc rhoStar right) := by
  have hdiff : DifferentiableOn ℝ (profile p rhoStar) (Icc rhoStar right) := by
    intro x hx
    exact (profile_hasDerivWithinAt_upper hpos hr hx).differentiableWithinAt
  have hformula : EqOn (derivWithin (profile p rhoStar) (Icc rhoStar right))
      (fun x => (2 : ℝ) ^ p * (x - rhoStar) ^ p / Real.sqrt x) (Icc rhoStar right) := by
    intro x hx
    exact profile_derivWithin_upper hpos hr hx
  have hsmooth : ContDiffOn ℝ ∞
      (fun x => (2 : ℝ) ^ p * (x - rhoStar) ^ p / Real.sqrt x) (Icc rhoStar right) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hpos hx.1
    have hsqrt : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hxpos).ne'
    fun_prop (disch := aesop)
  have hderiv : ContDiffOn ℝ ∞
      (derivWithin (profile p rhoStar) (Icc rhoStar right)) (Icc rhoStar right) :=
    hsmooth.congr hformula
  exact (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hr)).2 ⟨hdiff, hderiv⟩

/-- Graph node BP-chi ( L.183): the zero piece and the
integral piece paste to a `C^1` profile on the full interval using `bpChi_paste1D`. -/
theorem profile_contDiffOn_one {p : ℕ} {rhoStar right : ℝ}
    (hp : 1 ≤ p) (hpos : 0 < rhoStar) (hr : rhoStar < right) :
    ContDiffOn ℝ 1 (profile p rhoStar) (Icc 0 right) := by
  have hleft : ContDiffOn ℝ 1 (profile p rhoStar) (Icc 0 rhoStar) := by
    have hz : EqOn (profile p rhoStar) (fun _ => (0 : ℝ)) (Icc 0 rhoStar) := by
      intro x hx
      exact profile_eq_zero_of_le p hx.2
    exact contDiffOn_const.congr hz
  have hright : ContDiffOn ℝ 1 (profile p rhoStar) (Icc rhoStar right) :=
    (profile_contDiffOn_upper hpos hr).of_le (by norm_num)
  have hleftD : derivWithin (profile p rhoStar) (Icc 0 rhoStar) rhoStar = 0 := by
    have hz : EqOn (profile p rhoStar) (fun _ => (0 : ℝ)) (Icc 0 rhoStar) := by
      intro x hx
      exact profile_eq_zero_of_le p hx.2
    rw [derivWithin_congr hz (by simp [profile_eq_zero_of_le p le_rfl])]
    simp
  have hrightD : derivWithin (profile p rhoStar) (Icc rhoStar right) rhoStar = 0 := by
    rw [profile_derivWithin_upper hpos hr ⟨le_rfl, hr.le⟩]
    simp [Nat.ne_of_gt hp]
  have hmatch : ∀ j ≤ 1,
      iteratedDerivWithin j (profile p rhoStar) (Icc 0 rhoStar) rhoStar =
        iteratedDerivWithin j (profile p rhoStar) (Icc rhoStar right) rhoStar := by
    intro j hj
    interval_cases j
    · simp [iteratedDerivWithin_zero, profile_eq_zero_of_le p le_rfl]
    · calc
        iteratedDerivWithin 1 (profile p rhoStar) (Icc 0 rhoStar) rhoStar =
            derivWithin (profile p rhoStar) (Icc 0 rhoStar) rhoStar := by
              rw [iteratedDerivWithin_one]
        _ = derivWithin (profile p rhoStar) (Icc rhoStar right) rhoStar := by rw [hleftD, hrightD]
        _ = iteratedDerivWithin 1 (profile p rhoStar) (Icc rhoStar right) rhoStar := by
              rw [iteratedDerivWithin_one]
  exact CriticalCollapse.Paste1D.bpChi_paste1D 1 hleft hright hmatch

/-- Graph node BP-chi ( L.180-185): the zero-order source
bound for the profile on and above the cutoff. -/
theorem profile_abs_bound {p : ℕ} {rhoStar x : ℝ} (hpos : 0 < rhoStar)
    (hcut : rhoStar ≤ x) :
    |profile p rhoStar x| ≤ (2 : ℝ) ^ p * (x - rhoStar) ^ (p + 1) / Real.sqrt rhoStar := by
  let g : ℝ → ℝ := fun s => (s - rhoStar) ^ p / Real.sqrt s
  have hC : 0 ≤ (x - rhoStar) ^ p / Real.sqrt rhoStar := by positivity
  have hbound : ∀ s ∈ Ι rhoStar x, ‖g s‖ ≤ (x - rhoStar) ^ p / Real.sqrt rhoStar := by
    intro s hs
    have hss : rhoStar < s ∧ s ≤ x := by
      simpa [uIoc_of_le hcut] using hs
    have hs' : rhoStar ≤ s ∧ s ≤ x := ⟨hss.1.le, hss.2⟩
    have hn0 : 0 ≤ s - rhoStar := sub_nonneg.mpr hs'.1
    have hn1 : 0 ≤ x - rhoStar := sub_nonneg.mpr hcut
    have hpow : (s - rhoStar) ^ p ≤ (x - rhoStar) ^ p := by
      exact pow_le_pow_left₀ hn0 (sub_le_sub_right hs'.2 rhoStar) _
    have hsroot : Real.sqrt rhoStar ≤ Real.sqrt s := Real.sqrt_le_sqrt hs'.1
    have hsrootpos : 0 < Real.sqrt rhoStar := Real.sqrt_pos.2 hpos
    have hsrootpos' : 0 < Real.sqrt s := Real.sqrt_pos.2 (lt_of_lt_of_le hpos hs'.1)
    have hnormg : ‖g s‖ = (s - rhoStar) ^ p / Real.sqrt s := by
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hn0, abs_of_pos hsrootpos']
    rw [hnormg]
    calc
      (s - rhoStar) ^ p / Real.sqrt s ≤ (x - rhoStar) ^ p / Real.sqrt s :=
        div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg s)
      _ ≤ (x - rhoStar) ^ p / Real.sqrt rhoStar :=
        div_le_div_of_nonneg_left (pow_nonneg hn1 p) hsrootpos hsroot
  have hInt : IntervalIntegrable g volume rhoStar x :=
    (integrand_contDiffOn (p := p) hpos hcut).continuousOn.intervalIntegrable_of_Icc
      (μ := volume) hcut
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hformula : profile p rhoStar x =
      (2 : ℝ) ^ p * ∫ s in rhoStar..x, g s := by simp [profile, g, hcut]
  rw [hformula, abs_mul, abs_of_nonneg (by positivity)]
  have hnorm' : |∫ s in rhoStar..x, g s| ≤
      ((x - rhoStar) ^ p / Real.sqrt rhoStar) * |x - rhoStar| := by
    simpa [Real.norm_eq_abs] using hnorm
  calc
    (2 : ℝ) ^ p * |∫ s in rhoStar..x, g s| ≤
      (2 : ℝ) ^ p * ((x - rhoStar) ^ p / Real.sqrt rhoStar * |x - rhoStar|) :=
        mul_le_mul_of_nonneg_left hnorm' (by positivity)
    _ = (2 : ℝ) ^ p * (x - rhoStar) ^ (p + 1) / Real.sqrt rhoStar := by
      rw [abs_of_nonneg (sub_nonneg.mpr hcut)]
      rw [pow_succ]
      ring

/-- Graph node BP-chi ( L.179): the zero-order bound on the
fixed interval `[rhoStar,right]`. -/
theorem profile_abs_bound_on_interval {p : ℕ} {rhoStar right x : ℝ}
    (hpos : 0 < rhoStar) (hr : rhoStar ≤ right) (hx : x ∈ Icc rhoStar right) :
    |profile p rhoStar x| ≤ (2 : ℝ) ^ p * (right - rhoStar) ^ (p + 1) / Real.sqrt rhoStar := by
  calc
    |profile p rhoStar x| ≤ (2 : ℝ) ^ p * (x - rhoStar) ^ (p + 1) / Real.sqrt rhoStar :=
      profile_abs_bound hpos hx.1
    _ ≤ (2 : ℝ) ^ p * (right - rhoStar) ^ (p + 1) / Real.sqrt rhoStar := by
      have hx0 : 0 ≤ x - rhoStar := sub_nonneg.mpr hx.1
      have hr0 : 0 ≤ right - rhoStar := sub_nonneg.mpr hr
      have hpow : (x - rhoStar) ^ (p + 1) ≤ (right - rhoStar) ^ (p + 1) := by
        exact pow_le_pow_left₀ hx0 (sub_le_sub_right hx.2 rhoStar) _
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) (Real.sqrt_nonneg rhoStar))

/-- Graph node BP-chi ( L.179): the first derivative obeys
the `j = 1` instance of the source derivative bound. -/
theorem profile_first_derivative_bound {p : ℕ} {rhoStar right x : ℝ}
    (hpos : 0 < rhoStar) (hr : rhoStar < right) (hx : x ∈ Icc rhoStar right) :
    |derivWithin (profile p rhoStar) (Icc rhoStar right) x| ≤
      (2 : ℝ) ^ p * (right - rhoStar) ^ p / Real.sqrt rhoStar := by
  rw [profile_derivWithin_upper hpos hr hx]
  have hx0 : 0 ≤ x - rhoStar := sub_nonneg.mpr hx.1
  have hr0 : 0 ≤ right - rhoStar := sub_nonneg.mpr hr.le
  have hpow : (x - rhoStar) ^ p ≤ (right - rhoStar) ^ p := by
    exact pow_le_pow_left₀ hx0 (sub_le_sub_right hx.2 rhoStar) _
  have hsroot : Real.sqrt rhoStar ≤ Real.sqrt x := Real.sqrt_le_sqrt hx.1
  have hsrootpos : 0 < Real.sqrt rhoStar := Real.sqrt_pos.2 hpos
  have hsrootx : 0 < Real.sqrt x := Real.sqrt_pos.2 (lt_of_lt_of_le hpos hx.1)
  rw [abs_div, abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hx0 p)),
    abs_of_pos hsrootx]
  calc
    (2 : ℝ) ^ p * (x - rhoStar) ^ p / Real.sqrt x ≤
      (2 : ℝ) ^ p * (right - rhoStar) ^ p / Real.sqrt x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
          (Real.sqrt_nonneg x)
    _ ≤ (2 : ℝ) ^ p * (right - rhoStar) ^ p / Real.sqrt rhoStar :=
      div_le_div_of_nonneg_left (by positivity) hsrootpos hsroot

/-- Graph node BP-chi ( L.180-183): every derivative of
order below `p` of the upper integrand vanishes at the cutoff. -/
theorem integrand_trace_zero {p k : ℕ} {rhoStar right : ℝ}
    (hk : k < p) (hpos : 0 < rhoStar) (hr : rhoStar < right) :
    iteratedDerivWithin k (fun x : ℝ => (x - rhoStar) ^ p / Real.sqrt x)
      (Icc rhoStar right) rhoStar = 0 := by
  let s : Set ℝ := Icc rhoStar right
  let a : ℝ → ℝ := fun x => (x - rhoStar) ^ p
  let b : ℝ → ℝ := fun x => (Real.sqrt x)⁻¹
  have ha : ContDiffWithinAt ℝ (k : ℕ∞ω) a s rhoStar := by
    dsimp [a]
    fun_prop
  have hb : ContDiffWithinAt ℝ (k : ℕ∞ω) b s rhoStar := by
    dsimp [b]
    have hsqrt : Real.sqrt rhoStar ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    fun_prop (disch := aesop)
  have hEq : (fun x : ℝ => (x - rhoStar) ^ p / Real.sqrt x) = a * b := by
    funext x
    simp [a, b, div_eq_mul_inv]
  rw [hEq]
  rw [iteratedDerivWithin_mul (hx := show rhoStar ∈ Icc rhoStar right from ⟨le_rfl, hr.le⟩)
    (h := uniqueDiffOn_Icc hr) ha hb]
  apply Finset.sum_eq_zero
  intro i hi
  have hip : i < p := by
    have hi' : i ≤ k := by simpa using hi
    omega
  have hpow : iteratedDerivWithin i a s rhoStar =
      iteratedDerivWithin i (fun x : ℝ => x ^ p) (-rhoStar +ᵥ s) 0 := by
    have htrans := iteratedDerivWithin_comp_sub_const (n := i) (s := s)
      (f := fun x : ℝ => x ^ p) (c := rhoStar)
    simpa [a] using congrFun htrans rhoStar
  have htransSet : -rhoStar +ᵥ s = Icc 0 (right - rhoStar) := by
    ext y
    simp [s]
    intro hy0
    constructor
    · intro hy
      linarith
    · intro hy
      linarith
  have htransPos : 0 < right - rhoStar := sub_pos.mpr hr
  rw [hpow, htransSet]
  rw [iteratedDerivWithin_pow
    (hx := show (0 : ℝ) ∈ Icc 0 (right - rhoStar) from ⟨le_rfl, htransPos.le⟩)
    (h := uniqueDiffOn_Icc htransPos)]
  have hsub : p - i ≠ 0 := by omega
  simp [hsub]

/-- Graph node BP-chi ( L.182-183): the first nonzero upper
integrand trace gives the jump coefficient. -/
theorem integrand_trace_at_order {p : ℕ} {rhoStar right : ℝ}
    (hpos : 0 < rhoStar) (hr : rhoStar < right) :
    iteratedDerivWithin p (fun x : ℝ => (x - rhoStar) ^ p / Real.sqrt x)
      (Icc rhoStar right) rhoStar = p.factorial / Real.sqrt rhoStar := by
  let s : Set ℝ := Icc rhoStar right
  let a : ℝ → ℝ := fun x => (x - rhoStar) ^ p
  let b : ℝ → ℝ := fun x => (Real.sqrt x)⁻¹
  have ha : ContDiffWithinAt ℝ (p : ℕ∞ω) a s rhoStar := by
    dsimp [a]
    fun_prop
  have hb : ContDiffWithinAt ℝ (p : ℕ∞ω) b s rhoStar := by
    dsimp [b]
    have hsqrt : Real.sqrt rhoStar ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    fun_prop (disch := aesop)
  have hEq : (fun x : ℝ => (x - rhoStar) ^ p / Real.sqrt x) = a * b := by
    funext x
    simp [a, b, div_eq_mul_inv]
  rw [hEq]
  rw [iteratedDerivWithin_mul
    (hx := show rhoStar ∈ Icc rhoStar right from ⟨le_rfl, hr.le⟩)
    (h := uniqueDiffOn_Icc hr) ha hb]
  have hsum := Finset.sum_eq_single p
    (s := Finset.range (p + 1))
    (f := fun i => (p.choose i : ℝ) *
      iteratedDerivWithin i a s rhoStar * iteratedDerivWithin (p - i) b s rhoStar)
  rw [hsum]
  · have hpow : iteratedDerivWithin p a s rhoStar = p.factorial := by
      have htrans : iteratedDerivWithin p a s rhoStar =
          iteratedDerivWithin p (fun x : ℝ => x ^ p) (-rhoStar +ᵥ s) 0 := by
        have ht := iteratedDerivWithin_comp_sub_const (n := p) (s := s)
          (f := fun x : ℝ => x ^ p) (c := rhoStar)
        simpa [a] using congrFun ht rhoStar
      have hset : -rhoStar +ᵥ s = Icc 0 (right - rhoStar) := by
        ext y
        simp [s]
        intro hy
        constructor <;> intro h <;> linarith
      rw [htrans, hset, iteratedDerivWithin_pow
        (hx := show (0 : ℝ) ∈ Icc 0 (right - rhoStar) from
          ⟨le_rfl, sub_nonneg.mpr hr.le⟩)
        (h := uniqueDiffOn_Icc (sub_pos.mpr hr))]
      simp [Nat.descFactorial_self]
    rw [hpow]
    simp [b, iteratedDerivWithin_zero, s]
    field_simp [Real.sqrt_pos.2 hpos]
  · intro i hi hpne
    have hip : i < p := by
      simp only [Finset.mem_range] at hi
      omega
    have hpow : iteratedDerivWithin i a s rhoStar = 0 := by
      have htrans : iteratedDerivWithin i a s rhoStar =
          iteratedDerivWithin i (fun x : ℝ => x ^ p) (-rhoStar +ᵥ s) 0 := by
        have ht := iteratedDerivWithin_comp_sub_const (n := i) (s := s)
          (f := fun x : ℝ => x ^ p) (c := rhoStar)
        simpa [a] using congrFun ht rhoStar
      have hset : -rhoStar +ᵥ s = Icc 0 (right - rhoStar) := by
        ext y
        simp [s]
        intro hy
        constructor <;> intro h <;> linarith
      rw [htrans, hset, iteratedDerivWithin_pow
        (hx := show (0 : ℝ) ∈ Icc 0 (right - rhoStar) from
          ⟨le_rfl, sub_nonneg.mpr hr.le⟩)
        (h := uniqueDiffOn_Icc (sub_pos.mpr hr))]
      have hne : p - i ≠ 0 := by omega
      simp [hne]
    simp [hpow]
  · simp

/-- Graph node BP-chi ( L.182-183): all right-hand profile
traces through order `p` vanish at the cutoff. -/
theorem profile_upper_trace_zero {p j : ℕ} {rhoStar right : ℝ}
    (hj : j ≤ p) (hpos : 0 < rhoStar) (hr : rhoStar < right) :
    iteratedDerivWithin j (profile p rhoStar) (Icc rhoStar right) rhoStar = 0 := by
  by_cases hj0 : j = 0
  · subst j
    simp [profile_eq_zero_of_le p le_rfl]
  have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hm : m < p := by omega
  rw [iteratedDerivWithin_succ']
  have hEq : EqOn (derivWithin (profile p rhoStar) (Icc rhoStar right))
      (fun x => (2 : ℝ) ^ p * ((x - rhoStar) ^ p / Real.sqrt x))
      (Icc rhoStar right) := by
    intro x hx
    have he := profile_derivWithin_upper (p := p) hpos hr hx
    convert he using 1 <;> ring
  rw [iteratedDerivWithin_congr hEq ⟨le_rfl, hr.le⟩, iteratedDerivWithin_const_mul_field]
  rw [integrand_trace_zero hm hpos hr]
  simp

/-- Graph node BP-chi ( L.183): the right order-`p+1` trace
has the source's nonzero jump value. -/
theorem profile_upper_trace_succ {p : ℕ} {rhoStar right : ℝ}
    (hpos : 0 < rhoStar) (hr : rhoStar < right) :
    iteratedDerivWithin (p + 1) (profile p rhoStar) (Icc rhoStar right) rhoStar =
      (2 : ℝ) ^ p * p.factorial / Real.sqrt rhoStar := by
  rw [iteratedDerivWithin_succ']
  have hEq : EqOn (derivWithin (profile p rhoStar) (Icc rhoStar right))
      (fun x => (2 : ℝ) ^ p * ((x - rhoStar) ^ p / Real.sqrt x))
      (Icc rhoStar right) := by
    intro x hx
    have he := profile_derivWithin_upper (p := p) hpos hr hx
    convert he using 1 <;> ring
  rw [iteratedDerivWithin_congr hEq ⟨le_rfl, hr.le⟩,
    iteratedDerivWithin_const_mul_field, integrand_trace_at_order hpos hr]
  ring

/-- Graph node BP-chi ( L.183): the lower piece has zero
order-`p+1` trace at the cutoff. -/
theorem profile_lower_trace_succ {p : ℕ} {rhoStar : ℝ} (hpos : 0 ≤ rhoStar) :
    iteratedDerivWithin (p + 1) (profile p rhoStar) (Icc 0 rhoStar) rhoStar = 0 := by
  have hz : EqOn (profile p rhoStar) (fun _ => (0 : ℝ)) (Icc 0 rhoStar) := by
    intro x hx
    exact profile_eq_zero_of_le p hx.2
  calc
    iteratedDerivWithin (p + 1) (profile p rhoStar) (Icc 0 rhoStar) rhoStar =
        iteratedDerivWithin (p + 1) (fun _ => (0 : ℝ)) (Icc 0 rhoStar) rhoStar :=
      iteratedDerivWithin_congr hz ⟨hpos, le_rfl⟩
    _ = 0 := by simp

/-- Graph node BP-chi ( L.183): the traces across the cutoff
differ by the explicit nonzero coefficient. -/
theorem profile_trace_jump {p : ℕ} {rhoStar right : ℝ}
    (hpos : 0 < rhoStar) (hr : rhoStar < right) :
    iteratedDerivWithin (p + 1) (profile p rhoStar) (Icc rhoStar right) rhoStar -
      iteratedDerivWithin (p + 1) (profile p rhoStar) (Icc 0 rhoStar) rhoStar =
      (2 : ℝ) ^ p * p.factorial / Real.sqrt rhoStar ∧
        (2 : ℝ) ^ p * p.factorial / Real.sqrt rhoStar ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [profile_upper_trace_succ hpos hr, profile_lower_trace_succ hpos.le]
    ring
  have hsqrt : Real.sqrt rhoStar > 0 := Real.sqrt_pos.2 hpos
  have hfac : (0 : ℝ) < p.factorial := Nat.cast_pos.2 (Nat.factorial_pos p)
  positivity

/-- Graph node BP-chi ( L.183): the jump of order `p+1`
excludes global `C^(p+1)` regularity. -/
theorem profile_not_contDiffOn_succ {p : ℕ} {rhoStar right : ℝ}
    (hpos : 0 < rhoStar) (hr : rhoStar < right) :
    ¬ ContDiffOn ℝ (p + 1) (profile p rhoStar) (Icc 0 right) := by
  intro h
  have hnhds : Icc 0 right ∈ 𝓝 rhoStar :=
    mem_of_superset (Ioo_mem_nhds hpos hr) (by
      intro y hy
      exact ⟨hy.1.le, hy.2.le⟩)
  have hAt : ContDiffAt ℝ (p + 1) (profile p rhoStar) rhoStar := h.contDiffAt hnhds
  have hleft := iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc hpos) hAt ⟨le_of_lt hpos, le_rfl⟩
  have hright := iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc hr) hAt ⟨le_rfl, hr.le⟩
  have hEq : iteratedDerivWithin (p + 1) (profile p rhoStar) (Icc 0 rhoStar) rhoStar =
      iteratedDerivWithin (p + 1) (profile p rhoStar) (Icc rhoStar right) rhoStar :=
    hleft.trans hright.symm
  have hjump := (profile_trace_jump (p := p) hpos hr).1
  rw [← hEq] at hjump
  simp at hjump
  have hzero : (2 : ℝ) ^ p * p.factorial / Real.sqrt rhoStar = 0 := hjump.symm
  exact (profile_trace_jump (p := p) hpos hr).2 hzero

/-- Graph node BP-chi ( L.180-185): the first derivative of
the integrand, written in product-rule form on the closed upper interval. -/
theorem integrand_derivWithin {p : ℕ} {rhoStar right x : ℝ}
    (hpos : 0 < rhoStar) (hr : rhoStar < right)
    (hx : x ∈ Icc rhoStar right) :
    derivWithin (fun y : ℝ => (y - rhoStar) ^ p / Real.sqrt y) (Icc rhoStar right) x =
      (p : ℝ) * (x - rhoStar) ^ (p - 1) / Real.sqrt x -
        (x - rhoStar) ^ p / (2 * x * Real.sqrt x) := by
  have hxpos : 0 < x := lt_of_lt_of_le hpos hx.1
  have hpow : HasDerivAt (fun y : ℝ => (y - rhoStar) ^ p)
      ((p : ℝ) * (x - rhoStar) ^ (p - 1)) x := by
    simpa [Function.comp_def, sub_eq_add_neg, add_comm] using
      (hasDerivAt_pow p (x - rhoStar)).comp x
        (hasDerivAt_id x |>.sub_const rhoStar)
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
    Real.hasDerivAt_sqrt hxpos.ne'
  have hprod := hpow.div hsqrt (Real.sqrt_pos.2 hxpos).ne'
  have hwithin := hprod.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hr x hx)
  convert hwithin using 1
  have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
  field_simp
  nth_rewrite 1 [← hs]
  rw [Real.sqrt_sq (Real.sqrt_nonneg x), hs]
  ring

/-- Graph node BP-chi ( L.180-185): the second derivative of
the upper integrand is written in its three-term Leibniz form. -/
theorem integrand_second_derivWithin {p : ℕ} {rhoStar right x : ℝ}
    (hp : 2 ≤ p) (hpos : 0 < rhoStar) (hr : rhoStar < right)
    (hx : x ∈ Icc rhoStar right) :
    derivWithin (fun y : ℝ => (p : ℝ) * (y - rhoStar) ^ (p - 1) / Real.sqrt y -
        (y - rhoStar) ^ p / (2 * y * Real.sqrt y)) (Icc rhoStar right) x =
      (p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x -
        (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x) +
          (3 / 4 : ℝ) * (x - rhoStar) ^ p / (x ^ 2 * Real.sqrt x) := by
  have hxpos : 0 < x := lt_of_lt_of_le hpos hx.1
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
    Real.hasDerivAt_sqrt hxpos.ne'
  have hp1 : HasDerivAt (fun y : ℝ => (y - rhoStar) ^ p)
      ((p : ℝ) * (x - rhoStar) ^ (p - 1)) x := by
    simpa [Function.comp_def, sub_eq_add_neg, add_comm] using
      (hasDerivAt_pow p (x - rhoStar)).comp x
        (hasDerivAt_id x |>.sub_const rhoStar)
  have hp0 : HasDerivAt (fun y : ℝ => (y - rhoStar) ^ (p - 1))
      ((p - 1 : ℝ) * (x - rhoStar) ^ (p - 2)) x := by
    have h := (hasDerivAt_pow (p - 1) (x - rhoStar)).comp x
      (hasDerivAt_id x |>.sub_const rhoStar)
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      norm_num
    have hexp : (p - 1) - 1 = p - 2 := by omega
    rw [hcast, hexp] at h
    simpa [Function.comp_def, sub_eq_add_neg, add_comm] using h
  have hA : HasDerivAt
      (fun y : ℝ => (p : ℝ) * (y - rhoStar) ^ (p - 1) / Real.sqrt y)
      (((p : ℝ) * (p - 1 : ℝ) * (x - rhoStar) ^ (p - 2) * Real.sqrt x -
          (p : ℝ) * (x - rhoStar) ^ (p - 1) * (1 / (2 * Real.sqrt x))) /
        (Real.sqrt x) ^ 2) x := by
    have h := hp0.const_mul (p : ℝ) |>.div hsqrt (Real.sqrt_pos.2 hxpos).ne'
    convert h using 1 <;> (field_simp [Real.sqrt_pos.2 hxpos] <;> ring)
  have hden : HasDerivAt (fun y : ℝ => 2 * y * Real.sqrt y)
      (2 * (Real.sqrt x + x * (1 / (2 * Real.sqrt x)))) x := by
    have h := ((hasDerivAt_id x).mul hsqrt).const_mul (2 : ℝ)
    convert h using 1
    · funext y
      simp [id]
      ring
    · simp only [id_eq]
      ring
  have hB : HasDerivAt
      (fun y : ℝ => (y - rhoStar) ^ p / (2 * y * Real.sqrt y))
      (((p : ℝ) * (x - rhoStar) ^ (p - 1) * (2 * x * Real.sqrt x) -
          (x - rhoStar) ^ p * (2 * (Real.sqrt x + x * (1 / (2 * Real.sqrt x))))) /
        (2 * x * Real.sqrt x) ^ 2) x := by
    have h := hp1.div hden (by positivity)
    convert h using 1 <;> ring
  have h := hA.sub hB
  have hw := h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hr x hx)
  convert hw using 1
  field_simp [Real.sqrt_pos.2 hxpos]
  rw [Real.sq_sqrt hxpos.le]
  ring

/-- Graph node BP-chi ( L.180-185): the second derivative
of the profile on the upper interval is `2^p` times the first derivative of the integrand. -/
theorem profile_second_derivative_formula {p : ℕ} {rhoStar right x : ℝ}
    (hpos : 0 < rhoStar) (hr : rhoStar < right) (hx : x ∈ Icc rhoStar right) :
    iteratedDerivWithin 2 (profile p rhoStar) (Icc rhoStar right) x =
      (2 : ℝ) ^ p * ((p : ℝ) * (x - rhoStar) ^ (p - 1) / Real.sqrt x -
        (x - rhoStar) ^ p / (2 * x * Real.sqrt x)) := by
  rw [iteratedDerivWithin_succ']
  have hEq : EqOn (derivWithin (profile p rhoStar) (Icc rhoStar right))
      (fun y => (2 : ℝ) ^ p * ((y - rhoStar) ^ p / Real.sqrt y))
      (Icc rhoStar right) := by
    intro y hy
    have he := profile_derivWithin_upper (p := p) hpos hr hy
    convert he using 1 <;> ring
  rw [iteratedDerivWithin_congr hEq hx, iteratedDerivWithin_const_mul_field,
    iteratedDerivWithin_one, integrand_derivWithin hpos hr hx]

/-- Graph node BP-chi ( L.179): the `j = 2` derivative
bound in the source, in its equivalent two-term form. -/
theorem profile_second_derivative_bound {p : ℕ} {rhoStar right x : ℝ}
    (hp : 2 ≤ p) (hpos : 0 < rhoStar) (hr : rhoStar < right)
    (hx : x ∈ Icc rhoStar right) :
    |iteratedDerivWithin 2 (profile p rhoStar) (Icc rhoStar right) x| ≤
      (2 : ℝ) ^ p * ((p : ℝ) * (right - rhoStar) ^ (p - 1) / Real.sqrt rhoStar +
        (right - rhoStar) ^ p / (2 * rhoStar * Real.sqrt rhoStar)) := by
  rw [profile_second_derivative_formula hpos hr hx, abs_mul, abs_of_nonneg (by positivity)]
  have dx : 0 ≤ x - rhoStar := sub_nonneg.mpr hx.1
  have dr : 0 ≤ right - rhoStar := sub_nonneg.mpr hr.le
  have hpow1 : (x - rhoStar) ^ (p - 1) ≤ (right - rhoStar) ^ (p - 1) := by
    exact pow_le_pow_left₀ dx (sub_le_sub_right hx.2 rhoStar) _
  have hpow2 : (x - rhoStar) ^ p ≤ (right - rhoStar) ^ p := by
    exact pow_le_pow_left₀ dx (sub_le_sub_right hx.2 rhoStar) _
  have hsroot : Real.sqrt rhoStar ≤ Real.sqrt x := Real.sqrt_le_sqrt hx.1
  have hsrootpos : 0 < Real.sqrt rhoStar := Real.sqrt_pos.2 hpos
  have hxrootpos : 0 < Real.sqrt x := Real.sqrt_pos.2 (lt_of_lt_of_le hpos hx.1)
  have hn1 : 0 ≤ (p : ℝ) * (x - rhoStar) ^ (p - 1) / Real.sqrt x := by positivity
  have hdenx : 0 ≤ 2 * x * Real.sqrt x := by
    exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (lt_of_lt_of_le hpos hx.1)))
      (Real.sqrt_nonneg x)
  have hn2 : 0 ≤ (x - rhoStar) ^ p / (2 * x * Real.sqrt x) :=
    div_nonneg (pow_nonneg dx p) hdenx
  have hA_num : (p : ℝ) * (x - rhoStar) ^ (p - 1) ≤
      (p : ℝ) * (right - rhoStar) ^ (p - 1) :=
    mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)
  have hA_first := div_le_div_of_nonneg_right hA_num (Real.sqrt_nonneg x)
  have hfirst : (p : ℝ) * (x - rhoStar) ^ (p - 1) / Real.sqrt x ≤
      (p : ℝ) * (right - rhoStar) ^ (p - 1) / Real.sqrt rhoStar := by
    exact hA_first.trans <| div_le_div_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hr.le) _))
      hsrootpos hsroot
  have hden : 0 < 2 * rhoStar * Real.sqrt rhoStar := by positivity
  have hdenle : 2 * rhoStar * Real.sqrt rhoStar ≤ 2 * x * Real.sqrt x := by
    have hmul1 : rhoStar * Real.sqrt rhoStar ≤ x * Real.sqrt rhoStar :=
      mul_le_mul_of_nonneg_right hx.1 (Real.sqrt_nonneg rhoStar)
    have hmul2 : x * Real.sqrt rhoStar ≤ x * Real.sqrt x :=
      mul_le_mul_of_nonneg_left hsroot (le_of_lt (lt_of_lt_of_le hpos hx.1))
    have hmul := hmul1.trans hmul2
    calc
      2 * rhoStar * Real.sqrt rhoStar = 2 * (rhoStar * Real.sqrt rhoStar) := by ring
      _ ≤ 2 * (x * Real.sqrt x) := mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = 2 * x * Real.sqrt x := by ring
  have hsecond : (x - rhoStar) ^ p / (2 * x * Real.sqrt x) ≤
      (right - rhoStar) ^ p / (2 * rhoStar * Real.sqrt rhoStar) := by
    exact (div_le_div_of_nonneg_left (pow_nonneg dx p) hden hdenle).trans
      (div_le_div_of_nonneg_right hpow2 (le_of_lt hden))
  have htriangle : |((p : ℝ) * (x - rhoStar) ^ (p - 1) / Real.sqrt x -
      (x - rhoStar) ^ p / (2 * x * Real.sqrt x))| ≤
      (p : ℝ) * (x - rhoStar) ^ (p - 1) / Real.sqrt x +
        (x - rhoStar) ^ p / (2 * x * Real.sqrt x) := by
    calc
      |((p : ℝ) * (x - rhoStar) ^ (p - 1) / Real.sqrt x -
          (x - rhoStar) ^ p / (2 * x * Real.sqrt x))|
          = |((p : ℝ) * (x - rhoStar) ^ (p - 1) / Real.sqrt x) +
            -((x - rhoStar) ^ p / (2 * x * Real.sqrt x))| := by congr 1 <;> ring
      _ ≤ |(p : ℝ) * (x - rhoStar) ^ (p - 1) / Real.sqrt x| +
          |-((x - rhoStar) ^ p / (2 * x * Real.sqrt x))| := abs_add_le _ _
      _ = _ := by rw [abs_of_nonneg hn1, abs_neg, abs_of_nonneg hn2]
  calc
    (2 : ℝ) ^ p * |((p : ℝ) * (x - rhoStar) ^ (p - 1) / Real.sqrt x -
      (x - rhoStar) ^ p / (2 * x * Real.sqrt x))| ≤
      (2 : ℝ) ^ p * ((p : ℝ) * (x - rhoStar) ^ (p - 1) / Real.sqrt x +
        (x - rhoStar) ^ p / (2 * x * Real.sqrt x)) := by
          exact mul_le_mul_of_nonneg_left htriangle (by positivity)
    _ ≤ (2 : ℝ) ^ p * ((p : ℝ) * (right - rhoStar) ^ (p - 1) / Real.sqrt rhoStar +
        (right - rhoStar) ^ p / (2 * rhoStar * Real.sqrt rhoStar)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add hfirst hsecond

/-- Graph node BP-chi ( L.180-185): the third profile
derivative is the explicit second Leibniz derivative of the integrand. -/
theorem profile_third_derivative_formula {p : ℕ} {rhoStar right x : ℝ}
    (hp : 2 ≤ p) (hpos : 0 < rhoStar) (hr : rhoStar < right)
    (hx : x ∈ Icc rhoStar right) :
    iteratedDerivWithin 3 (profile p rhoStar) (Icc rhoStar right) x =
      (2 : ℝ) ^ p * ((p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x -
        (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x) +
          (3 / 4 : ℝ) * (x - rhoStar) ^ p / (x ^ 2 * Real.sqrt x)) := by
  rw [iteratedDerivWithin_succ']
  have hEq : EqOn (derivWithin (profile p rhoStar) (Icc rhoStar right))
      (fun y => (2 : ℝ) ^ p * ((y - rhoStar) ^ p / Real.sqrt y))
      (Icc rhoStar right) := by
    intro y hy
    convert profile_derivWithin_upper (p := p) hpos hr hy using 1 <;> ring
  have hEq1 : EqOn
      (derivWithin (fun y : ℝ => (y - rhoStar) ^ p / Real.sqrt y)
        (Icc rhoStar right))
      (fun y => (p : ℝ) * (y - rhoStar) ^ (p - 1) / Real.sqrt y -
        (y - rhoStar) ^ p / (2 * y * Real.sqrt y)) (Icc rhoStar right) := by
    intro y hy
    exact integrand_derivWithin hpos hr hy
  rw [iteratedDerivWithin_congr (n := 2) hEq hx,
    iteratedDerivWithin_const_mul_field, iteratedDerivWithin_succ',
    iteratedDerivWithin_congr (n := 1) hEq1 hx, iteratedDerivWithin_one]
  exact congrArg ((2 : ℝ) ^ p * ·) (integrand_second_derivWithin hp hpos hr hx)

/-- Graph node BP-chi ( L.179): this is the `j = 3`
instance of the explicit profile derivative bound. -/
theorem profile_third_derivative_bound {p : ℕ} {rhoStar right x : ℝ}
    (hp : 3 ≤ p) (hpos : 0 < rhoStar) (hr : rhoStar < right)
    (hx : x ∈ Icc rhoStar right) :
    |iteratedDerivWithin 3 (profile p rhoStar) (Icc rhoStar right) x| ≤
      (2 : ℝ) ^ p * ((p : ℝ) * (p - 1) * (right - rhoStar) ^ (p - 2) /
          Real.sqrt rhoStar +
        (p : ℝ) * (right - rhoStar) ^ (p - 1) / (rhoStar * Real.sqrt rhoStar) +
        (3 / 4 : ℝ) * (right - rhoStar) ^ p /
          (rhoStar ^ 2 * Real.sqrt rhoStar)) := by
  rw [profile_third_derivative_formula (by omega) hpos hr hx, abs_mul,
    abs_of_nonneg (by positivity)]
  have dx : 0 ≤ x - rhoStar := sub_nonneg.mpr hx.1
  have dr : 0 ≤ right - rhoStar := sub_nonneg.mpr hr.le
  have hpow0 : (x - rhoStar) ^ (p - 2) ≤ (right - rhoStar) ^ (p - 2) :=
    pow_le_pow_left₀ dx (sub_le_sub_right hx.2 rhoStar) _
  have hpow1 : (x - rhoStar) ^ (p - 1) ≤ (right - rhoStar) ^ (p - 1) :=
    pow_le_pow_left₀ dx (sub_le_sub_right hx.2 rhoStar) _
  have hpow2 : (x - rhoStar) ^ p ≤ (right - rhoStar) ^ p :=
    pow_le_pow_left₀ dx (sub_le_sub_right hx.2 rhoStar) _
  have hsroot : Real.sqrt rhoStar ≤ Real.sqrt x := Real.sqrt_le_sqrt hx.1
  have hsrootpos : 0 < Real.sqrt rhoStar := Real.sqrt_pos.2 hpos
  have hxrootpos : 0 < Real.sqrt x := Real.sqrt_pos.2 (lt_of_lt_of_le hpos hx.1)
  have hxpos : 0 < x := lt_of_lt_of_le hpos hx.1
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpminus : 0 ≤ (p : ℝ) - 1 := by linarith
  have hA : (p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x ≤
      (p : ℝ) * (p - 1) * (right - rhoStar) ^ (p - 2) / Real.sqrt rhoStar := by
    have hn := mul_le_mul_of_nonneg_left hpow0
      (mul_nonneg (Nat.cast_nonneg p) hpminus)
    exact (div_le_div_of_nonneg_right hn (Real.sqrt_nonneg x)).trans <|
      div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hpminus)
          (pow_nonneg dr (p - 2))) hsrootpos hsroot
  have hden2 : 0 < rhoStar * Real.sqrt rhoStar := by positivity
  have hden2le : rhoStar * Real.sqrt rhoStar ≤ x * Real.sqrt x :=
    mul_le_mul hx.1 hsroot (Real.sqrt_nonneg rhoStar) (le_of_lt hxpos)
  have hB : (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x) ≤
      (p : ℝ) * (right - rhoStar) ^ (p - 1) / (rhoStar * Real.sqrt rhoStar) := by
    have hnum := mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg p)
    calc
      (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x) ≤
          (p : ℝ) * (x - rhoStar) ^ (p - 1) / (rhoStar * Real.sqrt rhoStar) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (Nat.cast_nonneg p) (pow_nonneg dx (p - 1))) hden2 hden2le
      _ ≤ (p : ℝ) * (right - rhoStar) ^ (p - 1) / (rhoStar * Real.sqrt rhoStar) :=
        div_le_div_of_nonneg_right hnum (le_of_lt hden2)
  have hsq : rhoStar ^ 2 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - rhoStar)]
  have hden3 : 0 < rhoStar ^ 2 * Real.sqrt rhoStar := by positivity
  have hden3le : rhoStar ^ 2 * Real.sqrt rhoStar ≤ x ^ 2 * Real.sqrt x := by
    exact (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg rhoStar)).trans <|
      mul_le_mul_of_nonneg_left hsroot (sq_nonneg x)
  have hC : (3 / 4 : ℝ) * (x - rhoStar) ^ p / (x ^ 2 * Real.sqrt x) ≤
      (3 / 4 : ℝ) * (right - rhoStar) ^ p / (rhoStar ^ 2 * Real.sqrt rhoStar) := by
    have hnum := mul_le_mul_of_nonneg_left hpow2 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    calc
      (3 / 4 : ℝ) * (x - rhoStar) ^ p / (x ^ 2 * Real.sqrt x) ≤
          (3 / 4 : ℝ) * (x - rhoStar) ^ p / (rhoStar ^ 2 * Real.sqrt rhoStar) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (pow_nonneg dx p)) hden3 hden3le
      _ ≤ (3 / 4 : ℝ) * (right - rhoStar) ^ p / (rhoStar ^ 2 * Real.sqrt rhoStar) :=
        div_le_div_of_nonneg_right hnum (le_of_lt hden3)
  have hA0 : 0 ≤ (p : ℝ) * ((p : ℝ) - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x := by
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hpminus)
      (pow_nonneg dx (p - 2))) (Real.sqrt_nonneg x)
  have hB0 : 0 ≤ (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x) := by positivity
  have hC0 : 0 ≤ (3 / 4 : ℝ) * (x - rhoStar) ^ p / (x ^ 2 * Real.sqrt x) := by positivity
  have hAB : |((p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x -
      (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x))| ≤
      (p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x +
        (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x) := by
    have hAbsA : |(p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x| =
        (p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x := abs_of_nonneg hA0
    have hAbsB : |-((p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x))| =
        (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x) := by
      calc
        |-((p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x))| =
            |(p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x)| := abs_neg _
        _ = _ := abs_of_nonneg hB0
    calc
      |((p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x -
          (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x))|
          = |((p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x) +
            -((p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x))| := by congr 1 <;> ring
      _ ≤ |(p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x| +
          |-((p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x))| :=
        abs_add_le _ _
      _ = _ := by rw [hAbsA, hAbsB]
  have htri : |((p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x -
      (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x) +
        (3 / 4 : ℝ) * (x - rhoStar) ^ p / (x ^ 2 * Real.sqrt x))| ≤
      (p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x +
        (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x) +
          (3 / 4 : ℝ) * (x - rhoStar) ^ p / (x ^ 2 * Real.sqrt x) := by
    calc
      |((p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x -
          (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x) +
            (3 / 4 : ℝ) * (x - rhoStar) ^ p / (x ^ 2 * Real.sqrt x))|
          = |((p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x -
            (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x)) +
              (3 / 4 : ℝ) * (x - rhoStar) ^ p / (x ^ 2 * Real.sqrt x)| := by congr 1 <;> ring
      _ ≤ |((p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x -
          (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x))| +
            |(3 / 4 : ℝ) * (x - rhoStar) ^ p / (x ^ 2 * Real.sqrt x)| := abs_add_le _ _
      _ ≤ ((p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x +
          (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x)) +
            (3 / 4 : ℝ) * (x - rhoStar) ^ p / (x ^ 2 * Real.sqrt x) := by
        have hAbsC := abs_of_nonneg hC0
        exact add_le_add hAB (le_of_eq hAbsC)
      _ = _ := by ring
  calc
    (2 : ℝ) ^ p * |((p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x -
        (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x) +
          (3 / 4 : ℝ) * (x - rhoStar) ^ p / (x ^ 2 * Real.sqrt x))| ≤
      (2 : ℝ) ^ p * ((p : ℝ) * (p - 1) * (x - rhoStar) ^ (p - 2) / Real.sqrt x +
        (p : ℝ) * (x - rhoStar) ^ (p - 1) / (x * Real.sqrt x) +
          (3 / 4 : ℝ) * (x - rhoStar) ^ p / (x ^ 2 * Real.sqrt x)) :=
      mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (add_le_add hA hB) hC

/-- Graph node BP-chi ( L.180-183): the zero and smooth
pieces have matching traces through order `p`, so the pasted profile is `C^p` on `[0,right]`. -/
theorem profile_contDiffOn_p {p : ℕ} {rhoStar right : ℝ}
    (hpos : 0 < rhoStar) (hr : rhoStar < right) :
    ContDiffOn ℝ p (profile p rhoStar) (Icc 0 right) := by
  have hleft : ContDiffOn ℝ p (profile p rhoStar) (Icc 0 rhoStar) := by
    have hz : EqOn (profile p rhoStar) (fun _ => (0 : ℝ)) (Icc 0 rhoStar) := by
      intro x hx
      exact profile_eq_zero_of_le p hx.2
    exact contDiffOn_const.congr hz
  have hright : ContDiffOn ℝ p (profile p rhoStar) (Icc rhoStar right) :=
    (profile_contDiffOn_upper hpos hr).of_le (by simp)
  have hmatch : ∀ j ≤ p,
      iteratedDerivWithin j (profile p rhoStar) (Icc 0 rhoStar) rhoStar =
        iteratedDerivWithin j (profile p rhoStar) (Icc rhoStar right) rhoStar := by
    intro j hj
    have hz : EqOn (profile p rhoStar) (fun _ => (0 : ℝ)) (Icc 0 rhoStar) := by
      intro x hx
      exact profile_eq_zero_of_le p hx.2
    have hleftTrace : iteratedDerivWithin j (profile p rhoStar) (Icc 0 rhoStar) rhoStar = 0 := by
      rw [iteratedDerivWithin_congr hz ⟨le_of_lt hpos, le_rfl⟩]
      simp
    calc
      iteratedDerivWithin j (profile p rhoStar) (Icc 0 rhoStar) rhoStar = 0 := hleftTrace
      _ = iteratedDerivWithin j (profile p rhoStar) (Icc rhoStar right) rhoStar :=
        (profile_upper_trace_zero hj hpos hr).symm
  exact CriticalCollapse.Paste1D.bpChi_paste1D p hleft hright hmatch

end CriticalCollapse.Chi
