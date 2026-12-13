module

public import CriticalCollapse.Proofs.Skel.BTHETA
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarCoefficientLogs

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set MeasureTheory O2Chain B0 B0x287 Elem NCData

set_option autoImplicit false

/-- On the first strip the terminal ray gives a uniform cap for the
epsilon-weighted ingoing logarithm. -/
theorem ingoingLogCap {ε s : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (hs : |Elem.uEps ε| ≤ s) :
    ε * (1 + Real.log (1 / s)) ≤ 1 + Real.log 2 := by
  have hE : 0 < |Elem.uEps ε| := abs_pos.mpr (Elem.uEps_neg he).ne
  have hlog := Real.log_le_log (one_div_pos.mpr (hE.trans_le hs))
    (one_div_le_one_div_of_le hE hs)
  have hEq : ε * Real.log (1 / |Elem.uEps ε|) = Real.log 2 := by
    rw [Elem.abs_uEps, one_div, Real.log_inv, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    field_simp
  linarith only [mul_le_mul_of_nonneg_left hlog he.le, hEq, he1]

/-- Convert the interface's bound on the log lapse ratio to the bound on
the relative lapse used by BTHETA. -/
theorem relativeLapse {γ γε B ε s : ℝ}
    (hγ : 0 < γ) (hγε : 0 < γε) (hB : 0 ≤ B)
    (he : 0 < ε) (he1 : ε ≤ 1) (hs : |Elem.uEps ε| ≤ s)
    (hlog : |Real.log (γε / γ)| ≤ B * ε * (1 + Real.log (1 / s))) :
    γε / γ ≤ Real.exp (B * (1 + Real.log 2)) ∧
      |γε / γ - 1| ≤ Real.exp (B * (1 + Real.log 2)) * B * ε * (1 + Real.log (1 / s)) :=
  MiscBGB.firstStrip_log_ratio_bounds hγε hγ hB (ingoingLogCap he he1 hs)
    (by simpa only [Real.log_div hγε.ne' hγ.ne'] using hlog)

/-- Transfer both BTHETA estimates to the actual lapse contribution on
a fixed outgoing ray. The reflected integral supplied by BTHETA uses
the background radius and lapse, and the perturbed outgoing ratio. -/
theorem lapseIntegral
    {a b v ε H Ca C x y η : ℝ}
    {D De : Set (ℝ × ℝ)} {Ω r φ Ωe re : ℝ × ℝ → ℝ} {Λ : ℝ}
    (hab : a ≤ b) (hb : b < 0) (hε : ε ∈ Set.Icc 0 1)
    (hH : 0 ≤ H) :
    let γ := Model2.renormLapse D Ω r
    let γe := Model2.renormLapse De Ωe re
    let p := fun (t : ℝ) => (t, v)
    let Θ := fun s : ℝ => bondiRadial D r (bondiRadial D r φ) (p (-s))
    let q := fun s : ℝ => γe (p (-s)) / γ (p (-s)) - 1
    let W := fun s : ℝ => (partialV De re (p (-s)) / partialV De re (p a))^2 *
      |Λ| * γ (p (-s)) * r (p (-s))
    let ell := fun s : ℝ => 1 + Real.log (1 / s)
    let K := fun t => Real.sqrt (re (p t) / re (p a)) *
      (partialV De re (p t) / partialV De re (p a))^2
    let A := fun t => (1 - ε) * Λ * γ (p t) * r (p t) *
      (γe (p t) / γ (p t) - 1) * bondiRadial D r (bondiRadial D r φ) (p t)
    let f := fun s => Real.sqrt (s / x) * W s * ell s * |Θ s|
    (∀ s ∈ Icc (-b) (-a),
      0 ≤ γ (p (-s)) ∧ 0 ≤ r (p (-s)) ∧
      re (p (-s)) / re (p a) ≤ H^2 * (s / x) ∧
      |q s| ≤ Ca * ε * ell s) →
    IntervalIntegrable f volume (-b) (-a) →
    IntervalIntegrable (fun t => K t * |A t|) volume a b →
    Ca * ε * (∫ s in -b..-a, f s) ≤
      C * ε * (ell x * x^(-2 : ℝ) + y * x^(-9 : ℝ)) →
    Ca * ε * (∫ s in -b..-a, f s) ≤
      C * ε * (x^(-2 - η) + y * x^(-10 : ℝ)) →
    (∫ t in a..b, K t * |A t|) ≤ H * C * ε *
        (ell x * x^(-2 : ℝ) + y * x^(-9 : ℝ)) ∧
    (∫ t in a..b, K t * |A t|) ≤ H * C * ε *
        (x^(-2 - η) + y * x^(-10 : ℝ)) := by
  intro γ γe p Θ q W ell K A f hrows hf hKA hfirst hsecond
  have hba : -b ≤ -a := neg_le_neg hab
  have he : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
  have hreflect := intervalIntegral.integral_comp_neg
    (a := a) (b := b) (fun s => K (-s) * |A (-s)|)
  simp only [neg_neg] at hreflect
  have hKR : IntervalIntegrable (fun s => K (-s) * |A (-s)|) volume (-b) (-a) := by
    exact (IntervalIntegrable.iff_comp_neg).mp hKA.symm
  have hmain : (∫ t in a..b, K t * |A t|) ≤ H * (Ca * ε * (∫ s in -b..-a, f s)) := by
    rw [hreflect]
    calc
      _ ≤ ∫ s in -b..-a, (H * (Ca * ε)) * f s := by
        apply intervalIntegral.integral_mono_on hba hKR (hf.const_mul _)
        intro s hs
        obtain ⟨hγ, hr, hR, hq⟩ := hrows s hs
        have hs0 : 0 < s := (neg_pos.mpr hb).trans_le hs.1
        have hRoot : Real.sqrt (re (p (-s)) / re (p a)) ≤ H * Real.sqrt (s / x) := by
          rw [← Real.sqrt_sq hH, ← Real.sqrt_mul (sq_nonneg H)]
          exact Real.sqrt_le_sqrt hR
        have hW : 0 ≤ W s := by
          dsimp only [W]
          positivity
        have habs : K (-s) * |A (-s)| =
            Real.sqrt (re (p (-s)) / re (p a)) * ((1 - ε) * (W s * |q s| * |Θ s|)) := by
          dsimp only [K, A, W, q, Θ]
          simp only [abs_mul, abs_of_nonneg he,
            abs_of_nonneg hγ, abs_of_nonneg hr]
          ring
        rw [habs]
        calc
          _ ≤ (H * Real.sqrt (s / x)) * (1 * (W s * (Ca * ε * ell s) * |Θ s|)) := by
            exact mul_le_mul hRoot
              (mul_le_mul (by linarith only [hε.1])
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hW) (abs_nonneg _))
                (by positivity) zero_le_one) (by positivity) (by positivity)
          _ = _ := by dsimp only [f]; ring
      _ = _ := by rw [intervalIntegral.integral_const_mul]; ring
  constructor
  · exact hmain.trans ((mul_le_mul_of_nonneg_left hfirst hH).trans_eq (by ring))
  · exact hmain.trans ((mul_le_mul_of_nonneg_left hsecond hH).trans_eq (by ring))

/-- Apply the fixed BTHETA interface to the relative-lapse term on a
single characteristic. The outgoing weight uses the same two endpoints
as the propagator. -/
theorem lapseContribution_of_BTHETA (h_BTHETA : Skel.BTHETA)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (B η : ℝ) (hB : 0 < B) (hη : 0 < η)
    (hθ : η / (40 * (n : ℝ)) ≤ 1 / 3) :
    let Ca := Real.exp (B * (1 + Real.log 2)) * B
    ∃ U > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioc 0 (1 / 20 : ℝ),
      let c := b0c n
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let DB := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      ∀ (D : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
        S ⊆ D → IsDoubleNullSolution 2 Λ D Ωe re φe →
      ∀ p ∈ S,
        let b := uCurve d Λ p.2
        let x := |p.1|
        let y := |b0Vchart n p.2|
        let χ := fun s : ℝ => (-s, p.2)
        let X := fun s : ℝ => s^(c^2 + 2)
        let Y := y^(2 * (n : ℝ) - 1)
        let ell := fun s : ℝ => 1 + Real.log (1 / s)
        let γ := Model2.renormLapse DB Ω r
        let γe := Model2.renormLapse D Ωe re
        let Θ := bondiRadial DB r (bondiRadial DB r φ)
        let a := fun z => γe z / γ z - 1
        let W := fun s => (partialV D re (χ s) / partialV D re p)^2 * |Λ| * γ (χ s) * r (χ s)
        let K := fun t => Real.sqrt (re (t, p.2) / re p) *
          (partialV D re (t, p.2) / partialV D re p)^2
        let A := fun z => (1 - ε) * Λ * γ z * r z * a z * Θ z
        let RII := fun s => (X s)^(-2 : ℝ) * |b|^(-(1 / 2 : ℝ)) * y^((n : ℝ) - 1) *
          (s^(c^2 + 1) + s^(-(1 / 2 : ℝ)) * y^((n : ℝ) - 1))
        p.1 ≤ b → b < 0 →
        (∀ t ∈ Icc p.1 b, (t, p.2) ∈ S) →
        (∀ s ∈ Icc |b| x,
          0 < γ (χ s) ∧ 0 < γe (χ s) ∧ 0 ≤ r (χ s) ∧
          re (χ s) / re p ≤ B^2 * (s / x) ∧ |uEps ε| ≤ s ∧
          |Real.log (γe (χ s) / γ (χ s))| ≤ B * ε * ell s ∧
          |Θ (χ s)| ≤ B * (s^(-2 : ℝ) +
            s^(-(1 / 2 : ℝ)) * |p.2|^(-(3 / 2 : ℝ)) * min 1 ((Y / X s)^2) +
            (if Y < X s then RII s else 0)) ∧
          W s ≤ B * ((X s + Y) * X s / ((X x + Y)^2 * s))) →
        IntervalIntegrable (fun s => Real.sqrt (s / x) * W s * ell s * |Θ (χ s)|)
          volume |b| x →
        IntervalIntegrable (fun t => K t * |A (t, p.2)|) volume p.1 b →
        (∫ t in p.1..b, K t * |A (t, p.2)|) ≤
          C * ε * (ell x * x^(-2 : ℝ) + y * x^(-9 : ℝ)) ∧
        (∫ t in p.1..b, K t * |A (t, p.2)|) ≤
          C * ε * (x^(-2 - η) + y * x^(-10 : ℝ)) ∧
        (∫ s in |b|..x, Real.sqrt (s / x) * W s * ell s * |Θ (χ s)|) ≤
          (C / (B * Ca)) * (x^(-2 - η) + y * x^(-10 : ℝ)) := by
  intro Ca
  have hCa : 0 < Ca := mul_pos (Real.exp_pos _) hB
  obtain ⟨U, hU, C, hC, HC⟩ := h_BTHETA n hn Λ hΛ B B Ca (1 / 20)
    hB hB hCa (by norm_num) η hη hθ
  refine ⟨U, hU, B * C, mul_pos hB hC, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hBg hCenter ε hε c d S DB Ω r φ
    D Ωe re φe hSub hSole p hp b x y χ X Y ell γ γe Θ a W K A RII hab hb hseg hrows hf hKA
  have ha : p.1 < 0 := hab.trans_lt hb
  have hx : x = -p.1 := abs_of_neg ha
  have hbm : |b| = -b := abs_of_neg hb
  have he1 : ε ≤ 1 := hε.2.trans (by norm_num)
  have hRel (s : ℝ) (hs : s ∈ Icc |b| x) : |a (χ s)| ≤ Ca * ε * ell s := by
    obtain ⟨hg, hge, _, _, hUeps, hlog, _, _⟩ := hrows s hs
    exact (relativeLapse hg hge hB.le hε.1 he1 hUeps hlog).2
  have hE : ε ∈ Ioc 0 (min (1 / 20 : ℝ) (1 / 20)) := by
    simpa only [min_self] using hε
  have hEst := HC uIn huIn V₀ hV₀ Ωb rb φb hBg hCenter ε hE
    D Ωe re φe hSub hSole p hp hseg (fun s hs =>
      ⟨(hrows s hs).2.2.2.2.2.2.1, (hrows s hs).2.2.2.2.2.2.2, hRel s hs⟩)
  have hA := lapseIntegral (C := C) (x := x) (y := y) (η := η) (Ca := Ca)
    (a := p.1) (b := b) (v := p.2) (D := DB) (De := D) (Ω := Ω) (r := r)
    (φ := φ) (Ωe := Ωe) (re := re) (Λ := Λ)
    hab hb ⟨hε.1.le, he1⟩ hB.le
  have hA' := hA (by
    intro s hs
    have hs' : s ∈ Icc |b| x := by rwa [hbm, hx]
    obtain ⟨hg, _, hr, hR, _, _, _, _⟩ := hrows s hs'
    exact ⟨hg.le, hr, hR, hRel s hs'⟩)
    (by simpa only [← hbm, ← hx] using hf) hKA
    (by simpa only [← hbm, ← hx] using hEst.1)
    (by simpa only [← hbm, ← hx] using hEst.2)
  refine ⟨hA'.1, hA'.2, ?_⟩
  have heCa : 0 < Ca * ε := mul_pos hCa hε.1
  calc
    _ ≤ (C * ε * (x^(-2 - η) + y * x^(-10 : ℝ))) / (Ca * ε) :=
      (le_div_iff₀' heCa).2 hEst.2
    _ = _ := by
      field_simp [hB.ne', hCa.ne', hε.1.ne']

end CriticalCollapse.Cond.O2D2
