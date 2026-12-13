module

public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.MiscBGB.FirstStripPhysicalDomain
public import CriticalCollapse.Proofs.RiiOwnerB.ChartSourceBounds
public import CriticalCollapse.Proofs.B0x287.Radius
public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.Rrx294.LogPower

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData O2Chain

set_option autoImplicit false

/-- Express the two first derivatives of paired fields in the physical chart.
The two derivative domains can differ as long as both contain the strip. -/
theorem firstStrip_differences_eq_physical {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn ε : ℝ} (hΛ : Λ < 0) (hε : 0 < ε) (hε₁ : ε < 1) (hu : uIn < uEps ε)
    {D De : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : RrChainC.firstStrip (b0c n) Λ uIn ε ⊆ D)
    (hDe : RrChainC.firstStrip (b0c n) Λ uIn ε ⊆ De)
    (hf : DifferentiableOn ℝ f D) (hg : DifferentiableOn ℝ g De)
    {p : ℝ × ℝ} (hp : p ∈ RrChainC.firstStrip (b0c n) Λ uIn ε) :
    let T := EpsChainB.firstStripV n (b0c n) Λ uIn ε
    let inv := fun z : ℝ × ℝ => (z.1, b0vOfV n z.2)
    let z := toUV n p
    differenceU T (g ∘ inv) (f ∘ inv) z = partialU De g p - partialU D f p ∧
    differenceV T n ε (g ∘ inv) (f ∘ inv) z =
      chartVPartial (RrChainC.firstStripIndex (b0c n) ε) ((cEps (b0c n) ε)^2) De g p -
        chartVPartial n ((b0c n)^2) D f p := by
  intro T inv z
  let S := RrChainC.firstStrip (b0c n) Λ uIn ε
  have hcε := (mul_pos (sub_pos.mpr hε₁) (b0Par_c_pos n hn)).ne'
  have hv (q : ℝ × ℝ) (hq : q ∈ S) : q.2 < 0 :=
    hq.2.trans_lt (vCurveEps_neg _ _ _ _ hΛ hcε (uEps_neg hε))
  have hS := (MiscBGB.firstStrip_physical_integral_domain hΛ hε hcε hu).1
  have hImage : T = toUV n '' S := rfl
  have hT : UniqueDiffOn ℝ T := by
    rw [hImage]
    have hpow : toUV n '' S = (fun q : ℝ × ℝ => (q.1,
        EpsChainB.negativePowerChart (1 / (2 * (n : ℝ))) q.2)) '' S := by
      apply image_congr
      intro q hq
      simp only [toUV, b0Vchart, EpsChainB.negativePowerChart, abs_of_neg (hv q hq)]
    rw [hpow]
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact (EpsChainB.negativePowerChart_nullReparam (by positivity) hv 2).uniqueDiffOn_image
      (by norm_num) hS
  have hChart : Eiib299.chartW n = inv := by
    funext z
    unfold Eiib299.chartW inv b0vOfV
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  have hinv (q : ℝ × ℝ) (hq : q ∈ S) : inv (toUV n q) = q :=
    Prod.ext rfl (b0vOfV_b0Vchart hn (hv q hq))
  have hMap : MapsTo (Eiib299.chartW n) T S := by
    rw [hChart, hImage]
    rintro _ ⟨q, hq, rfl⟩
    rwa [hinv q hq]
  have hneg (z : ℝ × ℝ) (hz : z ∈ T) : z.2 < 0 := by
    rw [hImage] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    exact b0Vchart_neg (hv q hq)
  have hz : z ∈ T := ⟨p, hp, rfl⟩
  have hback : Eiib299.chartW n z = p := hChart.symm ▸ hinv p hp
  have hgf := RiiOwnerB.chart_partials hT hneg (hMap.mono_right hD) hf hz
  have hgg := RiiOwnerB.chart_partials hT hneg (hMap.mono_right hDe) hg hz
  rw [hback, hChart] at hgf hgg
  refine ⟨?_, ?_⟩
  · simpa only [differenceU, Function.comp_def] using congrArg₂ (· - ·) hgg.1 hgf.1
  · have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hc := b0Par_c_sq n hn
    have hpow : |z.2|^(2*n - 1) = |p.2|^((b0c n)^2) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ 2*n)]
      push_cast
      change |b0Vchart n p.2|^(2 * (n : ℝ) - 1) = _
      rw [b0Vchart, abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), hc]
      congr 1
      field_simp
    have hindex : nEps n ε = RrChainC.firstStripIndex (b0c n) ε := by
      unfold nEps RrChainC.firstStripIndex cEps
      rw [mul_pow, hc]
    have hexp : (cEps (b0c n) ε)^2 =
        (1 - 1 / (2 * (n : ℝ))) * ε * (ε - 2) + (b0c n)^2 := by
      rw [cEps, mul_pow, hc]
      ring
    have hfactor : vEpsFactor n ε z.2 * (2 * (n : ℝ) * |p.2|^((b0c n)^2)) =
        2 * RrChainC.firstStripIndex (b0c n) ε * |p.2|^((cEps (b0c n) ε)^2) := by
      have hbackV : b0vOfV n z.2 = p.2 := congrArg Prod.snd (hinv p hp)
      unfold vEpsFactor
      rw [hbackV, hindex, hexp, Real.rpow_add (abs_pos.mpr (hv p hp).ne)]
      field_simp
      simp only [Real.rpow_eq_pow]
      ring
    change vEpsFactor n ε z.2 * partialV T (fun q => g (inv q)) z -
      partialV T (fun q => f (inv q)) z = _
    rw [hgg.2, hgf.2, hpow, ← mul_assoc, hfactor]
    rfl

/-- Convert the incoming comparison rows without spending their
original exponent losses. -/
theorem firstStrip_bondi_incoming_forcing {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn ε η B : ℝ} (hΛ : Λ < 0) (hε : 0 < ε) (hε₁ : ε < 1)
    (hu : uIn < uEps ε)
    {D DB : Set (ℝ × ℝ)} {rb φb rε φε : ℝ × ℝ → ℝ}
    (hD : RrChainC.firstStrip (b0c n) Λ uIn ε ⊆ D)
    (hDB : RrChainC.firstStrip (b0c n) Λ uIn ε ⊆ DB)
    (hDBdiff : UniqueDiffOn ℝ DB)
    (hr : DifferentiableOn ℝ (rb ∘ toUV n) DB)
    (hφ : DifferentiableOn ℝ (φb ∘ toUV n) DB)
    (hrε : DifferentiableOn ℝ rε D) (hφε : DifferentiableOn ℝ φε D) :
    let c := b0c n
    let θ := η / (40 * (n : ℝ))
    let T := EpsChainB.firstStripV n c Λ uIn ε
    let inv := fun z : ℝ × ℝ => (z.1, b0vOfV n z.2)
    let R := rε ∘ inv
    let Φ := φε ∘ inv
    let scaled := fun z => (1 - ε) * φb z
    (∀ z ∈ T, let x := |z.1|
      |R z - rb z| ≤ B * θ⁻¹ * ε * x^(c^2 + 2 - θ) ∧
      |differenceU T R rb z| ≤ B * θ⁻¹ * ε * x^(2 - θ) ∧
      |differenceU T Φ scaled z| ≤ B * θ⁻¹^2 * ε * x^((c^2 - 1) / 2 - 2 * θ)) →
    ∀ p ∈ RrChainC.firstStrip c Λ uIn ε, let x := |p.1|
      |rε p - rb (toUV n p)| ≤ B * θ⁻¹ * ε * x^(c^2 + 2 - θ) ∧
      |partialU D rε p - partialU DB (rb ∘ toUV n) p| ≤ B * θ⁻¹ * ε * x^(2 - θ) ∧
      |partialU D φε p - (1 - ε) * partialU DB (φb ∘ toUV n) p| ≤
        B * θ⁻¹^2 * ε * x^((c^2 - 1) / 2 - 2 * θ) := by
  intro c θ T inv R Φ scaled hdiff p hp x
  let S := RrChainC.firstStrip c Λ uIn ε
  let z := toUV n p
  have hz : z ∈ T := ⟨p, hp, rfl⟩
  have hcε := (mul_pos (sub_pos.mpr hε₁) (b0Par_c_pos n hn)).ne'
  have hinv (q : ℝ × ℝ) (hq : q ∈ S) : inv (toUV n q) = q :=
    Prod.ext rfl (b0vOfV_b0Vchart hn (hq.2.trans_lt (vCurveEps_neg _ _ _ _ hΛ hcε (uEps_neg hε))))
  have hrEq : EqOn ((rb ∘ toUV n) ∘ inv) rb T := by
    rintro _ ⟨q, hq, rfl⟩
    change rb (toUV n (inv (toUV n q))) = rb (toUV n q)
    rw [hinv q hq]
  have hφEq : EqOn ((fun q => (1 - ε) * (φb ∘ toUV n) q) ∘ inv) scaled T := by
    rintro _ ⟨q, hq, rfl⟩
    change (1 - ε) * φb (toUV n (inv (toUV n q))) = (1 - ε) * φb (toUV n q)
    rw [hinv q hq]
  have huR := (firstStrip_differences_eq_physical hn hΛ hε hε₁ hu hDB hD hr hrε hp).1
  have huφ := (firstStrip_differences_eq_physical hn hΛ hε hε₁ hu hDB hD
    (hφ.const_mul (1 - ε)) hφε hp).1
  change partialU T R z - partialU T ((rb ∘ toUV n) ∘ inv) z = _ at huR
  change partialU T Φ z - partialU T ((fun q => (1 - ε) * (φb ∘ toUV n) q) ∘ inv) z = _ at huφ
  rw [Calc.partialU_congr hrEq hz] at huR
  rw [Calc.partialU_congr hφEq hz] at huφ
  obtain ⟨hR, hRu, hQ⟩ := hdiff z hz
  change |rε (inv z) - rb z| ≤ _ at hR
  rw [hinv p hp] at hR
  change |partialU T R z - partialU T rb z| ≤ _ at hRu
  rw [huR] at hRu
  change |partialU T Φ z - partialU T scaled z| ≤ _ at hQ
  rw [huφ] at hQ
  have hφScale : partialU DB (fun q => (1 - ε) * (φb ∘ toUV n) q) p =
      (1 - ε) * partialU DB (φb ∘ toUV n) p :=
    GT03.partialU_const_mul (1 - ε) (hDBdiff p (hDB hp)) (hφ p (hDB hp))
  rw [hφScale] at hQ
  exact ⟨hR,hRu,hQ⟩

/-- The radius and incoming first-order comparison rows on the physical strip.
In particular, the second and third inequalities give the target's zeroth-order
`gammabar` and null scalar differences. -/
theorem firstStrip_bondi_incoming_differences {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn ε η B : ℝ} (hΛ : Λ < 0) (hε : 0 < ε) (hε₁ : ε < 1)
    (hu : uIn < uEps ε) (hu₁ : -1 ≤ uIn) (hη : 0 < η) (hB : 0 < B)
    {D DB : Set (ℝ × ℝ)} {rb φb rε φε : ℝ × ℝ → ℝ}
    (hD : RrChainC.firstStrip (b0c n) Λ uIn ε ⊆ D)
    (hDB : RrChainC.firstStrip (b0c n) Λ uIn ε ⊆ DB)
    (hDBdiff : UniqueDiffOn ℝ DB)
    (hr : DifferentiableOn ℝ (rb ∘ toUV n) DB)
    (hφ : DifferentiableOn ℝ (φb ∘ toUV n) DB)
    (hrε : DifferentiableOn ℝ rε D) (hφε : DifferentiableOn ℝ φε D) :
    let c := b0c n
    let θ := η / (40 * (n : ℝ))
    let T := EpsChainB.firstStripV n c Λ uIn ε
    let inv := fun z : ℝ × ℝ => (z.1, b0vOfV n z.2)
    let R := rε ∘ inv
    let Φ := φε ∘ inv
    let scaled := fun z => (1 - ε) * φb z
    (∀ z ∈ T, let x := |z.1|
      |R z - rb z| ≤ B * θ⁻¹ * ε * x^(c^2 + 2 - θ) ∧
      |differenceU T R rb z| ≤ B * θ⁻¹ * ε * x^(2 - θ) ∧
      |differenceU T Φ scaled z| ≤ B * θ⁻¹^2 * ε * x^((c^2 - 1) / 2 - 2 * θ)) →
    ∃ C > 0, ∀ p ∈ RrChainC.firstStrip c Λ uIn ε, let x := |p.1|
      |rε p - rb (toUV n p)| ≤ C * ε * x^(c^2 + 2 - η) ∧
      |Gt36.bondiGammabar D rε p - Gt36.bondiGammabar DB (rb ∘ toUV n) p| ≤
        C * ε * x^(2 - η) ∧
      |partialU D φε p - (1 - ε) * partialU DB (φb ∘ toUV n) p| ≤
        C * ε * x^(1 - alphaC c - η) := by
  intro c θ T inv R Φ scaled hdiff
  have hn₄ : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ₂ : 2 * θ ≤ η := by
    dsimp only [θ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 40 * (n : ℝ))]
    nlinarith only [mul_nonneg hη.le (show 0 ≤ 40 * (n : ℝ) - 2 by linarith)]
  have hα : 1 - alphaC c - η ≤ (c^2 - 1) / 2 - 2 * θ := by
    change 1 - c^2 * (c^2 + 1) - η ≤ (c^2 - 1) / 2 - 2 * θ
    have ha : (7 / 8 : ℝ) ≤ c^2 := (b0Par_c_sq_mem n hn).1.1
    nlinarith only [hθ₂, ha, mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ c^2 + 7 / 8 by linarith)]
  let C := 2 * (B * θ⁻¹) + B * θ⁻¹^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hCR : B * θ⁻¹ ≤ C := by
    dsimp only [C]
    linarith only [show 0 ≤ B * θ⁻¹ by positivity, show 0 ≤ B * θ⁻¹^2 by positivity]
  have hCu : 2 * (B * θ⁻¹) ≤ C := le_add_of_nonneg_right (by positivity)
  have hCφ : B * θ⁻¹^2 ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C, hC, ?_⟩
  intro p hp x
  obtain ⟨hR,hRu,hQ⟩ := firstStrip_bondi_incoming_forcing hn hΛ hε hε₁ hu
    hD hDB hDBdiff hr hφ hrε hφε hdiff p hp
  have hneg : p.1 < 0 := hp.1.2.1.trans_lt (uEps_neg hε)
  have hx : 0 < x := abs_pos.mpr hneg.ne
  have hx₁ : x ≤ 1 := by
    change |p.1| ≤ 1
    rw [abs_of_neg hneg]
    linarith only [hp.1.1, hu₁]
  have scale {a b e e' : ℝ} (h : a ≤ b * ε * x^e) (hb : b ≤ C) (he : e' ≤ e) :
      a ≤ C * ε * x^e' :=
    h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hb hε.le)
      (Real.rpow_le_rpow_of_exponent_ge hx hx₁ he) (by positivity) (by positivity))
  refine ⟨scale hR hCR (by linarith), ?_, ?_⟩
  · change |(-2 : ℝ) * partialU D rε p - (-2 : ℝ) * partialU DB (rb ∘ toUV n) p| ≤ _
    rw [← mul_sub, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    apply scale (e := 2 - θ) _ hCu (by linarith)
    calc
      _ ≤ 2 * (B * θ⁻¹ * ε * x^(2 - θ)) := mul_le_mul_of_nonneg_left hRu (by norm_num)
      _ = _ := by ring
  · exact scale hQ hCφ hα

/-- The first radial derivative of `gammabar` needs only the paired
zero-order lapse and radius estimates. -/
theorem firstStrip_bondi_gammabar_radial_difference
    {Λ x a η B Cr Cγ ε : ℝ} {D De : Set (ℝ × ℝ)}
    {Ω r φ Ωe re φe : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hsole : IsDoubleNullSolution 3 Λ De Ωe re φe)
    (hp : p ∈ D) (hpe : p ∈ De)
    (hi : p ∈ closure (interior D)) (hie : p ∈ closure (interior De))
    (hx : 0 < x) (hx₁ : x ≤ 1) (ha : 0 ≤ a)
    (hB : 0 ≤ B) (hCr : 0 ≤ Cr) (hε : 0 ≤ ε)
    (hre : |re p| ≤ B * x)
    (hr : |re p - r p| ≤ Cr * ε * x^(a + 2 - η))
    (hγ : |Gt36.bondiGamma D Ω r p| ≤ B * x^(-2 : ℝ))
    (hδγ : |Gt36.bondiGamma De Ωe re p - Gt36.bondiGamma D Ω r p| ≤
      Cγ * ε * x^(-2 - η)) :
    |BdBondi.radial De re (Gt36.bondiGammabar De re) p -
      BdBondi.radial D r (Gt36.bondiGammabar D r) p| ≤
        (|Λ| * B * (Cγ + Cr)) * ε * x^(-1 - η) := by
  rw [BdBondi.bdBondi_gammabar_radial hsole hpe hie, BdBondi.bdBondi_gammabar_radial hsol hp hi]
  let γ := Gt36.bondiGamma D Ω r p
  let γe := Gt36.bondiGamma De Ωe re p
  have htelescoping : -Λ * γe * re p - -Λ * γ * r p =
      -Λ * ((γe - γ) * re p + γ * (re p - r p)) := by ring
  change |-Λ * γe * re p - -Λ * γ * r p| ≤ _
  rw [htelescoping, abs_mul, abs_neg]
  have hxpow : x^(a - η) ≤ x^(-1 - η) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx₁ (by linarith)
  have hl : |γe - γ| * |re p| ≤ B * Cγ * ε * x^(-1 - η) := by
    calc
      _ ≤ (Cγ * ε * x^(-2 - η)) * (B * x) := by
        exact mul_le_mul hδγ hre (abs_nonneg _) ((abs_nonneg _).trans hδγ)
      _ = B * Cγ * ε * (x^(-2 - η) * x^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hx, show -2 - η + 1 = -1 - η by ring]
  have hr' : |γ| * |re p - r p| ≤ B * Cr * ε * x^(-1 - η) := by
    calc
      _ ≤ (B * x^(-2 : ℝ)) * (Cr * ε * x^(a + 2 - η)) :=
        mul_le_mul hγ hr (abs_nonneg _) (by positivity)
      _ = B * Cr * ε * x^(a - η) := by
        rw [show a - η = -2 + (a + 2 - η) by ring, Real.rpow_add hx]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxpow (by positivity)
  calc
    _ ≤ |Λ| * (|γe - γ| * |re p| + |γ| * |re p - r p|) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg Λ)
      simpa only [abs_mul] using abs_add_le ((γe - γ) * re p) (γ * (re p - r p))
    _ ≤ |Λ| * (B * Cγ * ε * x^(-1 - η) + B * Cr * ε * x^(-1 - η)) :=
      mul_le_mul_of_nonneg_left (add_le_add hl hr') (abs_nonneg Λ)
    _ = _ := by ring

/-- The target's outgoing scalar difference gives the split physical
forcing row. The logarithmic loss applies only to the outgoing weight. -/
theorem firstStrip_bondi_outgoing_forcing {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn ε η B : ℝ} (hΛ : Λ < 0) (hε : 0 < ε) (hε₁ : ε < 1)
    (hu : uIn < uEps ε) (hη : 0 < η) (hη₁ : η ≤ 1) (hB : 0 < B)
    {D DB : Set (ℝ × ℝ)} {φb φε : ℝ × ℝ → ℝ}
    (hD : RrChainC.firstStrip (b0c n) Λ uIn ε ⊆ D)
    (hDB : RrChainC.firstStrip (b0c n) Λ uIn ε ⊆ DB)
    (hDBdiff : UniqueDiffOn ℝ DB)
    (hφ : DifferentiableOn ℝ (φb ∘ toUV n) DB)
    (hφε : DifferentiableOn ℝ φε D) :
    let c := b0c n
    let θ := η / (40 * (n : ℝ))
    let S := RrChainC.firstStrip c Λ uIn ε
    let T := EpsChainB.firstStripV n c Λ uIn ε
    let inv := fun z : ℝ × ℝ => (z.1, b0vOfV n z.2)
    let Φ := φε ∘ inv
    let scaled := fun z => (1 - ε) * φb z
    (∀ z ∈ T, let x := |z.1|; let y := |z.2|
      |differenceV T n ε Φ scaled z| ≤ B * θ⁻¹^2 * ε *
        (x^(c^2 + 1 - 2 * θ) + (1 + Real.log (1 / y)) * y^((n : ℝ) - 1) * x^(-(1/2 : ℝ)))) →
    ∀ p ∈ S, let x := |p.1|; let y := |b0Vchart n p.2|
      |chartVPartial (RrChainC.firstStripIndex c ε) ((cEps c ε)^2) D φε p -
        (1 - ε) * chartVPartial n (c^2) DB (φb ∘ toUV n) p| ≤
          B * θ⁻¹^2 * η⁻¹ * ε *
            (x^(c^2 + 1 - 2 * θ) + y^((n : ℝ) - 1 - η) * x^(-(1/2 : ℝ))) := by
  intro c θ S T inv Φ scaled hdiff p hp x y
  let z := toUV n p
  have hz : z ∈ T := ⟨p,hp,rfl⟩
  have hcε := (mul_pos (sub_pos.mpr hε₁) (b0Par_c_pos n hn)).ne'
  have hv (q : ℝ × ℝ) (hq : q ∈ S) : q.2 < 0 :=
    hq.2.trans_lt (vCurveEps_neg _ _ _ _ hΛ hcε (uEps_neg hε))
  have hinv (q : ℝ × ℝ) (hq : q ∈ S) : inv (toUV n q) = q :=
    Prod.ext rfl (b0vOfV_b0Vchart hn (hv q hq))
  have hEq : EqOn ((fun q => (1 - ε) * (φb ∘ toUV n) q) ∘ inv) scaled T := by
    rintro _ ⟨q,hq,rfl⟩
    change (1 - ε) * φb (toUV n (inv (toUV n q))) = (1 - ε) * φb (toUV n q)
    rw [hinv q hq]
  have hphysical := (firstStrip_differences_eq_physical hn hΛ hε hε₁ hu hDB hD
    (hφ.const_mul (1 - ε)) hφε hp).2
  change vEpsFactor n ε z.2 * partialV T Φ z -
    partialV T ((fun q => (1 - ε) * (φb ∘ toUV n) q) ∘ inv) z = _ at hphysical
  rw [Calc.partialV_congr hEq hz] at hphysical
  have hlin : chartVPartial n (c^2) DB (fun q => (1 - ε) * (φb ∘ toUV n) q) p =
      (1 - ε) * chartVPartial n (c^2) DB (φb ∘ toUV n) p := by
    rw [chartVPartial,chartVPartial]
    have hderiv := (hφ p (hDB hp)).hasFDerivWithinAt.const_mul (1 - ε)
    unfold partialV
    rw [hderiv.fderivWithin (hDBdiff p (hDB hp)), smul_apply, smul_eq_mul]
    ring
  rw [hlin] at hphysical
  have hy : 0 < y := abs_pos.mpr (b0Vchart_neg (n := n) (hv p hp)).ne
  have hcomp : (1 + Real.log (1 / y)) * y^((n : ℝ) - 1) ≤
      η⁻¹ * y^((n : ℝ) - 1 - η) := by
    have hlog : 1 + Real.log (1 / y) ≤ η⁻¹*y^(-η) := by
      simpa only [one_div,Real.inv_rpow hy.le,Real.rpow_neg hy.le] using
        Rrx294.rrP_one_add_log_le (inv_pos.mpr hy) hη hη₁
    calc
      _ ≤ (η⁻¹ * y^(-η)) * y^((n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = _ := by rw [mul_assoc,← Real.rpow_add hy]; congr 2; ring
  have hb : 0 ≤ B * θ⁻¹^2 * ε := by positivity
  have hηinv : 1 ≤ η⁻¹ := by simpa using (one_le_div hη).2 hη₁
  have hrow := hdiff z hz
  change |vEpsFactor n ε z.2 * partialV T Φ z - partialV T scaled z| ≤
    B*θ⁻¹^2*ε*(x^(c^2+1-2*θ) + (1+Real.log (1/y))*y^((n:ℝ)-1)*x^(-(1/2:ℝ))) at hrow
  rw [hphysical] at hrow
  refine hrow.trans ?_
  calc
    _ ≤ (B*θ⁻¹^2*ε)*(η⁻¹*x^(c^2+1-2*θ) +
        (η⁻¹*y^((n:ℝ)-1-η))*x^(-(1/2:ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (le_mul_of_one_le_left (by positivity) hηinv)
        (mul_le_mul_of_nonneg_right hcomp (by positivity))) hb
    _ = _ := by ring

end CriticalCollapse.Cond
