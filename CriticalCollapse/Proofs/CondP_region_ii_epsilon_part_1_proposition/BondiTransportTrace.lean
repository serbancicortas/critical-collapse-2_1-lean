module

public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.MiscBGB.CommonBackgroundChart
public import CriticalCollapse.Proofs.RiiOwnerB.ChartSourceBounds
public import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.Gcc258.Agreement
public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.Rrx294.LogPower
public import CriticalCollapse.Proofs.RrChainA.ParameterSource
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.RrChainD.FirstStripPhysicalScalarBulk
public import CriticalCollapse.Proofs.O2Chain.CharacteristicExchange

@[expose] public section

/- Adapted from CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.RadialChart. -/
namespace CriticalCollapse.Cond.FirstStripD2

open Set B0 Elem MiscBGB BdBondi

set_option autoImplicit false

private theorem partialV_pullback_at {n : ℕ} {D T : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hp : p ∈ T) (hv : p.2 < 0) (hT : UniqueDiffOn ℝ T)
    (hm : MapsTo (Eiib299.chartW n) T D)
    (hf : DifferentiableWithinAt ℝ f D (Eiib299.chartW n p)) :
    partialV T (f ∘ Eiib299.chartW n) p =
      (2 * (n : ℝ) * |p.2| ^ (2 * n - 1)) *
        partialV D f (Eiib299.chartW n p) := by
  have hd := hf.hasFDerivWithinAt.comp p
    (Eiib299.chartW_hasFDerivAt hv).hasFDerivWithinAt hm
  have he : (0, 2 * (n : ℝ) * |p.2| ^ (2 * n - 1)) =
      (2 * (n : ℝ) * |p.2| ^ (2 * n - 1)) • ((0, 1) : ℝ × ℝ) := by simp
  have he' : partialV T (f ∘ Eiib299.chartW n) p =
      fderivWithin ℝ f D (Eiib299.chartW n p) (0, 2 * (n : ℝ) * |p.2| ^ (2 * n - 1)) := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, Eiib299.chartW,
      ContinuousLinearMap.prod_apply, smul_eq_mul, partialV] using
      DoubleNull.partialV_eq_of_hasFDerivWithinAt hd (hT p hp)
  rw [he, map_smul, smul_eq_mul] at he'
  exact he'

/-- The first two radial scalar jets are invariant under the negative
power chart, including at within-domain boundary points. The second
identity needs a nonzero radial denominator only at the observation point. -/
theorem firstStrip_bondi_radial_power_chart {n : ℕ} (hn : 1 ≤ n)
    {D T : Set (ℝ × ℝ)} {r f R F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hT : UniqueDiffOn ℝ T)
    (hneg : ∀ p ∈ T, p.2 < 0)
    (hm : MapsTo (Eiib299.chartW n) T D)
    (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hR : EqOn R (r ∘ Eiib299.chartW n) T)
    (hF : EqOn F (f ∘ Eiib299.chartW n) T)
    {p : ℝ × ℝ} (hp : p ∈ T) (hV : partialV D r (Eiib299.chartW n p) ≠ 0) :
    radial T R F p = radial D r f (Eiib299.chartW n p) ∧
      radial T R (radial T R F) p =
        radial D r (radial D r f) (Eiib299.chartW n p) := by
  let J := fun z : ℝ × ℝ => 2*(n:ℝ)*|z.2|^(2*n-1)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hJ (z : ℝ × ℝ) (hz : z ∈ T) : J z ≠ 0 := by
    dsimp only [J]
    exact (mul_pos (by positivity) (pow_pos (abs_pos.mpr (hneg z hz).ne) _)).ne'
  have hrV (z : ℝ × ℝ) (hz : z ∈ T) : partialV T R z =
      J z * partialV D r (Eiib299.chartW n z) := by
    rw [Calc.partialV_congr hR hz]
    exact partialV_pullback_at hz (hneg z hz) hT hm
      (hr.differentiableOn (by norm_num) _ (hm hz))
  have hfV (z : ℝ × ℝ) (hz : z ∈ T) : partialV T F z =
      J z * partialV D f (Eiib299.chartW n z) := by
    rw [Calc.partialV_congr hF hz]
    exact partialV_pullback_at hz (hneg z hz) hT hm
      (hf.differentiableOn (by norm_num) _ (hm hz))
  have h₁ : EqOn (radial T R F) (radial D r f ∘ Eiib299.chartW n) T := by
    intro z hz
    change partialV T F z / partialV T R z = _
    rw [hfV z hz, hrV z hz, mul_div_mul_left _ _ (hJ z hz)]
    rfl
  have hd : DifferentiableWithinAt ℝ (radial D r f) D (Eiib299.chartW n p) := by
    change DifferentiableWithinAt ℝ (fun q => partialV D f q / partialV D r q) D
      (Eiib299.chartW n p)
    simp only [div_eq_mul_inv]
    have hnum := DoubleNull.differentiableWithinAt_partialV hf hD (hm hp)
    have hden := DoubleNull.differentiableWithinAt_partialV hr hD (hm hp)
    have hinv := (hasFDerivAt_inv (𝕜 := ℝ) hV).comp_hasFDerivWithinAt
      (Eiib299.chartW n p) hden.hasFDerivWithinAt
    exact (hnum.hasFDerivWithinAt.mul hinv).differentiableWithinAt
  refine ⟨h₁ hp, ?_⟩
  change partialV T (radial T R F) p / partialV T R p = _
  rw [Calc.partialV_congr h₁ hp, partialV_pullback_at hp (hneg p hp) hT hm hd, hrV p hp,
    mul_div_mul_left _ _ (hJ p hp)]
  rfl

end CriticalCollapse.Cond.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.Background. -/
namespace CriticalCollapse.Cond.FirstStripD2

open Set B0 B0x287 Elem CentreExt MiscBGB NCData O2Chain

set_option autoImplicit false

private theorem background_eq_on_paper_domain {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn : ℝ} (hΛ : Λ < 0) (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (b0D uIn) Ω r φ)
    (hd : HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ) :
    ∀ p ∈ b0D uIn, bgSourceLapse hn hΛ uIn p = Ω p ∧
      bgSourceRadius hn hΛ uIn p = r p ∧ bgSourceScalar hn hΛ uIn p = φ p := by
  obtain ⟨hsB, hdB, _, _, _⟩ := bgSource_solution hn hΛ uIn hu
  have radiusPos {O R F : ℝ × ℝ → ℝ}
      (h : HasCenterData (b0D uIn) (phiCenterLog (b0c n)) O R F) :
      ∀ p ∈ b0D uIn, p.1 < p.2 → 0 < R p := by
    intro p hp hlt
    exact lt_of_le_of_ne (h.1 p hp).1 (fun hz => hlt.ne ((h.1 p hp).2.mp hz.symm))
  have centre {O R F : ℝ × ℝ → ℝ}
      (h : HasCenterData (b0D uIn) (phiCenterLog (b0c n)) O R F)
      {p : ℝ × ℝ} (hp : p ∈ b0D uIn) :
      ∀ t ∈ Icc p.1 p.2, R (t,t) = 0 ∧ partialV (b0D uIn) R (t,t) = 1/2 ∧
        O (t,t) = 1 ∧ F (t,t) = phiCenterLog (b0c n) t := by
    intro t ht
    have htD : (t,t) ∈ b0D uIn := ⟨hp.1.trans ht.1,le_rfl,ht.2.trans_lt hp.2.2⟩
    have H := h.2 (t,t) htD rfl
    exact ⟨(h.1 (t,t) htD).2.mpr rfl,H.1,H.2.2.2.2.1,H.2.1⟩
  intro p hp
  have hTri : centreTriangle p.1 p.2 ⊆ b0D uIn :=
    fun q hq => ⟨hp.1.trans hq.1, hq.2.1, hq.2.2.trans_lt hp.2.2⟩
  exact Gcc258.gtContC_compareAt hΛ (hsB 2 le_rfl) hs hp.2.1 hTri hTri
    (radiusPos hdB) (radiusPos hd) (centre hdB hp) (centre hd hp)

/-- The two-scale outgoing radius upper bound and retained lapse bound
hold for any target background with the prescribed centre data. -/
theorem firstStrip_bondi_background_retained {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ E > 0, E ≤ 1/16 ∧ ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε : ℝ, 0 < ε → ε ≤ E →
      let c := b0c n
      let S := RrChainC.firstStrip c Λ uIn ε
      let D := b0D uIn
      let r := rb ∘ toUV n
      let γ := Gt36.bondiGamma D (paperLapse n Ωb) r
      S ⊆ D ∧ ∀ p ∈ S,
        let x := |p.1|
        let y := |b0Vchart n p.2|
        let A := x^(c^2+2) + y^(2*(n:ℝ)-1)
        chartVPartial n (c^2) D r p ≤ C*A ∧ γ p ≤ C*x^(c^2)/A := by
  obtain ⟨UB,hUB,hUB1,hUBS,EB,hEB,hEB16,C,hC,HB⟩ := iifBg hn hΛ
  obtain ⟨UG,hUG,_,EG,hEG,hEG16,HG⟩ :=
    bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hΛ
  let U := min UB UG
  let E := min EB EG
  refine ⟨U,lt_min hUB hUG,(min_le_left _ _).trans hUB1,
    E,lt_min hEB hEG,(min_le_left _ _).trans hEB16,C,hC,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hsol hcenter ε hε he c S D r γ
  have huB : uIn ∈ Ico (-UB) 0 :=
    ⟨(neg_le_neg (min_le_left UB UG)).trans hu.1,hu.2⟩
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg hUBS).trans huB.1,huB.2⟩
  have hcut : |uIn| ≤ UG := by rw [abs_of_neg hu.2]; linarith [hu.1,min_le_right UB UG]
  have heB := he.trans (min_le_left EB EG)
  have heG := he.trans (min_le_right EB EG)
  have hε1 : ε < 1 := (heG.trans hEG16).trans_lt (by norm_num)
  have hcε : cEps c ε ≠ 0 := (mul_pos (sub_pos.mpr hε1) (b0Par_c_pos n hn)).ne'
  have hsub : S ⊆ D := by
    intro p hp
    have hcurve := HG ε uIn p.1 hε heG hcut ⟨hp.1.1,hp.1.2.1⟩
    exact ⟨hp.1.1,hcurve.2.2.1.trans hp.1.2.2.1,
      hp.2.trans_lt (vCurveEps_neg _ _ _ _ hΛ hcε (uEps_neg hε))⟩
  have hs := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hsol).1
  have hagree := background_eq_on_paper_domain hn hΛ huS (GtMisc.gt19_solution_two hs) hcenter
  let Dv := toUV n '' D
  let rs := bgSourceRadius hn hΛ uIn
  let rv := bgCommonRadius hn hΛ uIn
  have eqr : EqOn rs r D := fun p hp => (hagree p hp).2.1
  refine ⟨hsub,?_⟩
  intro p hp x y A
  have hpD := hsub hp
  have hy : 0 < y := abs_pos.mpr (b0Vchart_neg hpD.2.2).ne
  have hJ : 0 < 2*(n:ℝ)*y^(2*(n:ℝ)-1) := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hV := (bgCommon_pullback_partials hn hΛ uIn huS
    (((bgSource_solution hn hΛ uIn huS).1 2 le_rfl).2.2.2.1.of_le (by norm_num)) p hpD).2
  change partialV Dv rv (toUV n p) =
    (2*(n:ℝ)*y^(2*(n:ℝ)-1))*partialV D rs p at hV
  rw [Calc.partialV_congr eqr hpD] at hV
  have hchart : partialV Dv rv (toUV n p) = chartVPartial n (c^2) D r p := by
    rw [hV, chartVPartial]
    change _ * |b0Vchart n p.2|^(2*(n:ℝ)-1) * _ = _
    rw [background_chart_power_weight hn]
  have hL : bgCommonLapse hn hΛ uIn (toUV n p) =
      (2*(n:ℝ)*y^(2*(n:ℝ)-1)) * paperLapse n Ωb p := by
    rw [bgCommon_lapse_eq hn hΛ uIn _ (b0Vchart_neg hpD.2.2)]
    change _ * bgSourceLapse hn hΛ uIn (p.1,b0vOfV n (b0Vchart n p.2)) = _
    rw [(background_power_chart 3 hn).leftInvOn hpD.2.2, Prod.mk.eta, (hagree p hpD).1]
    rfl
  have hγ : Gt36.bondiGamma Dv (bgCommonLapse hn hΛ uIn) rv (toUV n p) = γ p := by
    rw [Gt36.bondiGamma,hL,hV]
    exact mul_div_mul_left _ _ hJ.ne'
  have hrow := (HB ε uIn hε heB huB).1 p.1 p.2 ⟨hp.1.1,hp.1.2.1⟩ hp.1.2.2.1 hp.2
  refine ⟨?_, ?_⟩
  · rw [← hchart]
    exact hrow.2.2.2.2.2.1
  · rw [← hγ]
    exact hrow.2.2.2.2.2.2.1

/-- Centre-data uniqueness and radial chart invariance identify the
target's second radial background scalar jet with the selected
background's common-chart jet at the same point. -/
theorem firstStrip_bondi_background_second_eq {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V₀ : ℝ} (hΛ : Λ < 0)
    (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0) (hV₀ : 0 < V₀)
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb)
    (hcenter : HasCenterData (b0D uIn) (phiCenterLog (b0c n))
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n))
    {p : ℝ × ℝ} (hp : p ∈ b0D uIn)
    (hV : partialV (b0D uIn) (rb ∘ toUV n) p ≠ 0) :
    let D := b0D uIn
    let T := toUV n '' D
    let r := rb ∘ toUV n
    let f := φb ∘ toUV n
    let R := bgCommonRadius hn hΛ uIn
    let F := bgCommonScalar hn hΛ uIn
    BdBondi.radial D r (BdBondi.radial D r f) p =
      BdBondi.radial T R (BdBondi.radial T R F) (toUV n p) := by
  intro D T r f R F
  let rs := bgSourceRadius hn hΛ uIn
  let fs := bgSourceScalar hn hΛ uIn
  have hs := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hsol).1
  have hagree := background_eq_on_paper_domain hn hΛ hu (GtMisc.gt19_solution_two hs) hcenter
  have hr : EqOn rs r D := fun q hq => (hagree q hq).2.1
  have hf : EqOn fs f D := fun q hq => (hagree q hq).2.2
  have h₁ : EqOn (BdBondi.radial D rs fs) (BdBondi.radial D r f) D := by
    intro q hq
    simp only [BdBondi.radial, Calc.partialV_congr hr hq, Calc.partialV_congr hf hq]
  have h₂ : BdBondi.radial D rs (BdBondi.radial D rs fs) p =
      BdBondi.radial D r (BdBondi.radial D r f) p := by
    simp only [BdBondi.radial, Calc.partialV_congr h₁ hp, Calc.partialV_congr hr hp]
  have hchart : Eiib299.chartW n = (fun q : ℝ × ℝ => (q.1,b0vOfV n q.2)) := by
    funext q
    unfold Eiib299.chartW b0vOfV
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  have hinv (q : ℝ × ℝ) (hq : q ∈ D) : Eiib299.chartW n (toUV n q) = q := by
    rw [hchart]
    exact Prod.ext rfl ((background_power_chart 3 hn).leftInvOn hq.2.2)
  have hmap : MapsTo (Eiib299.chartW n) T D := by
    rintro _ ⟨q,hq,rfl⟩
    rwa [hinv q hq]
  have hneg (q : ℝ × ℝ) (hq : q ∈ T) : q.2 < 0 := by
    obtain ⟨q,hq,rfl⟩ := hq
    exact b0Vchart_neg hq.2.2
  have hc := (bgSource_solution hn hΛ uIn hu).1 3 (by norm_num)
  have hcc := bgSource_common_chart_solution hn hΛ uIn hu 3 (by norm_num)
  have hR : EqOn R (rs ∘ Eiib299.chartW n) T := by
    rw [hchart]
    exact fun _ _ => rfl
  have hF : EqOn F (fs ∘ Eiib299.chartW n) T := by
    rw [hchart]
    exact fun _ _ => rfl
  have hv : partialV D rs (Eiib299.chartW n (toUV n p)) ≠ 0 := by
    rw [hinv p hp, Calc.partialV_congr hr hp]
    exact hV
  have h :=
    (firstStrip_bondi_radial_power_chart (show 1 ≤ n by omega) hc.2.1 hcc.2.1 hneg hmap
      (hc.2.2.2.1.of_le (by norm_num)) (hc.2.2.2.2.1.of_le (by norm_num)) hR hF
      (mem_image_of_mem (toUV n) hp) hv).2
  rw [hinv p hp, h₂] at h
  exact h.symm

end CriticalCollapse.Cond.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.Boundary. -/
namespace CriticalCollapse.Cond.FirstStripD2

set_option autoImplicit false

open Set B0 Elem NCData RrChainA RrChainC

/-- Convert the target's Region I second scalar datum to the incoming
transport trace weight. The curve comparison is `K * |u|^(a+2) ≤ |v|`. -/
theorem firstStrip_bondi_second_scalar_trace_weight {a θ x y r K B BR ε Δ : ℝ}
    (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hx : 0 < x) (hy : 0 < y) (hK : 0 < K)
    (hB : 0 ≤ B) (hBR : 0 ≤ BR) (hε : 0 ≤ ε) (hr : r ≤ B * x)
    (hcurve : K * x^(a + 2) ≤ y)
    (htrace : |Δ| ≤ BR * ε * r * y⁻¹ * (x / y)^(a + 1 / 2 + 4 * θ)) :
    |Δ| ≤ (BR * B * K^(-(a + 3 / 2 + 4 * θ))) * ε *
      x^(-(a^2 + 5 * a / 2 + 3 / 2 + 4 * (a + 1) * θ)) := by
  let d := a + 1 / 2 + 4 * θ
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hpow : y^(-1 - d) ≤ (K * x^(a + 2))^(-1 - d) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hcurve (by linarith)
  calc
    _ ≤ BR * ε * r * y⁻¹ * (x / y)^d := htrace
    _ ≤ BR * ε * (B * x) * y⁻¹ * (x / y)^d := by gcongr
    _ = BR * ε * B * x^(1 + d) * y^(-1 - d) := by
      rw [Real.div_rpow hx.le hy.le, Real.rpow_add hx 1 d, Real.rpow_one,
        sub_eq_add_neg (-1 : ℝ) d, Real.rpow_add hy (-1) (-d), Real.rpow_neg_one,
        Real.rpow_neg hy.le, div_eq_mul_inv]
      ring
    _ ≤ BR * ε * B * x^(1 + d) * (K * x^(a + 2))^(-1 - d) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hx.le]
      have hexponent : 1 + d + (a + 2) * (-1 - d) =
          -(a^2 + 5 * a / 2 + 3 / 2 + 4 * (a + 1) * θ) := by dsimp only [d]; ring
      have hconstant : -1 - d = -(a + 3 / 2 + 4 * θ) := by dsimp only [d]; ring
      rw [← hexponent, Real.rpow_add hx (1 + d) ((a + 2) * (-1 - d)), ← hconstant]
      ring

/-- The target's curve hypothesis supplies the matching second-scalar
trace needed for transport, with a constant uniform up to the strip seam. -/
theorem firstStrip_bondi_second_scalar_on_matching_curve (n : ℕ) (hn : 4 ≤ n)
    {Λ η B BR : ℝ} (hΛ : Λ < 0) (hη : 0 < η) (hB : 0 < B) (hBR : 0 < BR) :
    let c := b0c n
    let θ := η / (40 * (n : ℝ))
    ∃ C > 0, ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
      ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let S := firstStrip c Λ uIn ε
      let curve := fun u => (u, vCurve (cEps c ε) Λ u)
      ∀ (r Δ : ℝ × ℝ → ℝ),
        (∀ p ∈ S, r p ≤ B * |p.1|) →
        (∀ u ∈ Icc uIn (uEps ε), |Δ (curve u)| ≤
          BR * ε * r (curve u) * |(curve u).2|⁻¹ * |u / (curve u).2|^(c^2 + 1 / 2 + 4 * θ)) →
        ∀ u ∈ Icc uIn (uEps ε),
          |Δ (curve u)| ≤ C * ε * |u|^(-(c^4 + 5 * c^2 / 2 + 3 / 2 + 4 * (c^2 + 1) * θ)) := by
  intro c θ
  obtain ⟨U, hU, _, _, _, _, _, _, _, eBase, _, hselect⟩ := rrP_source hn hΛ hη
  let E := min eBase 1
  obtain ⟨hE, hE₁, hEcut, _, _, _, _, hrows, _⟩ := hselect 1 zero_lt_one
  let K₀ := curveCoeffEps c Λ 0
  have hK₀ : 0 < K₀ := by
    unfold K₀ curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  let K := (2 : ℝ)^(-(1 / 2 : ℝ)) * K₀
  have hK : 0 < K := by dsimp [K]; positivity
  let C := BR * B * K^(-(c^2 + 3 / 2 + 4 * θ))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, U, hU, E, hE, hEcut, ?_⟩
  intro uIn huIn ε hε S curve r Δ hsize htrace u hu
  have hu₀ := hu.2.trans_lt (uEps_neg hε.1)
  have hεE : ε ≤ E := hε.2.le.trans (min_le_left _ _)
  have hε₁ : ε < 1 := (hε.2.trans_le (min_le_left _ _)).trans_le hE₁
  have hc : 0 < c := b0Par_c_pos n hn
  have hce : cEps c ε ≠ 0 := (mul_pos (sub_pos.mpr hε₁) hc).ne'
  have hv := vCurveEps_neg c Λ ε u hΛ hce hu₀
  have hvEq : vCurveEps c Λ ε u = (curve u).2 := congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) u
  have hp : curve u ∈ S := by
    refine ⟨⟨hu.1, hu.2, hvEq.le, (hvEq ▸ hv).le⟩, ?_⟩
    change (curve u).2 ≤ vCurveEps c Λ ε (uEps ε)
    rw [← hvEq]
    exact (rr64bW_curveStrictMono hΛ hce).monotoneOn hu₀.le (uEps_neg hε.1).le hu.2
  have hcs : c^2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [show c^2 = 1 - 1 / (2 * (n : ℝ)) from b0Par_c_sq n hn]
    field_simp
  have hratio := ((hrows c ε hcs hε.1 hεE).2.2.2.2.2.2.2.2 uIn huIn).1 u hu
  have hbase : |vCurveEps c Λ 0 u| = K₀ * |u|^(c^2 + 2) := by
    have hc₀ : cEps c 0 = c := by simp [cEps]
    rw [rrP_curveFormula (by rw [hc₀]; exact hc.ne') u, hc₀, abs_neg,
      abs_of_nonneg (mul_nonneg hK₀.le (by positivity))]
  have hwidth : K * |u|^(c^2 + 2) ≤ |(curve u).2| := by
    have hbasePos : 0 < |vCurveEps c Λ 0 u| := by
      rw [hbase]
      exact mul_pos hK₀ (Real.rpow_pos_of_pos (abs_pos.mpr hu₀.ne) _)
    have h := (le_div_iff₀ hbasePos).1 hratio.2.1
    rw [hbase, ← mul_assoc, hvEq] at h
    exact h
  have h := firstStrip_bondi_second_scalar_trace_weight (sq_nonneg c)
    (show 0 ≤ θ by dsimp [θ]; positivity) (abs_pos.mpr hu₀.ne) (abs_pos.mpr (hvEq ▸ hv).ne)
    hK hB.le hBR.le hε.1.le (hsize (curve u) hp) hwidth
    (by simpa only [abs_div] using htrace u hu)
  simpa only [C, show (c^2)^2 = c^4 from by ring] using h

/-- The matching endpoint has the lower incoming scale required for
the retained transport moments, expressed in the target outgoing chart. -/
theorem firstStrip_bondi_matching_lower_scale (n : ℕ) (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ K > 0, ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      ∀ u ∈ Icc uIn (uEps ε),
        K * |b0Vchart n (vCurve (cEps c ε) Λ u)|^(2*(n:ℝ)/(c^2+2)) ≤ |u| := by
  intro c
  obtain ⟨U,hU,_,_,_,_,_,_,_,eBase,_,hselect⟩ :=
    rrP_source hn hΛ (show (0 : ℝ) < 1 by norm_num)
  let E := min eBase 1
  obtain ⟨hE,_,hEcut,_,_,_,_,hrows,_⟩ := hselect 1 zero_lt_one
  let K₀ := curveCoeffEps c Λ 0
  have hK₀ : 0 < K₀ := rrP_curveCoefficient_pos hΛ
  let B := ((2:ℝ)^(1/2:ℝ)*(4:ℝ)^(c^2))*K₀
  have hB : 0 < B := by dsimp only [B]; positivity
  let H := 1 / (c^2+2)
  have hH : 0 < H := by dsimp only [H]; positivity
  let K := B^(-H)
  have hK : 0 < K := Real.rpow_pos_of_pos hB _
  refine ⟨K,hK,U,hU,E,hE,hEcut,?_⟩
  intro uIn huIn ε hε u hu
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : 0 < c := b0Par_c_pos n hn
  have hc₀ : cEps c 0 = c := by simp [cEps]
  have hcs : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := by
    rw [show c^2 = 1-1/(2*(n:ℝ)) from b0Par_c_sq n hn]
    field_simp
  let v := vCurve (cEps c ε) Λ u
  have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt (uEps_neg hε.1)).ne
  have hv : vCurveEps c Λ ε u = v :=
    congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) u
  have hbase : |vCurveEps c Λ 0 u| = K₀ * |u|^(c^2+2) := by
    rw [rrP_curveFormula (hc₀.symm ▸ hc.ne') u, hc₀, abs_neg,
      abs_of_nonneg (mul_nonneg hK₀.le (by positivity))]
  have hr := ((hrows c ε hcs hε.1 (hε.2.le.trans (min_le_left _ _))).2.2.2.2.2.2.2.2 uIn huIn).1 u hu
  have hupper : |v| ≤ B * |u|^(c^2+2) := by
    have h := (div_le_iff₀ (show 0 < |vCurveEps c Λ 0 u| by rw [hbase]; positivity)).1 hr.2.2
    rw [hv,hbase,← mul_assoc] at h
    exact h
  have heq : |b0Vchart n v|^(2*(n:ℝ)/(c^2+2)) = |v|^H := by
    rw [b0Vchart,abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    dsimp only [H]
    field_simp
  rw [heq]
  calc
    _ ≤ K*(B*|u|^(c^2+2))^H :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hupper hH.le) hK.le
    _ = _ := by
      rw [Real.mul_rpow hB.le (by positivity),← Real.rpow_mul hx.le,
        show (c^2+2)*H = 1 by dsimp [H]; field_simp [show 0 < c^2 + 2 by positivity],
        Real.rpow_one,← mul_assoc]
      change B^(-H)*B^H*|u| = |u|
      rw [← Real.rpow_add hB,neg_add_cancel,Real.rpow_zero,one_mul]

end CriticalCollapse.Cond.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.MiscBGB.FirstStripPhysicalDomain. -/
namespace CriticalCollapse.MiscBGB.FirstStripD2
open CriticalCollapse.Cond.FirstStripD2
open Set NCData Elem Riixi300 RrChainD Rrx294 O2Chain

/-- RR-O2 §2 and §4.3, physical first-strip domain for the printed
integrals. The closed strip has unique derivatives, is contained in
the closure of its interior, and contains every source characteristic
triangle through an admissible observation point. -/
theorem firstStrip_physical_integral_domain {c Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (hce : cEps c ε ≠ 0) (hu : uIn < Elem.uEps ε) :
    let S := RrChainC.firstStrip c Λ uIn ε
    UniqueDiffOn ℝ S ∧ S ⊆ closure (interior S) ∧
      ∀ p ∈ S, characteristicRegion (cEps c ε) Λ p.1 p.2 ⊆ S := by
  intro S
  let ce := cEps c ε
  let t := Elem.uEps ε
  let v := epsilonSeam c Λ ε
  have ht : t < 0 := Elem.uEps_neg he
  obtain ⟨hS,hCurve,_⟩ := rr64b1_realIndexFirstStrip hΛ he hce (uIn := uIn)
  have hvEq : v = vCurve ce Λ t := hCurve t
  have hv : v < 0 := hvEq.symm ▸ xi_vCurve_neg_of_neg hce hΛ ht
  have hInv : uCurve ce Λ v = t := by
    rw [hvEq, Riid288.uCurve_vCurve (sq_pos_of_ne_zero hce) hΛ ht]
  have hu' : uIn < uCurve ce Λ v := hInv.symm ▸ hu
  have hIn : (uIn,v) ∈ regionII ce Λ uIn :=
    ⟨le_rfl,hu.trans ht, (o2Mj_curveOrder (sq_pos_of_ne_zero hce) hΛ (hu.trans ht) hv).2 hu'.le,hv⟩
  obtain ⟨hDiff,hCl⟩ := regionIIBootXi_calculus hce hΛ hIn hu'
  refine ⟨by simpa only [S,hS] using hDiff,by simpa only [S,hS] using hCl,?_⟩
  intro p hp q hq
  have hp0 : p.2 < 0 := hp.2.trans_lt hv
  have hb0 := xi_uCurve_neg_of_neg hce hΛ hp0
  have hbt : uCurve ce Λ p.2 ≤ t := by
    rw [← hInv]
    apply (o2Mj_curveOrder (sq_pos_of_ne_zero hce) hΛ hb0 hv).1
    rw [Riid288.vCurve_uCurve (sq_pos_of_ne_zero hce) hΛ hp0]
    exact hp.2
  refine ⟨⟨hp.1.1.trans hq.1,hq.2.1.trans hbt,?_,hq.2.2.2.trans hp0.le⟩,
    hq.2.2.2.trans hp.2⟩
  rw [hCurve]
  exact hq.2.2.1

end CriticalCollapse.MiscBGB.FirstStripD2
