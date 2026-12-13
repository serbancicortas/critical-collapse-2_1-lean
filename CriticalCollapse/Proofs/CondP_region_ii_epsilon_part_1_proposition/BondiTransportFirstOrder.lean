module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BondiTransportTrace
public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.RiiOwnerB.ChartSourceBounds
public import CriticalCollapse.Proofs.B0x287.Radius
public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.Rrx294.LogPower
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.FrontierGT.BackgroundCurve
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.MiscBGB.CommonBackgroundChart

@[expose] public section

/- Adapted from CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.Characteristic. -/
namespace CriticalCollapse.Cond.FirstStripD2
open CriticalCollapse.MiscBGB.FirstStripD2

open Set NCData Elem RrChainC

set_option autoImplicit false

/-- The incoming segment through a strip point reaches the matching
curve while staying in the strip, including on both end faces. -/
theorem firstStrip_bondi_matching_segment {c Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (hc : cEps c ε ≠ 0) (hu : uIn < uEps ε)
    {p : ℝ × ℝ} (hp : p ∈ firstStrip c Λ uIn ε) :
    let b := uCurve (cEps c ε) Λ p.2
    b ∈ Icc p.1 (uEps ε) ∧ vCurve (cEps c ε) Λ b = p.2 ∧
      ∀ t ∈ Icc p.1 b, (t,p.2) ∈ firstStrip c Λ uIn ε := by
  intro b
  have hEnd := uEps_neg he
  have hpv : p.2 < 0 := hp.2.trans_lt (vCurveEps_neg _ _ _ _ hΛ hc hEnd)
  have hpu := hp.1.2.1.trans_lt hEnd
  have hcv : vCurve (cEps c ε) Λ b = p.2 :=
    Riid288.vCurve_uCurve (sq_pos_of_ne_zero hc) hΛ hpv
  have hbt : b ≤ uEps ε := by
    have hb0 := Riixi300.xi_uCurve_neg_of_neg hc hΛ hpv
    have hmono := O2Chain.o2Mj_curveMonotone (sq_pos_of_ne_zero hc) hΛ
    have h := hmono.le_iff_le (show b ∈ Iic 0 from hb0.le) (show uEps ε ∈ Iic 0 from hEnd.le)
    apply h.mp
    rw [hcv, ← Eps290.vCurveEps_eq_vCurve]
    exact hp.2
  have hqb : p.1 ≤ b :=
    (Riixi300.vCurve_le_iff_le_uCurve hc hΛ hpu hpv).1 (by
      simpa only [← Eps290.vCurveEps_eq_vCurve] using hp.1.2.2.1)
  refine ⟨⟨hqb,hbt⟩,hcv,?_⟩
  intro t ht
  have hReg : (t,p.2) ∈ O2Chain.characteristicRegion (cEps c ε) Λ p.1 p.2 := by
    refine ⟨ht.1,ht.2,?_,le_rfl⟩
    exact (Riixi300.vCurve_le_iff_le_uCurve hc hΛ
      (ht.2.trans_lt (hbt.trans_lt hEnd)) hpv).2 ht.2
  exact (CriticalCollapse.MiscBGB.FirstStripD2.firstStrip_physical_integral_domain hΛ he hc hu).2.2 p hp hReg

/-- The physical incoming radius derivative decreases along each
outgoing section of the strip, by the mixed-radius equation. -/
theorem firstStrip_bondi_incoming_radius_le_trace {c Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (hc : cEps c ε ≠ 0) (hu : uIn < uEps ε)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hD : firstStrip c Λ uIn ε ⊆ D)
    (hr : ∀ p ∈ firstStrip c Λ uIn ε, 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ firstStrip c Λ uIn ε) :
    partialU D r p ≤ partialU D r (p.1, vCurveEps c Λ ε p.1) := by
  let a := vCurveEps c Λ ε p.1
  let g := fun v : ℝ => (p.1,v)
  let f := partialU D r ∘ g
  have hm : MapsTo g (Icc a p.2) (firstStrip c Λ uIn ε) := by
    intro v hv
    exact ⟨⟨hp.1.1,hp.1.2.1,hv.1,hv.2.trans hp.1.2.2.2⟩,hv.2.trans hp.2⟩
  have hg (v : ℝ) : HasDerivAt g (0,1) v := by
    simpa [g] using (hasDerivAt_const v p.1).prodMk (hasDerivAt_id v)
  have hreg : ContDiffOn ℝ 1 (partialU D r) D :=
    Calc.contDiffOn_partialU hsol.2.1 (hsol.2.2.2.1.of_le (by norm_num))
  have hder (v : ℝ) (hv : v ∈ Icc a p.2) :
      HasDerivWithinAt f (partialV D (partialU D r) (g v)) (Icc a p.2) v := by
    have hd := (hreg.differentiableOn (by norm_num) _ (hD (hm hv))).hasFDerivWithinAt
    exact hd.comp_hasDerivWithinAt v (hg v).hasDerivWithinAt (hm.mono_right hD)
  have hanti : AntitoneOn f (Icc a p.2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact hreg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (hm.mono_right hD)
    · intro v hv
      have hv' : v ∈ Icc a p.2 := interior_subset hv
      exact ((hder v hv').hasDerivAt (mem_interior_iff_mem_nhds.mp hv)).differentiableAt.differentiableWithinAt
    · intro v hv
      have hv' : v ∈ Icc a p.2 := interior_subset hv
      have hmem := hD (hm hv')
      have hclosed : g v ∈ closure (interior D) :=
        closure_mono (interior_mono hD)
          ((CriticalCollapse.MiscBGB.FirstStripD2.firstStrip_physical_integral_domain hΛ he hc hu).2.1 (hm hv'))
      rw [((hder v hv').hasDerivAt (mem_interior_iff_mem_nhds.mp hv)).deriv,
        ← DoubleNull.partialU_partialV_comm (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1 hmem hclosed]
      have heq := (hsol.2.2.2.2.2.2 _ hmem).2.1
      have hnonpos : Λ * Ω (g v) * r (g v) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hΛ.le (hsol.2.2.2.2.2.1 _ hmem).le)
          (hr _ (hm hv')).le
      linarith only [heq, hnonpos]
  exact hanti ⟨le_rfl,hp.1.2.2.1⟩ ⟨hp.1.2.2.1,le_rfl⟩ hp.1.2.2.1

/-- A uniform incoming-radius comparison and the background trace
give the nonpositive perturbed incoming derivative used in transport. -/
theorem firstStrip_bondi_incoming_radius_nonpos {c Λ uIn ε A C : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (hc : cEps c ε ≠ 0) (hu : uIn < uEps ε)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hsmall : |uIn| ≤ min 1 (1 / (4 * (C + 1))))
    (hεsmall : ε ≤ 1 / (4 * (A + 1)))
    {D DB : Set (ℝ × ℝ)} {Ω re φ r : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω re φ)
    (hD : firstStrip c Λ uIn ε ⊆ D)
    (hr : ∀ p ∈ firstStrip c Λ uIn ε, 0 < re p)
    (htrace : ∀ u ∈ Icc uIn (uEps ε),
      |partialU DB r (u,vCurveEps c Λ ε u) + 1/2| ≤ C * |u|^2)
    (hcompare : ∀ u ∈ Icc uIn (uEps ε),
      |partialU D re (u,vCurveEps c Λ ε u) -
        partialU DB r (u,vCurveEps c Λ ε u)| ≤ A * ε) :
    ∀ p ∈ firstStrip c Λ uIn ε, partialU D re p ≤ 0 := by
  intro p hp
  have hmem : p.1 ∈ Icc uIn (uEps ε) := ⟨hp.1.1,hp.1.2.1⟩
  have hx : |p.1| ≤ |uIn| := by
    rw [abs_of_neg (hmem.2.trans_lt (uEps_neg he)), abs_of_neg (hu.trans (uEps_neg he))]
    exact neg_le_neg hmem.1
  have hx1 := hx.trans (hsmall.trans (min_le_left _ _))
  have hCx : C * |p.1|^2 ≤ 1/4 := by
    calc
      _ ≤ (C+1)*|p.1| :=
        mul_le_mul (by linarith) (by nlinarith [abs_nonneg p.1]) (sq_nonneg _) (by linarith)
      _ ≤ (C+1)*(1/(4*(C+1))) :=
        mul_le_mul_of_nonneg_left (hx.trans (hsmall.trans (min_le_right _ _))) (by linarith)
      _ = _ := by field_simp
  have hAe : A * ε ≤ 1/4 := by
    calc
      _ ≤ (A+1)*ε := mul_le_mul_of_nonneg_right (by linarith) he.le
      _ ≤ (A+1)*(1/(4*(A+1))) := mul_le_mul_of_nonneg_left hεsmall (by linarith)
      _ = _ := by field_simp
  have hb := le_trans (le_abs_self _) ((htrace p.1 hmem).trans hCx)
  have hd := le_trans (le_abs_self _) ((hcompare p.1 hmem).trans hAe)
  have hm := firstStrip_bondi_incoming_radius_le_trace hΛ he hc hu hsol hD hr hp
  linarith only [hm,hb,hd]

end CriticalCollapse.Cond.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.FirstOrder. -/
namespace CriticalCollapse.Cond.FirstStripD2
open CriticalCollapse.MiscBGB.FirstStripD2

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
  have hS := (CriticalCollapse.MiscBGB.FirstStripD2.firstStrip_physical_integral_domain hΛ hε hcε hu).1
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

end CriticalCollapse.Cond.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.IncomingSign. -/
namespace CriticalCollapse.Cond.FirstStripD2
open CriticalCollapse.MiscBGB.FirstStripD2

open Set B0 B0x287 Elem NCData RrChainC

set_option autoImplicit false

/-- The incoming radius derivative in the target perturbation has the
sign required by the transport estimate. The cutoffs are uniform in
both fields and the cone. -/
theorem firstStrip_bondi_incoming_sign_of_comparisons {n : ℕ} (hn : 4 ≤ n)
    {Λ η B : ℝ} (hΛ : Λ < 0) (hη : 0 < η) (hη₁ : η ≤ 1) (hB : 0 < B) :
    let c := b0c n
    let θ := η / (40 * (n : ℝ))
    ∃ U > 0, ∃ E > 0, E ≤ 1 / 16 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let S := firstStrip c Λ uIn ε
      let T := EpsChainB.firstStripV n c Λ uIn ε
      let inv := fun z : ℝ × ℝ => (z.1,b0vOfV n z.2)
      ∀ (D : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
        S ⊆ D → S ⊆ b0D uIn → IsDoubleNullSolution 3 Λ D Ωε rε φε →
        (∀ p ∈ S, |p.1| / B ≤ rε p) →
        (∀ z ∈ T, |NCData.differenceU T (rε ∘ inv) rb z| ≤
          B * θ⁻¹ * ε * |z.1|^(2 - θ)) →
        ∀ p ∈ S, partialU D rε p ≤ 0 := by
  intro c θ
  obtain ⟨e, he, U₀, hU₀, C, hC, hBG, H⟩ := FrontierGT.bgCeps hn hΛ
  let A := B * θ⁻¹
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθsmall : θ ≤ 2 := by
    dsimp only [θ]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hA : 0 < A := by dsimp [A]; positivity
  let U := min U₀ (min (1/2) (1/(4*(C+1))))
  let E := min (1/16) (min (min e (1/20)) (1/(4*(A+1))))
  have hU : 0 < U := lt_min hU₀ (lt_min (by norm_num) (by positivity))
  have hE : 0 < E := lt_min (by norm_num) (lt_min hBG (by positivity))
  refine ⟨U,hU,E,hE,min_le_left _ _,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hs hcenter ε hε S T inv D Ωε rε φε hD hDB hsol hsize hdiff
  have hUhalf : U ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hUsmall : U ≤ 1/(4*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have hu1 : -1 < uIn := by linarith only [hu.1,hUhalf]
  have heCut := hε.2.le.trans (min_le_left _ _)
  have he16 := heCut.trans (min_le_left _ _)
  have heSmall := heCut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have heBG := heCut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₁ : ε < 1 := he16.trans_lt (by norm_num)
  have htime := ((bn01_between_iff hu.2 hu1 hε.1).2 (hε.2.trans_le (min_le_right _ _))).1
  have hc := (mul_pos (sub_pos.mpr hε₁) (b0Par_c_pos n hn)).ne'
  have hsB := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hs).1
  have huBG : uIn ∈ Ico (-U₀) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have hb := H uIn huBG V₀ hV₀ Ωb rb φb hs hcenter ε ⟨hε.1,heBG⟩
  have htrace (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) :
      |partialU (b0D uIn) (rb ∘ toUV n) (u,vCurveEps c Λ ε u) + 1/2| ≤ C*|u|^2 := by
    obtain ⟨_,_,_,_,_,_,_,hrow,_,_⟩ := hb u hu
    exact hrow
  have hpos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < rε p :=
    (div_pos (abs_pos.mpr (hp.1.2.1.trans_lt (uEps_neg hε.1)).ne) hB).trans_le (hsize p hp)
  refine firstStrip_bondi_incoming_radius_nonpos hΛ hε.1 hc htime hA.le hC.le
    (le_min (huAbs.trans (hUhalf.trans (by norm_num))) (huAbs.trans hUsmall))
    heSmall hsol hD hpos htrace ?_
  intro u hu
  let p := (u,vCurveEps c Λ ε u)
  have huNeg := hu.2.trans_lt (uEps_neg hε.1)
  have hp : p ∈ S :=
    ⟨⟨hu.1,hu.2,le_rfl,(vCurveEps_neg c Λ ε u hΛ hc huNeg).le⟩,
      (rr64bW_curveStrictMono hΛ hc).monotoneOn huNeg.le (uEps_neg hε.1).le hu.2⟩
  have hchart := (firstStrip_differences_eq_physical hn hΛ hε.1 hε₁ htime hDB hD
    (hsB.2.2.2.1.differentiableOn (by norm_num))
    (hsol.2.2.2.1.differentiableOn (by norm_num)) hp).1
  let z := toUV n p
  have hz : z ∈ T := ⟨p,hp,rfl⟩
  have heq : EqOn ((rb ∘ toUV n) ∘ inv) rb T := by
    rintro _ ⟨q,hq,rfl⟩
    have hv := hq.2.trans_lt (vCurveEps_neg c Λ ε _ hΛ hc (uEps_neg hε.1))
    change rb (toUV n (q.1,b0vOfV n (b0Vchart n q.2))) = _
    rw [b0vOfV_b0Vchart hn hv, Prod.mk.eta]
  change partialU T (rε ∘ inv) z - partialU T ((rb ∘ toUV n) ∘ inv) z = _ at hchart
  rw [Calc.partialU_congr heq hz] at hchart
  have h := hdiff z hz
  change |partialU T (rε ∘ inv) z - partialU T rb z| ≤ A * ε * |u|^(2-θ) at h
  rw [hchart] at h
  have hU1 : |u| ≤ 1 := by
    rw [abs_of_neg huNeg]
    linarith only [hu.1, show -U ≤ uIn from ‹uIn ∈ Ico (-U) 0›.1, hUhalf]
  exact h.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_one (abs_nonneg u) hU1 (sub_nonneg.mpr hθsmall))
    (mul_nonneg hA.le hε.1.le)).trans_eq (mul_one _))

end CriticalCollapse.Cond.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.Propagator. -/
namespace CriticalCollapse.Cond.FirstStripD2
open CriticalCollapse.MiscBGB.FirstStripD2

open B0 B0x287 Elem NCData O2Chain Rrx294 Set

set_option autoImplicit false

private theorem bounded_firstStrip_log {ε x B : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hx : |uEps ε| ≤ x) (hx₁ : x ≤ 1) (hB : 0 ≤ B) :
    B * ε * (1 + Real.log (1 / x)) ≤ B * (1 + Real.log 2) := by
  have hx₀ := (abs_pos.mpr (uEps_neg hε).ne).trans_le hx
  rw [one_div,Real.log_inv,← abs_of_nonpos (Real.log_nonpos hx₀.le hx₁)]
  have hlog := rrP_logWidth hε hx hx₁
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [mul_add, mul_one]
  exact add_le_add hε₁ hlog

private theorem firstStrip_chart_ratio {ε B x s d₀ d₁ e₀ e₁ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : 0 ≤ B)
    (hx : |uEps ε| ≤ x) (hx₁ : x ≤ 1) (hs : |uEps ε| ≤ s) (hs₁ : s ≤ 1)
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (he₀ : 0 < e₀) (he₁ : 0 < e₁)
    (hlog₀ : |Real.log e₀ - Real.log d₀| ≤ B * ε * (1 + Real.log (1 / x)))
    (hlog₁ : |Real.log e₁ - Real.log d₁| ≤ B * ε * (1 + Real.log (1 / s))) :
    e₁ / e₀ ≤ Real.exp (2 * B * (1 + Real.log 2)) * (d₁ / d₀) := by
  let M := B * (1 + Real.log 2)
  have h₀ : |Real.log e₀ - Real.log d₀| ≤ M :=
    hlog₀.trans (bounded_firstStrip_log hε hε₁ hx hx₁ hB)
  have h₁ : |Real.log e₁ - Real.log d₁| ≤ M :=
    hlog₁.trans (bounded_firstStrip_log hε hε₁ hs hs₁ hB)
  have hdiff : Real.log e₁ - Real.log d₁ - (Real.log e₀ - Real.log d₀) ≤ 2*M := by
    linarith only [(abs_le.mp h₀).1,(abs_le.mp h₁).2]
  have hexp := Real.exp_le_exp.mpr hdiff
  rw [Real.exp_sub,Real.exp_sub,Real.exp_sub,Real.exp_log he₀,Real.exp_log he₁,
    Real.exp_log hd₀,Real.exp_log hd₁] at hexp
  calc
    e₁ / e₀ = (e₁ / d₁ / (e₀ / d₀)) * (d₁ / d₀) := by
      field_simp
    _ ≤ Real.exp (2 * M) * (d₁ / d₀) :=
      mul_le_mul_of_nonneg_right hexp (div_nonneg hd₁.le hd₀.le)
    _ = _ := by dsimp [M]; ring_nf

/-- A uniform log comparison at two points with the same outgoing label
converts the background radius upper and lower rows to the physical
perturbed outgoing-derivative ratio. -/
theorem firstStrip_bondi_outgoing_ratio {D De : Set (ℝ × ℝ)}
    {r re : ℝ × ℝ → ℝ} {u t v : ℝ}
    {m me a ae ε B L T X : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : 0 < B)
    (hx : |uEps ε| ≤ |u|) (hx₁ : |u| ≤ 1)
    (hs : |uEps ε| ≤ |t|) (hs₁ : |t| ≤ 1)
    (hX : 0 < X)
    (hd : ∀ w ∈ ({u,t} : Set ℝ), 0 < chartVPartial m a D r (w,v))
    (he : ∀ w ∈ ({u,t} : Set ℝ), 0 < chartVPartial me ae De re (w,v))
    (hlog : ∀ w ∈ ({u,t} : Set ℝ),
      |Real.log (chartVPartial me ae De re (w,v)) - Real.log (chartVPartial m a D r (w,v))| ≤
        B * ε * (1 + Real.log (1 / |w|)))
    (hLower : X / B ≤ chartVPartial m a D r (u,v))
    (hUpper : chartVPartial m a D r (t,v) ≤ L * T) :
    partialV De re (t,v) / partialV De re (u,v) ≤
      (Real.exp (2 * B * (1 + Real.log 2)) * L * B) * (T / X) := by
  have hu : u ∈ ({u,t} : Set ℝ) := by simp
  have ht : t ∈ ({u,t} : Set ℝ) := by simp
  let d₀ := chartVPartial m a D r (u,v)
  let d₁ := chartVPartial m a D r (t,v)
  let e₀ := chartVPartial me ae De re (u,v)
  let e₁ := chartVPartial me ae De re (t,v)
  have hcomparison : e₁ / e₀ ≤ Real.exp (2 * B * (1 + Real.log 2)) * (d₁ / d₀) :=
    firstStrip_chart_ratio hε hε₁ hB.le hx hx₁ hs hs₁
      (hd u hu) (hd t ht) (he u hu) (he t ht) (hlog u hu) (hlog t ht)
  have hfactor : 2 * me * |v|^ae ≠ 0 := by
    intro hz
    have hpos := he u hu
    change 0 < (2 * me * |v|^ae) * partialV De re (u,v) at hpos
    rw [hz, zero_mul] at hpos
    exact (lt_irrefl 0) hpos
  have hcancel : e₁ / e₀ = partialV De re (t,v) / partialV De re (u,v) := by
    dsimp [e₁,e₀,chartVPartial]
    exact mul_div_mul_left _ _ hfactor
  have hT : 0 ≤ L * T := (hd t ht).le.trans hUpper
  have hdiv : d₁ / d₀ ≤ (L*T)/(X/B) :=
    (div_le_div_of_nonneg_right hUpper (hd u hu).le).trans
      (div_le_div_of_nonneg_left hT (div_pos hX hB) hLower)
  rw [← hcancel]
  exact hcomparison.trans ((mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le).trans_eq (by
    rw [div_div_eq_mul_div]
    ring))

/-- Retain both outgoing scales in the characteristic kernel by combining
the fixed-ray derivative comparison with the two radius size bounds. -/
theorem firstStrip_bondi_kernel_of_ratio {D : Set (ℝ × ℝ)}
    {r : ℝ × ℝ → ℝ} {u t v B K Q : ℝ}
    (hu : 0 < |u|) (hB : 0 < B)
    (hru : |u|/B ≤ r (u,v)) (hrt : r (t,v) ≤ B*|t|)
    (hratio₀ : 0 ≤ partialV D r (t,v) / partialV D r (u,v))
    (hratio : partialV D r (t,v) / partialV D r (u,v) ≤ K * Q) :
    Real.sqrt (r (t,v) / r (u,v)) *
      (partialV D r (t,v) / partialV D r (u,v))^2 ≤
      B*K^2 * (Real.sqrt (|t| / |u|) * Q^2) := by
  have hpos := (div_pos hu hB).trans_le hru
  have hR : r (t,v) / r (u,v) ≤ B^2*(|t|/|u|) := by
    calc
      _ ≤ (B*|t|)/r (u,v) := div_le_div_of_nonneg_right hrt hpos.le
      _ ≤ (B*|t|)/(|u|/B) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hu hB) hru
      _ = _ := by rw [div_div_eq_mul_div]; ring
  have hS := Real.sqrt_le_sqrt hR
  rw [Real.sqrt_mul (sq_nonneg B),Real.sqrt_sq hB.le] at hS
  calc
    _ ≤ (B * Real.sqrt (|t|/|u|)) * (K*Q)^2 :=
      mul_le_mul hS (pow_le_pow_left₀ hratio₀ hratio 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- The original physical perturbed kernel on the first strip, with
the retained two-scale comparison for all points on one ray. -/
theorem firstStrip_bondi_retained_kernel {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn ε B C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (huIn : -1 ≤ uIn) (hB : 0 < B)
    {D DB : Set (ℝ × ℝ)} {r re : ℝ × ℝ → ℝ} :
    let c := b0c n
    let S := RrChainC.firstStrip c Λ uIn ε
    let dv := chartVPartial n (c^2) DB
    let dve := chartVPartial (RrChainC.firstStripIndex c ε) ((cEps c ε)^2) D
    let A := fun p : ℝ × ℝ =>
      |p.1|^(c^2+2) + |b0Vchart n p.2|^(2*(n:ℝ)-1)
    (∀ p ∈ S,
      |p.1|/B ≤ re p ∧ re p ≤ B*|p.1| ∧
      0 < dv r p ∧ 0 < dve re p ∧ A p/B ≤ dv r p ∧ dv r p ≤ C*A p ∧
      |Real.log (dve re p) - Real.log (dv r p)| ≤
        B*ε*(1 + Real.log (1 / |p.1|))) →
    ∀ u t v : ℝ, (u,v) ∈ S → (t,v) ∈ S →
      Real.sqrt (re (t,v) / re (u,v)) *
        (partialV D re (t,v) / partialV D re (u,v))^2 ≤
        B*(Real.exp (2 * B * (1 + Real.log 2))*C*B)^2 *
          (Real.sqrt (|t|/|u|) * (A (t,v)/A (u,v))^2) := by
  intro c S dv dve A h u t v hu ht
  have hscale (p : ℝ × ℝ) (hp : p ∈ S) : |uEps ε| ≤ |p.1| ∧ |p.1| ≤ 1 := by
    rw [abs_of_neg (uEps_neg hε), abs_of_neg (hp.1.2.1.trans_lt (uEps_neg hε))]
    exact ⟨neg_le_neg hp.1.2.1, by linarith only [huIn,hp.1.1]⟩
  have hxu : 0 < |u| := (abs_pos.mpr (uEps_neg hε).ne).trans_le (hscale _ hu).1
  have hAu : 0 < A (u,v) :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hxu _) (by positivity)
  have hcε : (cEps c ε)^2 < 1 := by
    have hc : c^2 < 1 := (b0Par_c_sq_mem n hn).1.2
    rw [cEps,mul_pow]
    refine (mul_le_of_le_one_left (sq_nonneg _) ?_).trans_lt hc
    simpa only [one_pow] using pow_le_pow_left₀ (sub_nonneg.mpr hε₁)
      (sub_le_self 1 hε.le) 2
  have hm : 0 ≤ RrChainC.firstStripIndex c ε := by
    unfold RrChainC.firstStripIndex
    exact one_div_nonneg.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr hcε.le))
  have hk : 0 ≤ 2*RrChainC.firstStripIndex c ε*|v|^((cEps c ε)^2) := by positivity
  have hV (w : ℝ) (hw : (w,v) ∈ S) : 0 < partialV D re (w,v) := by
    have hh := (h _ hw).2.2.2.1
    change 0 < (2*RrChainC.firstStripIndex c ε*|v|^((cEps c ε)^2))*partialV D re (w,v) at hh
    by_contra! hneg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hk hneg)) hh
  have hmem : ∀ w ∈ ({u,t} : Set ℝ), (w,v) ∈ S := by
    intro w hw
    rcases (show w = u ∨ w = t by simpa using hw) with rfl | rfl
    · exact hu
    · exact ht
  have hratio := firstStrip_bondi_outgoing_ratio (D := DB) (De := D)
    (r := r) (re := re) (m := n) (me := RrChainC.firstStripIndex c ε)
    (a := c^2) (ae := (cEps c ε)^2) (L := C) (T := A (t,v))
    (X := A (u,v)) hε hε₁ hB (hscale _ hu).1 (hscale _ hu).2
    (hscale _ ht).1 (hscale _ ht).2 hAu
    (fun w hw => (h _ (hmem w hw)).2.2.1)
    (fun w hw => (h _ (hmem w hw)).2.2.2.1)
    (fun w hw => (h _ (hmem w hw)).2.2.2.2.2.2)
    (h _ hu).2.2.2.2.1 (h _ ht).2.2.2.2.2.1
  exact firstStrip_bondi_kernel_of_ratio hxu hB (h _ hu).1 (h _ ht).2.1
    (div_nonneg (hV t ht).le (hV u hu).le) hratio

/-- At the matching endpoint the landed physical outgoing derivative
upper bound gives a numerator with only the outgoing weight. -/
theorem firstStrip_bondi_matching_outgoing_ratio {n : ℕ} (hn : 4 ≤ n)
    {ε B u t v : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : 0 < B)
    (hu : |uEps ε| ≤ |u|) (hu₁ : |u| ≤ 1) (ht : |uEps ε| ≤ |t|) (ht₁ : |t| ≤ 1)
    {D DB : Set (ℝ × ℝ)} {r re : ℝ × ℝ → ℝ}
    (hTrace : partialV DB r (t,v) ≤ 3/4) :
    let c := b0c n
    let dv := chartVPartial n (c^2) DB
    let dve := chartVPartial (RrChainC.firstStripIndex c ε) ((cEps c ε)^2) D
    (∀ w ∈ ({u,t} : Set ℝ), 0 < dv r (w,v)) →
    (∀ w ∈ ({u,t} : Set ℝ), 0 < dve re (w,v)) →
    (∀ w ∈ ({u,t} : Set ℝ),
      |Real.log (dve re (w,v)) - Real.log (dv r (w,v))| ≤
        B*ε*(1+Real.log (1 / |w|))) →
    |u|^(c^2+2)/B ≤ dv r (u,v) →
    partialV D re (t,v) / partialV D re (u,v) ≤
      (Real.exp (2*B*(1+Real.log 2)) * ((3/2)*(n:ℝ)) * B) *
        (|b0Vchart n v|^(2*(n:ℝ)-1)/|u|^(c^2+2)) := by
  intro c dv dve hpos hpose hlog hlo
  have hX : 0 < |u|^(c^2+2) :=
    Real.rpow_pos_of_pos ((abs_pos.mpr (uEps_neg hε).ne).trans_le hu) _
  have hUpper : dv r (t,v) ≤ ((3/2)*(n:ℝ)) * |b0Vchart n v|^(2*(n:ℝ)-1) := by
    change (2 * (n:ℝ) * |v|^(c^2)) * partialV DB r (t,v) ≤ _
    rw [← MiscBGB.background_chart_power_weight hn]
    exact (mul_le_mul_of_nonneg_left hTrace (by positivity)).trans_eq (by ring)
  exact firstStrip_bondi_outgoing_ratio hε hε₁ hB hu hu₁ ht ht₁ hX hpos hpose hlog hlo hUpper

end CriticalCollapse.Cond.FirstStripD2
