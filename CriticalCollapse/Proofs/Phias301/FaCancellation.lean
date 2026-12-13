module

public import Mathlib
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.Rii153.Estimate
public import CriticalCollapse.Proofs.Rii153.RegionGeometry
public import CriticalCollapse.Proofs.Mixed204.ExpFactor
public import CriticalCollapse.Proofs.Rii295.ScalarApprox
public import CriticalCollapse.Proofs.Phia285.ParameterSign

@[expose] public section

namespace CriticalCollapse.Phias301

open Set DoubleNull Topology

/-- `regionII c Λ uIn` has `UniqueDiffOn` for `c ≠ 0` and `Λ < 0` (via `Rii153.sourceRegionII_calculus`). -/
lemma regionII_uniqueDiffOn {c Λ uIn : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0) :
    UniqueDiffOn ℝ (regionII c Λ uIn) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hexp : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
    unfold alphaC; field_simp [hc2.ne']; ring
  have hEq : regionII c Λ uIn = XiOde.regionII uIn (XiOde.paperCurve Λ c) := by
    ext ⟨u, v⟩
    simp only [regionII, XiOde.regionII, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨huIn, hu0, hvlo, hv0⟩
      refine ⟨⟨huIn, hu0⟩, ?_, hv0⟩
      unfold XiOde.paperCurve XiOde.sourceCurve
      unfold zC at hvlo
      rw [hexp, abs_of_neg hu0] at hvlo
      linarith [hvlo]
    · rintro ⟨⟨huIn, hu0⟩, hvlo, hv0⟩
      refine ⟨huIn, hu0, ?_, hv0⟩
      unfold XiOde.paperCurve XiOde.sourceCurve at hvlo
      unfold zC
      rw [hexp, abs_of_neg hu0]
      linarith [hvlo]
  rw [hEq]
  exact (Rii153.sourceRegionII_calculus uIn Λ c hΛ).1

/-- Positivity of `dvRA c Λ p` when `p.2 ≠ 0`. -/
lemma dvRA_pos {c Λ : ℝ} {p : ℝ × ℝ} : 0 < dvRA c Λ p := by
  unfold dvRA
  have h0 : 0 ≤ 1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (|Λ| / (c ^ 2 + 2)) *
      |p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2) := by positivity
  linarith

/-- Explicit `HasFDerivAt` for `dvRA c Λ` at any point `p` with `p.1 < 0` and `p.2 < 0`. -/
lemma dvRA_hasFDerivAt (c Λ : ℝ) {p : ℝ × ℝ} (hp1 : p.1 < 0) (hp2 : p.2 < 0) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (dvRA c Λ) L p ∧
      L (1, 0) = -(1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * |Λ| *
        |p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 1)) := by
  let k₀ : ℝ := 1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (|Λ| / (c ^ 2 + 2))
  have hc2 : c ^ 2 + 2 ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => -q.1) (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => -q.2) (-(ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.neg
  have hp1_ne : -p.1 ≠ 0 := by linarith
  have hp2_ne : -p.2 ≠ 0 := by linarith
  have hg1 : HasDerivAt (fun x : ℝ => x ^ (c ^ 2 + 2))
      ((c ^ 2 + 2) * (-p.1) ^ (c ^ 2 + 2 - 1)) (-p.1) :=
    Real.hasDerivAt_rpow_const (Or.inl hp1_ne)
  have hg2 : HasDerivAt (fun x : ℝ => x ^ (-c ^ 2))
      ((-c ^ 2) * (-p.2) ^ (-c ^ 2 - 1)) (-p.2) :=
    Real.hasDerivAt_rpow_const (Or.inl hp2_ne)
  have hpow1 : HasFDerivAt (fun q : ℝ × ℝ => (-q.1) ^ (c ^ 2 + 2))
      (((c ^ 2 + 2) * (-p.1) ^ (c ^ 2 + 2 - 1)) • (-(ContinuousLinearMap.fst ℝ ℝ ℝ))) p := by
    simpa only [Function.comp_def] using hg1.comp_hasFDerivAt p h1
  have hpow2 : HasFDerivAt (fun q : ℝ × ℝ => (-q.2) ^ (-c ^ 2))
      (((-c ^ 2) * (-p.2) ^ (-c ^ 2 - 1)) • (-(ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
    simpa only [Function.comp_def] using hg2.comp_hasFDerivAt p h2
  have hmul := (hpow2.const_mul k₀).mul hpow1
  have hadd := hmul.const_add (1 / 2 : ℝ)
  have hev : (fun q : ℝ × ℝ => 1 / 2 + k₀ * (-q.2) ^ (-c ^ 2) * (-q.1) ^ (c ^ 2 + 2)) =ᶠ[𝓝 p]
      dvRA c Λ := by
    have hO : {q : ℝ × ℝ | q.1 < 0 ∧ q.2 < 0} ∈ 𝓝 p :=
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨hp1, hp2⟩
    filter_upwards [hO] with q hq
    unfold dvRA
    rw [abs_of_neg hq.1, abs_of_neg hq.2]
  refine ⟨_, hadd.congr_of_eventuallyEq hev.symm, ?_⟩
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    add_apply, smul_apply, neg_apply, smul_eq_mul]
  rw [abs_of_neg hp1, abs_of_neg hp2]
  have heq : c ^ 2 + 2 - 1 = c ^ 2 + 1 := by ring
  rw [heq]
  dsimp [k₀]
  field_simp [hc2]
  ring

/-- `partialU` of `q ↦ (Real.sqrt (-q.1 / 2))⁻¹` on `regionII c Λ uIn` (arXiv v1 L.1524). -/
lemma partialU_inv_sqrt_rA {c Λ uIn : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    {p : ℝ × ℝ} (hp : p ∈ regionII c Λ uIn) :
    DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => (Real.sqrt (-q.1 / 2))⁻¹) (regionII c Λ uIn) p ∧
    partialU (regionII c Λ uIn) (fun q : ℝ × ℝ => (Real.sqrt (-q.1 / 2))⁻¹) p =
      (1 / 4) * (-p.1 / 2)⁻¹ * (Real.sqrt (-p.1 / 2))⁻¹ := by
  have hr : 0 < -p.1 / 2 := by linarith [hp.2.1]
  have hlin : HasFDerivAt (fun q : ℝ × ℝ => -q.1 / 2)
      ((2⁻¹ : ℝ) • (-(ContinuousLinearMap.fst ℝ ℝ ℝ))) p := by
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).neg.const_mul (2⁻¹ : ℝ)
    simpa [div_eq_mul_inv, mul_comm] using h1
  have hg_rpow : HasDerivAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * (-p.1 / 2) ^ (-(1 / 2 : ℝ) - 1)) (-p.1 / 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hrpow : HasFDerivAt (fun q : ℝ × ℝ => (-q.1 / 2) ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ) * (-p.1 / 2) ^ (-(1 / 2 : ℝ) - 1)) •
        ((2⁻¹ : ℝ) • (-(ContinuousLinearMap.fst ℝ ℝ ℝ)))) p := by
    simpa only [Function.comp_def] using hg_rpow.comp_hasFDerivAt p hlin
  have hev : (fun q : ℝ × ℝ => (-q.1 / 2) ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 p]
      (fun q : ℝ × ℝ => (Real.sqrt (-q.1 / 2))⁻¹) := by
    have hO : {q : ℝ × ℝ | q.1 < 0} ∈ 𝓝 p :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hp.2.1
    filter_upwards [hO] with q hq
    have hqpos : 0 ≤ -q.1 / 2 := by linarith
    rw [Real.rpow_neg hqpos, Real.sqrt_eq_rpow]
  have hf := (hrpow.congr_of_eventuallyEq hev.symm).hasFDerivWithinAt (s := regionII c Λ uIn)
  have hD := regionII_uniqueDiffOn hc hΛ p hp
  refine ⟨hf.differentiableWithinAt, ?_⟩
  rw [partialU_eq_of_hasFDerivWithinAt hf hD]
  simp only [ContinuousLinearMap.coe_fst', smul_apply, neg_apply, smul_eq_mul]
  have hsplit : (-p.1 / 2) ^ (-(1 / 2 : ℝ) - 1) =
      (-p.1 / 2)⁻¹ * (Real.sqrt (-p.1 / 2))⁻¹ := by
    rw [show -(1 / 2 : ℝ) - 1 = (-1) + (-(1 / 2 : ℝ)) by ring, Real.rpow_add hr,
      Real.rpow_neg_one, Real.rpow_neg hr.le, Real.sqrt_eq_rpow]
  rw [hsplit]
  ring

/-- `partialU` of `q ↦ Real.log (dvRA c Λ q)` on `regionII c Λ uIn` (arXiv v1 L.1525). -/
lemma partialU_log_dvRA {c Λ uIn : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    {p : ℝ × ℝ} (hp : p ∈ regionII c Λ uIn) :
    2 * partialU (regionII c Λ uIn) (fun q : ℝ × ℝ => Real.log (dvRA c Λ q)) p =
      -(|Λ| * (-p.1 / 2) / ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) +
        |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)) := by
  obtain ⟨L, hL, hL10⟩ := dvRA_hasFDerivAt c Λ hp.2.1 hp.2.2.2
  have hpos : 0 < dvRA c Λ p := dvRA_pos
  have hlog : HasFDerivWithinAt (fun q : ℝ × ℝ => Real.log (dvRA c Λ q))
      ((dvRA c Λ p)⁻¹ • L) (regionII c Λ uIn) p :=
    ((Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt p hL).hasFDerivWithinAt
  have hD := regionII_uniqueDiffOn hc hΛ p hp
  rw [partialU_eq_of_hasFDerivWithinAt hlog hD]
  simp only [smul_apply, smul_eq_mul, hL10]
  have hp1_ne : |p.1| ≠ 0 := abs_ne_zero.mpr hp.2.1.ne
  have hp2_ne : |p.2| ≠ 0 := abs_ne_zero.mpr hp.2.2.2.ne
  have hc2 : c ^ 2 + 2 ≠ 0 := by positivity
  have h4a : (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h4b : (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h4mul : (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) = 1 / 4 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4),
      show (2 * c ^ 2 - 1 / 2) + (-2 * c ^ 2 - 1 / 2) = (-1 : ℝ) by ring,
      Real.rpow_neg_one]
    norm_num
  have hpow_u : |p.1| ^ (c ^ 2 + 1) * |p.1| ^ (-c ^ 2) = |p.1| := by
    rw [← Real.rpow_add (abs_pos.mpr hp.2.1.ne), show c ^ 2 + 1 + -c ^ 2 = 1 by ring, Real.rpow_one]
  have hpow_u2 : |p.1| ^ (c ^ 2 + 2) * |p.1| ^ (-c ^ 2) = |p.1| ^ 2 := by
    rw [← Real.rpow_add (abs_pos.mpr hp.2.1.ne), show c ^ 2 + 2 + -c ^ 2 = 2 by ring, Real.rpow_two]
  have hpow_v : |p.2| ^ (-c ^ 2) * |p.2| ^ (c ^ 2) = 1 := by
    rw [← Real.rpow_add (abs_pos.mpr hp.2.2.2.ne), neg_add_cancel, Real.rpow_zero]
  set S : ℝ := (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2)
  have hS : S ≠ 0 := by dsimp [S]; positivity
  have hdenom : 2 * S * dvRA c Λ p = S + |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2 := by
    unfold dvRA
    calc
      2 * S * (1 / 2 + 1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (|Λ| / (c ^ 2 + 2)) *
          |p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2))
        = S + ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2)) *
            (|p.2| ^ (-c ^ 2) * |p.2| ^ (c ^ 2)) * (|p.1| ^ (c ^ 2 + 2) * |p.1| ^ (-c ^ 2)) *
            (|Λ| / (c ^ 2 + 2)) := by dsimp [S]; ring
      _ = S + (1 / 4) * 1 * |p.1| ^ 2 * (|Λ| / (c ^ 2 + 2)) := by rw [h4mul, hpow_v, hpow_u2]
      _ = S + |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2 := by field_simp [hc2]
  have hnum : 4 * S * (-(1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * |Λ| *
      |p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 1))) = -(|Λ| * (-p.1 / 2)) := by
    calc
      4 * S * (-(1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * |Λ| *
          |p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 1)))
        = -(2 * ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2)) *
            (|p.2| ^ (-c ^ 2) * |p.2| ^ (c ^ 2)) * (|p.1| ^ (c ^ 2 + 1) * |p.1| ^ (-c ^ 2)) * |Λ|) := by
          dsimp [S]; ring
      _ = -(2 * (1 / 4) * 1 * |p.1| * |Λ|) := by rw [h4mul, hpow_v, hpow_u]
      _ = -(|Λ| * (-p.1 / 2)) := by
          rw [abs_of_neg hp.2.1]; ring
  have hBpos : 0 < S + |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2 := by
    have : 0 < S := by dsimp [S]; positivity
    have : 0 ≤ |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2 := by positivity
    linarith
  calc
    2 * ((dvRA c Λ p)⁻¹ * -(1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * |Λ| *
        |p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 1)))
      = (4 * S * -(1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * |Λ| *
          |p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 1))) / (2 * S * dvRA c Λ p) := by
        field_simp [hpos.ne', hS]; norm_num; ring
    _ = -(|Λ| * (-p.1 / 2) / (S + |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)) := by
        rw [hnum, hdenom, neg_div]

/-- Graph node `P:dv-phi-a-leading-asymptotic#Fa-cancellation` (arXiv v1 L.1524–1525):
first displayed identity
`2 ∂_u ∂_v φ_a + r_a⁻¹ (∂_u r)_a (∂_v φ)_a = (∂_v φ)_a (|Λ| γ_a r_a + 2 ∂_u log (∂_v r)_a)`. -/
theorem dvPhiALeadingAsymptotic_faCancellation_identity
    {c Λ uIn : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    {θC : ℝ → ℝ} {φa : ℝ × ℝ → ℝ}
    (hθ_sm : ContDiffOn ℝ 1 (thetaA c Λ θC) (regionII c Λ uIn))
    (hθ_tr : ∀ q ∈ regionII c Λ uIn,
      partialU (regionII c Λ uIn) (thetaA c Λ θC) q =
        -(Λ / 2) * (-q.1 / 2) * gammaA c Λ q * thetaA c Λ θC q)
    (hdv_eq : ∀ q ∈ regionII c Λ uIn,
      partialV (regionII c Λ uIn) φa q =
        thetaA c Λ θC q * dvRA c Λ q / Real.sqrt (-q.1 / 2))
    {p : ℝ × ℝ} (hp : p ∈ regionII c Λ uIn) :
    2 * partialU (regionII c Λ uIn) (partialV (regionII c Λ uIn) φa) p +
        (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV (regionII c Λ uIn) φa p =
      partialV (regionII c Λ uIn) φa p *
        (|Λ| * gammaA c Λ p * (-p.1 / 2) +
          2 * partialU (regionII c Λ uIn) (fun q => Real.log (dvRA c Λ q)) p) := by
  let R := regionII c Λ uIn
  have hD := regionII_uniqueDiffOn hc hΛ p hp
  let f₁ := thetaA c Λ θC
  let f₂ := dvRA c Λ
  let f₃ : ℝ × ℝ → ℝ := fun q => (Real.sqrt (-q.1 / 2))⁻¹
  have hcongr : EqOn (partialV R φa) (fun q => f₁ q * (f₂ q * f₃ q)) R := by
    intro q hq
    rw [hdv_eq q hq, div_eq_mul_inv]
    dsimp [f₁, f₂, f₃]
    ring
  rw [partialU_congr hcongr hp]
  have hf₁ : DifferentiableWithinAt ℝ f₁ R p :=
    (hθ_sm.differentiableOn (by norm_num)) p hp
  obtain ⟨L₂, hL₂, hL₂_val⟩ := dvRA_hasFDerivAt c Λ hp.2.1 hp.2.2.2
  have hf₂ : DifferentiableWithinAt ℝ f₂ R p :=
    hL₂.hasFDerivWithinAt.differentiableWithinAt
  obtain ⟨hf₃, hf₃_val⟩ := partialU_inv_sqrt_rA hc hΛ hp
  have hmul23 : DifferentiableWithinAt ℝ (fun q => f₂ q * f₃ q) R p := hf₂.mul hf₃
  rw [partialU_mul hD hf₁ hmul23, partialU_mul hD hf₂ hf₃]
  have hθp : partialU R f₁ p = |Λ| / 2 * (-p.1 / 2) * gammaA c Λ p * f₁ p := by
    rw [hθ_tr p hp, abs_of_neg hΛ]
    ring
  have hlog : partialU R (fun q => Real.log (dvRA c Λ q)) p =
      partialU R f₂ p / f₂ p := by
    have hpos : 0 < dvRA c Λ p := dvRA_pos
    have hL : HasFDerivWithinAt (fun q => Real.log (dvRA c Λ q))
        ((dvRA c Λ p)⁻¹ • L₂) R p :=
      ((Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt p hL₂).hasFDerivWithinAt
    rw [partialU_eq_of_hasFDerivWithinAt hL hD, partialU_eq_of_hasFDerivWithinAt hL₂.hasFDerivWithinAt hD]
    simp only [smul_apply, smul_eq_mul]
    dsimp [f₂]
    ring
  rw [hθp, hf₃_val, hdv_eq p hp, hlog]
  have hf₂_ne : f₂ p ≠ 0 := (dvRA_pos (c := c) (Λ := Λ) (p := p)).ne'
  dsimp [f₁, f₂, f₃] at hf₂_ne ⊢
  rw [div_eq_mul_inv]
  field_simp [hf₂_ne]
  ring

/-- Graph node `P:dv-phi-a-leading-asymptotic#Fa-cancellation` (arXiv v1 L.1522–1526):
full cancellation chain and `≲ |u|^{1-α} |(∂_v φ)_a|` bound on `ℛ^II`, proved from the landed
`#approx-gamma-a-estimate` (`Rii153.approxGammaAEstimate`) and `#dvr-a-definition`, conditional on
the `θ_a`/`∂_v φ_a` properties from `#scalar-field-approximation-definition`. -/
theorem dvPhiALeadingAsymptotic_faCancellation_of_inputs
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (c : ℝ) (hc : c ≠ 0) (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ θC : ℝ → ℝ, ∀ φa : ℝ × ℝ → ℝ,
        let R := regionII c Λ uIn
        ContDiffOn ℝ 1 (thetaA c Λ θC) R →
        (∀ q ∈ R, partialU R (thetaA c Λ θC) q =
          -(Λ / 2) * (-q.1 / 2) * gammaA c Λ q * thetaA c Λ θC q) →
        (∀ q ∈ R, partialV R φa q =
          thetaA c Λ θC q * dvRA c Λ q / Real.sqrt (-q.1 / 2)) →
        ∀ p ∈ R,
          (2 * partialU R (partialV R φa) p +
              (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p =
            partialV R φa p *
              (|Λ| * gammaA c Λ p * (-p.1 / 2) +
                2 * partialU R (fun q => Real.log (dvRA c Λ q)) p)) ∧
          (∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
            2 * partialU R (partialV R φa) p +
                (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p =
              |Λ| * gammaA c Λ p * (-p.1 / 2) * partialV R φa p * e) ∧
          |2 * partialU R (partialV R φa) p +
              (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p| ≤
            C * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hc1 : c ^ 2 < 1 := by rw [hcn]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  obtain ⟨U₀, hU₀, C₀, hC₀, hgam⟩ := Rii153.approxGammaAEstimate n hn |Λ| hL
  have hβ : 0 < 2 - alphaC c := by
    unfold alphaC
    nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < c ^ 2 + 2 by positivity)]
  let U₁ := (1 / (2 * C₀)) ^ (1 / (2 - alphaC c))
  have hU₁ : 0 < U₁ := Real.rpow_pos_of_pos (by positivity) _
  let U := min U₀ U₁
  let C := max (2 * C₀) (6 * C₀)
  have hU : 0 < U := lt_min hU₀ hU₁
  have hC : 0 < C := lt_max_iff.mpr (Or.inl (by positivity))
  refine ⟨U, hU, C, hC, ?_⟩
  intro uIn huIn θC φa R hθ_sm hθ_tr hdv_eq p hp
  have hid := dvPhiALeadingAsymptotic_faCancellation_identity hc hΛ hθ_sm hθ_tr hdv_eq hp
  refine ⟨hid, ?_, ?_⟩
  · have hpU : |p.1| ≤ U := by rw [abs_of_neg hp.2.1]; linarith [hp.1, huIn.1]
    have hpU₀ : -U₀ ≤ p.1 := by
      have h1 : |p.1| ≤ U₀ := hpU.trans (min_le_left _ _)
      linarith [(abs_le.mp h1).1]
    have hmem : p.1 ≤ RiiX2.curveU |Λ| (c ^ 2) p.2 :=
      ((CompRem183.mem_regionII_iff hΛ hc0 hp.2.2.2).1 hp).2
    obtain ⟨e₀, he₀, hgam_eq⟩ := hgam c hcn p.1 p.2 hpU₀ hp.2.2.2 hmem
    have hgam_rii : gammaA c Λ p = Rii153.gammaA |Λ| (c ^ 2) p := by
      simpa using Mixed204.gammaA_eq_rii hΛ.ne hc0 hp.2.2.2
    have hα_eq : RiiX2.regionAlpha (c ^ 2) = alphaC c := rfl
    rw [hα_eq] at he₀
    rw [← hgam_rii] at hgam_eq
    set B : ℝ := (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) +
      |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2
    have hBpos : 0 < B := by
      dsimp [B]
      have h1 : 0 < (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) :=
        mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.2.2.ne) _))
          (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)
      have h2 : 0 ≤ |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2 := by positivity
      linarith
    have hgam_pos : 0 < gammaA c Λ p := by
      rw [hgam_rii]
      exact Rii153.riiGa_pos hL hc0 hp.2.2.2 hmem
    have he₀_small : |e₀| ≤ 1 / 2 := by
      have h1 : |p.1| ^ (2 - alphaC c) ≤ U₁ ^ (2 - alphaC c) :=
        Real.rpow_le_rpow (abs_nonneg _) (hpU.trans (min_le_right _ _)) hβ.le
      have h2 : U₁ ^ (2 - alphaC c) = 1 / (2 * C₀) := by
        dsimp [U₁]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
      calc
        |e₀| ≤ C₀ * |p.1| ^ (2 - alphaC c) := he₀
        _ ≤ C₀ * (1 / (2 * C₀)) := mul_le_mul_of_nonneg_left (h1.trans_eq h2) hC₀.le
        _ = 1 / 2 := by field_simp [hC₀.ne']
    have h1e₀ : 1 / 2 ≤ 1 + e₀ := by linarith [(abs_le.mp he₀_small).1]
    have hlog := partialU_log_dvRA hc hΛ hp
    have hsum : |Λ| * gammaA c Λ p * (-p.1 / 2) +
        2 * partialU R (fun q => Real.log (dvRA c Λ q)) p =
        |Λ| * gammaA c Λ p * (-p.1 / 2) * (e₀ / (1 + e₀)) := by
      rw [hlog]
      change |Λ| * gammaA c Λ p * (-p.1 / 2) + -(|Λ| * (-p.1 / 2) / B) =
        |Λ| * gammaA c Λ p * (-p.1 / 2) * (e₀ / (1 + e₀))
      have hB_inv : B⁻¹ = gammaA c Λ p / (1 + e₀) := by
        rw [hgam_eq]
        field_simp [hBpos.ne', (by linarith : 1 + e₀ ≠ 0)]
      rw [div_eq_mul_inv (|Λ| * (-p.1 / 2)) B, hB_inv]
      field_simp [(by linarith : 1 + e₀ ≠ 0)]
      ring
    refine ⟨e₀ / (1 + e₀), ?_, ?_⟩
    · rw [abs_div, abs_of_pos (by linarith : 0 < 1 + e₀)]
      have hdiv : |e₀| / (1 + e₀) ≤ 2 * |e₀| := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [abs_nonneg e₀]
      calc
        |e₀| / (1 + e₀) ≤ 2 * |e₀| := hdiv
        _ ≤ 2 * (C₀ * |p.1| ^ (2 - alphaC c)) := by gcongr
        _ = (2 * C₀) * |p.1| ^ (2 - alphaC c) := by ring
        _ ≤ C * |p.1| ^ (2 - alphaC c) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · rw [hid, hsum]
      ring
  · have hpU : |p.1| ≤ U := by rw [abs_of_neg hp.2.1]; linarith [hp.1, huIn.1]
    have hpU₀ : -U₀ ≤ p.1 := by
      have h1 : |p.1| ≤ U₀ := hpU.trans (min_le_left _ _)
      linarith [(abs_le.mp h1).1]
    have hmem : p.1 ≤ RiiX2.curveU |Λ| (c ^ 2) p.2 :=
      ((CompRem183.mem_regionII_iff hΛ hc0 hp.2.2.2).1 hp).2
    obtain ⟨e₀, he₀, hgam_eq⟩ := hgam c hcn p.1 p.2 hpU₀ hp.2.2.2 hmem
    have hgam_rii : gammaA c Λ p = Rii153.gammaA |Λ| (c ^ 2) p := by
      simpa using Mixed204.gammaA_eq_rii hΛ.ne hc0 hp.2.2.2
    have hα_eq : RiiX2.regionAlpha (c ^ 2) = alphaC c := rfl
    rw [hα_eq] at he₀
    rw [← hgam_rii] at hgam_eq
    set B : ℝ := (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) +
      |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2
    have hBpos : 0 < B := by
      dsimp [B]
      have h1 : 0 < (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) :=
        mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.2.2.ne) _))
          (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)
      have h2 : 0 ≤ |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2 := by positivity
      linarith
    have hlog := partialU_log_dvRA hc hΛ hp
    have hdiff : |Λ| * gammaA c Λ p * (-p.1 / 2) +
        2 * partialU R (fun q => Real.log (dvRA c Λ q)) p =
        |Λ| * (-p.1 / 2) * B⁻¹ * e₀ := by
      rw [hlog]
      change |Λ| * gammaA c Λ p * (-p.1 / 2) + -(|Λ| * (-p.1 / 2) / B) =
        |Λ| * (-p.1 / 2) * B⁻¹ * e₀
      rw [hgam_eq]
      ring
    have hB_lo : |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2 ≤ B := by
      have : 0 ≤ (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) := by
        positivity
      dsimp [B]
      linarith
    have huabs : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
    have hupos : 0 < -p.1 / 2 := by linarith [hp.2.1]
    have hBinv_le : |Λ| * (-p.1 / 2) * B⁻¹ ≤ 2 * (c ^ 2 + 2) * |p.1|⁻¹ := by
      have hterm : 0 < |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2 := by positivity
      have hinv : B⁻¹ ≤ (|Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ :=
        inv_anti₀ hterm hB_lo
      have h1 : |Λ| * (-p.1 / 2) * B⁻¹ ≤
          |Λ| * (-p.1 / 2) * (|Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      have h2 : |Λ| * (-p.1 / 2) * (|Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ =
          2 * (c ^ 2 + 2) * |p.1|⁻¹ := by
        rw [show -p.1 = |p.1| by rw [abs_of_neg hp.2.1]]
        field_simp [hL.ne', huabs.ne']
        ring
      exact h1.trans_eq h2
    have h6 : 2 * (c ^ 2 + 2) ≤ 6 := by linarith
    have hpow : |p.1|⁻¹ * |p.1| ^ (2 - alphaC c) = |p.1| ^ (1 - alphaC c) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add huabs]
      congr 1
      ring
    rw [hid, hdiff, abs_mul]
    have hnonneg : 0 ≤ |Λ| * (-p.1 / 2) * B⁻¹ := by positivity
    calc
      |partialV R φa p| * |(|Λ| * (-p.1 / 2) * B⁻¹ * e₀)|
        = (|Λ| * (-p.1 / 2) * B⁻¹) * |e₀| * |partialV R φa p| := by
          rw [abs_mul, abs_of_nonneg hnonneg]; ring
      _ ≤ (2 * (c ^ 2 + 2) * |p.1|⁻¹) * (C₀ * |p.1| ^ (2 - alphaC c)) * |partialV R φa p| := by
          gcongr
      _ ≤ (6 * |p.1|⁻¹) * (C₀ * |p.1| ^ (2 - alphaC c)) * |partialV R φa p| := by
          gcongr
      _ = (6 * C₀) * ((|p.1|⁻¹ * |p.1| ^ (2 - alphaC c)) * |partialV R φa p|) := by ring
      _ = (6 * C₀) * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) := by rw [hpow]
      _ ≤ C * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Graph node `P:dv-phi-a-leading-asymptotic#Fa-cancellation` (arXiv v1 L.1522–1526):
`gammaA` depends on `c` only through `c²`. -/
private lemma gammaA_square_parameter {c d Λ : ℝ} (hcd : c ^ 2 = d ^ 2) :
    gammaA c Λ = gammaA d Λ := by
  have hα : alphaC c = alphaC d := by simp only [alphaC, hcd]
  have hz : zC c = zC d := by simp only [zC, hcd]
  have hu : uCurve c Λ = uCurve d Λ := by funext v; simp only [uCurve, hcd, hα, hz]
  funext p
  simp only [gammaA, hcd, hα, hu]

/-- Graph node `P:dv-phi-a-leading-asymptotic#Fa-cancellation` (arXiv v1 L.1522–1526):
full cancellation chain and `≲ |u|^{1-α} |(∂_v φ)_a|` bound on `ℛ^II` in supplied-trace form
for arbitrary `C¹` curve traces `θC, φC` and both signs allowed by `c² = (2n - 1)/(2n)`,
discharging the `θ_a`/`∂_v φ_a` properties from `Rii295.ScalarApprox` and `Phia285.ParameterSign`. -/
theorem dvPhiALeadingAsymptotic_faCancellation
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ θC φC : ℝ → ℝ,
        ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0) →
        ContDiffOn ℝ 1 φC (Ico uIn 0) →
        let R := regionII c Λ uIn
        let φa := phiA c Λ θC φC
        ∀ p ∈ R,
          (2 * partialU R (partialV R φa) p +
              (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p =
            partialV R φa p *
              (|Λ| * gammaA c Λ p * (-p.1 / 2) +
                2 * partialU R (fun q => Real.log (dvRA c Λ q)) p)) ∧
          (∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
            2 * partialU R (partialV R φa) p +
                (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p =
              |Λ| * gammaA c Λ p * (-p.1 / 2) * partialV R φa p * e) ∧
          |2 * partialU R (partialV R φa) p +
              (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p| ≤
            C * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith only [hnR]) (by positivity)
  let c₀ := Real.sqrt q
  have hc₀ : 0 < c₀ := Real.sqrt_pos.2 hq
  have hcn₀ : c₀ ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq.le
  obtain ⟨U, hU, C, hC, H⟩ :=
    dvPhiALeadingAsymptotic_faCancellation_of_inputs n hn Λ hΛ c₀ hc₀.ne' hcn₀
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hcn uIn huIn θC φC hθ hφ
  have hcd : c₀ ^ 2 = c ^ 2 := by rw [hcn₀, hcn]
  have hα : alphaC c = alphaC c₀ := by simp only [alphaC, hcd]
  obtain ⟨hv, hR, hφa, hθa, hra⟩ :=
    Phia285.approximation_square_parameter (c := c₀) (d := c) (Λ := Λ) (uIn := uIn) hcd θC φC
  have hγ := gammaA_square_parameter (Λ := Λ) hcd
  have hθ' : ContDiffOn ℝ 1 θC (Ico (vCurve c₀ Λ uIn) 0) := by rwa [hv]
  obtain ⟨hθ_sm, _, hθ_tr⟩ := Rii295.thetaA_contDiffOn_and_transport hn hc₀ hcn₀ hΛ θC hθ'
  obtain ⟨_, hdv_eq⟩ := Rii295.phiA_contDiffOn_and_partialV hn hc₀ hcn₀ hΛ huIn.2 θC φC hθ' hφ
  have Hinst := H uIn huIn θC (phiA c₀ Λ θC φC) hθ_sm hθ_tr (fun p hp => hdv_eq p hp)
  dsimp only
  intro p hp
  have hp' : p ∈ regionII c₀ Λ uIn := by rwa [hR]
  simpa only [hR, hφa, hγ, hα, hra] using Hinst p hp'

/-- Compatibility alias for `Duphia302` and `Faest305` consumers. -/
theorem dvPhiALeadingAsymptotic_faCancellation_of_traces
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ θC φC : ℝ → ℝ,
        ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0) →
        ContDiffOn ℝ 1 φC (Ico uIn 0) →
        let R := regionII c Λ uIn
        let φa := phiA c Λ θC φC
        ∀ p ∈ R,
          (2 * partialU R (partialV R φa) p +
              (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p =
            partialV R φa p *
              (|Λ| * gammaA c Λ p * (-p.1 / 2) +
                2 * partialU R (fun q => Real.log (dvRA c Λ q)) p)) ∧
          (∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
            2 * partialU R (partialV R φa) p +
                (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p =
              |Λ| * gammaA c Λ p * (-p.1 / 2) * partialV R φa p * e) ∧
          |2 * partialU R (partialV R φa) p +
              (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p| ≤
            C * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) :=
  dvPhiALeadingAsymptotic_faCancellation n hn Λ hΛ

end CriticalCollapse.Phias301
