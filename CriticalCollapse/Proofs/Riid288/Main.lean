module

public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section3.ZC
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section3.GarfinklePhi
public import CriticalCollapse.Section3.GarfinkleR
public import CriticalCollapse.Section3.GarfinkleGamma
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.CurveC
public import CriticalCollapse.Section4.HasCurveCData
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.GarfExact.Exact
public import CriticalCollapse.Proofs.GarfProv.Bridge
public import CriticalCollapse.Proofs.LocexRi184.Scaling
public import CriticalCollapse.Proofs.Ri211.Region
public import CriticalCollapse.Proofs.Riabc272.Threshold
public import CriticalCollapse.Proofs.Riabc272.Root
public import CriticalCollapse.Proofs.Riasm275.Regularity
public import CriticalCollapse.Proofs.Ria279.Region
public import CriticalCollapse.Proofs.Ria279.ScalarFirst

@[expose] public section

namespace CriticalCollapse.Riid288

open Set DoubleNull GarfExact

/-- Graph node P:main-proposition-region-ii#data-on-curve-C (arXiv v1 L.1360, DEPGRAPH L.3889):
the matching-curve constant `K = 4^z |Λ|^{1/c²}` is positive for `Λ < 0`. -/
noncomputable def curveK (c Λ : ℝ) : ℝ :=
  (4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2)

lemma curveK_pos (c : ℝ) {Λ : ℝ} (hΛ : Λ < 0) : 0 < curveK c Λ := by
  unfold curveK
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)

/-- Graph node P:main-proposition-region-ii#data-on-curve-C (arXiv v1 L.1360):
exponent identity `1 + α / c² = c² + 2` for `α = c²(c² + 1)` and `c² > 0`. -/
lemma one_add_alphaC_div_sq {c : ℝ} (hc : 0 < c ^ 2) :
    1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
  rw [alphaC, mul_div_cancel_left₀ _ hc.ne']
  ring

/-- Graph node P:main-proposition-region-ii#data-on-curve-C (arXiv v1 L.1360):
rewriting `vCurve` in terms of `curveK c Λ` and `c² + 2`. -/
lemma vCurve_eq {c Λ : ℝ} (hc : 0 < c ^ 2) (u : ℝ) :
    vCurve c Λ u = -(curveK c Λ * |u| ^ (c ^ 2 + 2)) := by
  unfold vCurve curveK
  rw [one_add_alphaC_div_sq hc]

/-- Graph node P:main-proposition-region-ii#data-on-curve-C (arXiv v1 L.1361–1362):
rewriting `uCurve` as `-K^{-1/(c²+2)} |v|^{1/(c²+2)}`. -/
lemma uCurve_eq {c Λ : ℝ} (hc : 0 < c ^ 2) (hΛ : Λ < 0) (v : ℝ) :
    uCurve c Λ v = -((curveK c Λ) ^ (-(1 / (c ^ 2 + 2))) * |v| ^ (1 / (c ^ 2 + 2))) := by
  have hcn : c ≠ 0 := by intro h; simp [h] at hc
  have hc2 : 0 < c ^ 2 + 2 := by positivity
  have hca : c ^ 2 + alphaC c = c ^ 2 * (c ^ 2 + 2) := by unfold alphaC; ring
  have h1 : c ^ 2 / (c ^ 2 + alphaC c) = 1 / (c ^ 2 + 2) := by
    rw [hca]
    field_simp [hcn]
  have h2 : -(c ^ 2 * zC c) / (c ^ 2 + alphaC c) = zC c * (-(1 / (c ^ 2 + 2))) := by
    rw [hca]
    field_simp [hcn]
  have h3 : -1 / (c ^ 2 + alphaC c) = (1 / c ^ 2) * (-(1 / (c ^ 2 + 2))) := by
    rw [hca]
    field_simp [hcn]
  have h4pos : 0 < (4 : ℝ) ^ zC c := Real.rpow_pos_of_pos (by norm_num) _
  have hΛpos : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : (curveK c Λ) ^ (-(1 / (c ^ 2 + 2))) =
      (4 : ℝ) ^ (-(c ^ 2 * zC c) / (c ^ 2 + alphaC c)) *
        |Λ| ^ (-1 / (c ^ 2 + alphaC c)) := by
    unfold curveK
    rw [Real.mul_rpow h4pos.le (by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
      ← Real.rpow_mul hΛpos.le, h2, h3]
  unfold uCurve
  rw [h1, hK]

/-- Graph node P:main-proposition-region-ii#data-on-curve-C (arXiv v1 L.1360–1362):
`uCurve` is left-inverse to `vCurve` for `u < 0`. -/
lemma uCurve_vCurve {c Λ : ℝ} (hc : 0 < c ^ 2) (hΛ : Λ < 0) {u : ℝ} (hu : u < 0) :
    uCurve c Λ (vCurve c Λ u) = u := by
  have hK := curveK_pos c hΛ
  have hc2 : 0 < c ^ 2 + 2 := by positivity
  have habs : |vCurve c Λ u| = curveK c Λ * |u| ^ (c ^ 2 + 2) := by
    rw [vCurve_eq hc, abs_neg, abs_of_nonneg (by positivity)]
  rw [uCurve_eq hc hΛ, habs, Real.mul_rpow hK.le (by positivity),
    ← Real.rpow_mul (abs_nonneg u),
    mul_one_div_cancel hc2.ne', Real.rpow_one,
    ← mul_assoc, ← Real.rpow_add hK, neg_add_cancel, Real.rpow_zero, one_mul,
    abs_of_neg hu, neg_neg]

/-- Graph node P:main-proposition-region-ii#data-on-curve-C (arXiv v1 L.1360–1362):
`vCurve` is left-inverse to `uCurve` for `v < 0`. -/
lemma vCurve_uCurve {c Λ : ℝ} (hc : 0 < c ^ 2) (hΛ : Λ < 0) {v : ℝ} (hv : v < 0) :
    vCurve c Λ (uCurve c Λ v) = v := by
  have hK := curveK_pos c hΛ
  have hc2 : 0 < c ^ 2 + 2 := by positivity
  have habs : |uCurve c Λ v| = (curveK c Λ) ^ (-(1 / (c ^ 2 + 2))) * |v| ^ (1 / (c ^ 2 + 2)) := by
    rw [uCurve_eq hc hΛ, abs_neg, abs_of_nonneg (by positivity)]
  rw [vCurve_eq hc, habs, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hK.le, ← Real.rpow_mul (abs_nonneg v),
    one_div_mul_cancel hc2.ne', Real.rpow_one,
    show -(1 / (c ^ 2 + 2)) * (c ^ 2 + 2) = -1 by field_simp [hc2.ne'],
    ← mul_assoc, Real.rpow_neg_one, mul_inv_cancel₀ hK.ne', one_mul,
    abs_of_neg hv, neg_neg]

/-- Graph node P:main-proposition-region-ii#data-on-curve-C (arXiv v1 L.1360):
membership in `curveC` in terms of `vCurve`. -/
lemma mem_curveC_iff_vCurve {c Λ uIn : ℝ} {p : ℝ × ℝ} :
    p ∈ curveC c Λ uIn ↔ p.1 ∈ Ico uIn 0 ∧ p.2 = vCurve c Λ p.1 := by
  simp only [curveC, mem_ofPred_eq, mem_Ico, vCurve]
  tauto

/-- Graph node P:main-proposition-region-ii#data-on-curve-C (arXiv v1 L.1360–1362):
membership in `curveC` in terms of `uCurve`. -/
lemma mem_curveC_iff_uCurve {c Λ uIn : ℝ} (hc : 0 < c ^ 2) (hΛ : Λ < 0) (huIn : uIn < 0)
    {p : ℝ × ℝ} :
    p ∈ curveC c Λ uIn ↔ p.2 ∈ Ico (vCurve c Λ uIn) 0 ∧ p.1 = uCurve c Λ p.2 := by
  have hK := curveK_pos c hΛ
  have hc2 : 0 < c ^ 2 + 2 := by positivity
  rw [mem_curveC_iff_vCurve]
  constructor
  · rintro ⟨⟨hu1, hu0⟩, hv⟩
    have hv0 : p.2 < 0 := by
      rw [hv, vCurve_eq hc]
      exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu0.ne) _))
    have hvu : vCurve c Λ uIn ≤ p.2 := by
      rw [hv, vCurve_eq hc, vCurve_eq hc]
      have habs : |p.1| ≤ |uIn| := by rw [abs_of_neg hu0, abs_of_neg huIn]; linarith
      have hr : |p.1| ^ (c ^ 2 + 2) ≤ |uIn| ^ (c ^ 2 + 2) :=
        Real.rpow_le_rpow (abs_nonneg _) habs hc2.le
      nlinarith [mul_le_mul_of_nonneg_left hr hK.le]
    refine ⟨⟨hvu, hv0⟩, ?_⟩
    rw [hv, uCurve_vCurve hc hΛ hu0]
  · rintro ⟨⟨hvu, hv0⟩, hu⟩
    have hu0 : p.1 < 0 := by
      rw [hu, uCurve_eq hc hΛ]
      exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hK _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hv0.ne) _))
    have hu1 : uIn ≤ p.1 := by
      have habs : |p.2| ≤ |vCurve c Λ uIn| := by
        rw [abs_of_neg hv0, abs_of_neg]
        · linarith
        · rw [vCurve_eq hc]
          exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huIn.ne) _))
      have huabs : |p.1| ≤ |uIn| := by
        rw [hu, uCurve_eq hc hΛ, ← uCurve_vCurve hc hΛ huIn, uCurve_eq hc hΛ]
        simp only [abs_neg, abs_of_nonneg (by positivity :
          0 ≤ (curveK c Λ) ^ (-(1 / (c ^ 2 + 2))) * |p.2| ^ (1 / (c ^ 2 + 2))),
          abs_of_nonneg (by positivity :
          0 ≤ (curveK c Λ) ^ (-(1 / (c ^ 2 + 2))) * |vCurve c Λ uIn| ^ (1 / (c ^ 2 + 2)))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) habs (by positivity)) (by positivity)
      rw [abs_of_neg hu0, abs_of_neg huIn] at huabs
      linarith
    refine ⟨⟨hu1, hu0⟩, ?_⟩
    rw [hu, vCurve_uCurve hc hΛ hv0]

/-- Graph node P:main-proposition-region-ii#data-on-curve-C (arXiv v1 L.1371–1372):
exponent identities and margins for `3/4 ≤ c² < 1`. -/
lemma curveC_exponents {c : ℝ} (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1) :
    let α := alphaC c
    let δ := 1 + α / (2 * c ^ 2) - α
    0 < α ∧
    0 < 2 - α ∧
    2 - α < 2 ∧
    3 / 16 ≤ α / (2 * c ^ 2) - (2 - α) ∧
    2 - α ≤ (c ^ 2 + 1) / 2 ∧
    δ ≤ c ^ 2 ∧
    1 - α ≤ δ ∧
    δ = (1 - c ^ 2) * (3 + 2 * c ^ 2) / 2 ∧
    0 < δ ∧
    2 - α + α / (2 * c ^ 2) = 1 + δ := by
  have hc0 : 0 < c ^ 2 := by linarith
  have hcn : c ≠ 0 := by intro h; simp [h] at hc0
  have hα : 0 < alphaC c := by unfold alphaC; positivity
  have h2α : 0 < 2 - alphaC c := by
    unfold alphaC
    nlinarith [mul_pos (show 0 < 1 - c ^ 2 by linarith) (show 0 < c ^ 2 + 2 by positivity)]
  have hdiv : alphaC c / (2 * c ^ 2) = (c ^ 2 + 1) / 2 := by
    unfold alphaC
    field_simp [hcn]
  have hmargin : 3 / 16 ≤ alphaC c / (2 * c ^ 2) - (2 - alphaC c) := by
    rw [hdiv]
    unfold alphaC
    nlinarith [sq_nonneg (c ^ 2 - 3 / 4)]
  have hδ : 1 + alphaC c / (2 * c ^ 2) - alphaC c = (1 - c ^ 2) * (3 + 2 * c ^ 2) / 2 := by
    rw [hdiv]
    unfold alphaC
    ring
  have hδpos : 0 < 1 + alphaC c / (2 * c ^ 2) - alphaC c := by
    rw [hδ]
    exact div_pos (mul_pos (by linarith) (by positivity)) (by norm_num)
  refine ⟨hα, h2α, by linarith, hmargin, ?_, ?_, ?_, hδ, hδpos, by ring⟩
  · rw [← hdiv]; linarith
  · rw [hdiv]; unfold alphaC; linarith
  · have : 0 < alphaC c / (2 * c ^ 2) := by positivity
    linarith

/-- Graph node P:main-proposition-region-ii#data-on-curve-C:
for `uIn ∈ Ico (-bootstrapThreshold Λ (c²) K) 0` and `p ∈ curveC c Λ uIn`, we have
`|p.1| ≤ 1`, `K * |p.1|^(c² + 1) ≤ 1/2`, `|p.2| ≤ |p.1|/2`, `p ∈ regionI c Λ uIn`,
and `p ∈ GarfExact.D0`. -/
lemma curveC_mem_regionI {c Λ uIn : ℝ} (hΛ : Λ < 0) (hc1 : 3 / 4 ≤ c ^ 2)
    (hc2 : c ^ 2 < 1) (huIn : uIn ∈ Ico (-Riabc272.bootstrapThreshold Λ (c ^ 2) (curveK c Λ)) 0)
    {p : ℝ × ℝ} (hp : p ∈ curveC c Λ uIn) :
    |p.1| ≤ 1 ∧
    curveK c Λ * |p.1| ^ (c ^ 2 + 1) ≤ 1 / 2 ∧
    |p.2| = curveK c Λ * |p.1| ^ (c ^ 2 + 2) ∧
    |p.2| ≤ |p.1| / 2 ∧
    p.1 < p.2 ∧
    p.2 < 0 ∧
    p ∈ regionI c Λ uIn ∧
    p ∈ GarfExact.D0 := by
  have hc0 : 0 < c ^ 2 := by linarith
  have hK := curveK_pos c hΛ
  have hcut : |uIn| ≤ Riabc272.bootstrapThreshold Λ (c ^ 2) (curveK c Λ) := by
    rw [abs_of_neg huIn.2]
    linarith [huIn.1]
  have hcond := (Riabc272.riaBc_threshold_conditions hΛ hc1 hc2 hK (abs_nonneg uIn) hcut).1
  rw [mem_curveC_iff_vCurve] at hp
  rcases hp with ⟨⟨hu1, hu0⟩, hv⟩
  have hpu : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hu0, abs_of_neg huIn.2]
    linarith
  have hp1 : |p.1| ≤ 1 := hpu.trans (hcond.trans (min_le_left _ _))
  have hpK : |p.1| ≤ (1 / 2 : ℝ) * (curveK c Λ) ^ (-1 / (c ^ 2 + 1)) :=
    hpu.trans (hcond.trans (min_le_right _ _))
  have hc1p : 0 < c ^ 2 + 1 := by positivity
  have hpow := Real.rpow_le_rpow (abs_nonneg p.1) hpK hc1p.le
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hK.le,
    show -1 / (c ^ 2 + 1) * (c ^ 2 + 1) = -1 by field_simp [hc1p.ne'],
    Real.rpow_neg_one] at hpow
  have hhalf : (1 / 2 : ℝ) ^ (c ^ 2 + 1) ≤ 1 / 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by norm_num)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ c ^ 2 + 1)
  have hKY : curveK c Λ * |p.1| ^ (c ^ 2 + 1) ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_right hhalf (by positivity))) hK.le
    have hcan : curveK c Λ * (1 / 2 * (curveK c Λ)⁻¹) = 1 / 2 := by
      rw [← mul_assoc, mul_comm (curveK c Λ) (1 / 2), mul_assoc, mul_inv_cancel₀ hK.ne', mul_one]
    exact hm.trans_eq hcan
  have hYeq : |p.2| = curveK c Λ * |p.1| ^ (c ^ 2 + 2) := by
    rw [hv, vCurve_eq hc0, abs_neg, abs_of_nonneg (by positivity)]
  have hYhalf : |p.2| ≤ |p.1| / 2 := by
    have hUpos : 0 < |p.1| := abs_pos.mpr hu0.ne
    have he : curveK c Λ * |p.1| ^ (c ^ 2 + 2) = (curveK c Λ * |p.1| ^ (c ^ 2 + 1)) * |p.1| := by
      rw [show c ^ 2 + 2 = (c ^ 2 + 1) + 1 by ring, Real.rpow_add hUpos, Real.rpow_one]
      ring
    rw [hYeq, he]
    nlinarith [abs_nonneg p.1]
  have hv0 : p.2 < 0 := by
    rw [hv, vCurve_eq hc0]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu0.ne) _))
  have huv : p.1 < p.2 := by
    rw [abs_of_neg hu0, abs_of_neg hv0] at hYhalf
    linarith
  have hpRI : p ∈ regionI c Λ uIn := by
    refine ⟨hu1, hu0, huv.le, ?_⟩
    rw [hv, vCurve_eq hc0, one_add_alphaC_div_sq hc0]
    rfl
  exact ⟨hp1, hKY, hYeq, hYhalf, huv, hv0, hpRI, ⟨huv.le, hv0⟩⟩

/-- Graph node P:main-proposition-region-ii#data-on-curve-C:
on any `D ⊆ D0` with `UniqueDiffOn ℝ D`, the within-domain derivatives of
the frozen Garfinkle fields match `phiU`, `phiV`, `-1/2`, `1/2`. -/
lemma garfinkle_partials_within {c : ℝ} {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hsub : D ⊆ D0) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (garfinklePhi c) p = phiU c p ∧
    partialV D (garfinklePhi c) p = phiV c p ∧
    partialU D garfinkleR p = -(1 / 2) ∧
    partialV D garfinkleR p = 1 / 2 := by
  have hp0 := hsub hp
  have hePhi : EqOn (garfinklePhi c) (phi c) D := (GarfProv.phi_eq c).mono hsub
  have heR : EqOn garfinkleR radius D := fun _ _ => rfl
  have hPhiJet := (garfExact_phi_jet c hp0).hasFDerivWithinAt (s := D)
  have hRJet := (garfExact_radius_jet p).hasFDerivWithinAt (s := D)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialU_congr hePhi hp]
    simpa using partialU_eq_of_hasFDerivWithinAt hPhiJet (hD p hp)
  · rw [partialV_congr hePhi hp]
    simpa using partialV_eq_of_hasFDerivWithinAt hPhiJet (hD p hp)
  · rw [partialU_congr heR hp]
    simpa using partialU_eq_of_hasFDerivWithinAt hRJet (hD p hp)
  · rw [partialV_congr heR hp]
    simpa using partialV_eq_of_hasFDerivWithinAt hRJet (hD p hp)

/-- Graph node P:main-proposition-region-ii#data-on-curve-C:
ratio `s = √(p.2 / p.1)` along the matching curve `curveC`. -/
lemma curveC_sqrt_ratio {c Λ : ℝ} (hΛ : Λ < 0) (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1)
    {p : ℝ × ℝ} (hu0 : p.1 < 0) (hv0 : p.2 < 0)
    (hY : |p.2| = curveK c Λ * |p.1| ^ (c ^ 2 + 2)) (hU1 : |p.1| ≤ 1) :
    let s := Real.sqrt (p.2 / p.1)
    0 < s ∧
    p.2 / p.1 = curveK c Λ * |p.1| ^ (c ^ 2 + 1) ∧
    s = (curveK c Λ) ^ (1 / 2 : ℝ) * |p.1| ^ ((c ^ 2 + 1) / 2) ∧
    s ^ 2 = curveK c Λ * |p.1| ^ (c ^ 2 + 1) ∧
    s ≤ (curveK c Λ) ^ (1 / 2 : ℝ) * |p.1| ^ (2 - alphaC c) := by
  have hK := curveK_pos c hΛ
  have hUpos : 0 < |p.1| := abs_pos.mpr hu0.ne
  have hratio : p.2 / p.1 = curveK c Λ * |p.1| ^ (c ^ 2 + 1) := by
    have hdiv : p.2 / p.1 = |p.2| / |p.1| := by
      rw [abs_of_neg hu0, abs_of_neg hv0]
      ring
    rw [hdiv, hY, show c ^ 2 + 2 = (c ^ 2 + 1) + 1 by ring, Real.rpow_add hUpos, Real.rpow_one]
    field_simp [hUpos.ne']
  have hpos : 0 < p.2 / p.1 := div_pos_of_neg_of_neg hv0 hu0
  have hspos : 0 < Real.sqrt (p.2 / p.1) := Real.sqrt_pos.2 hpos
  have hseq : Real.sqrt (p.2 / p.1) = (curveK c Λ) ^ (1 / 2 : ℝ) * |p.1| ^ ((c ^ 2 + 1) / 2) := by
    rw [hratio, Real.sqrt_eq_rpow, Real.mul_rpow hK.le (by positivity),
      ← Real.rpow_mul hUpos.le]
    congr 2
    ring
  have hsq : Real.sqrt (p.2 / p.1) ^ 2 = curveK c Λ * |p.1| ^ (c ^ 2 + 1) := by
    rw [Real.sq_sqrt hpos.le, hratio]
  have hmargin := (curveC_exponents hc1 hc2).2.2.2.2.1
  have hrpow : |p.1| ^ ((c ^ 2 + 1) / 2) ≤ |p.1| ^ (2 - alphaC c) :=
    Real.rpow_le_rpow_of_exponent_ge hUpos hU1 hmargin
  have hsle : Real.sqrt (p.2 / p.1) ≤ (curveK c Λ) ^ (1 / 2 : ℝ) * |p.1| ^ (2 - alphaC c) := by
    rw [hseq]
    exact mul_le_mul_of_nonneg_left hrpow (by positivity)
  exact ⟨hspos, hratio, hseq, hsq, hsle⟩

/-- Graph node P:main-proposition-region-ii#data-on-curve-C (arXiv v1 L.1367, RR-64A-CLOSE A2):
approximation error between the exact Garfinkle `∂_u φ` and `-(c/u)(1 - √(v/u))` on `𝒞`. -/
lemma phiU_curveC_approx {c Λ : ℝ} (hΛ : Λ < 0) (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1)
    {p : ℝ × ℝ} (hp0 : p ∈ D0) (hu0 : p.1 < 0) (hv0 : p.2 < 0)
    (hY : |p.2| = curveK c Λ * |p.1| ^ (c ^ 2 + 2)) (hU1 : |p.1| ≤ 1) :
    |phiU c p - -c / p.1 * (1 - Real.sqrt (p.2 / p.1))| ≤
      curveK c Λ * |p.1| ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) := by
  have hUpos : 0 < |p.1| := abs_pos.mpr hu0.ne
  obtain ⟨ha, hb, ha2, hb2⟩ := garfExact_roots hp0
  obtain ⟨hspos, hratio, _, hsq, _⟩ := curveC_sqrt_ratio hΛ hc1 hc2 hu0 hv0 hY hU1
  let s := Real.sqrt (p.2 / p.1)
  have hbs : b p = a p * s := by
    dsimp [a, b, s]
    rw [← Real.sqrt_mul (by linarith : 0 ≤ -p.1)]
    congr 1
    field_simp [hu0.ne]
  have hphiU : phiU c p = (-c / p.1) / (1 + s) := by
    unfold phiU
    rw [hbs]
    have haa : a p * (a p + a p * s) = (-p.1) * (1 + s) := by
      calc a p * (a p + a p * s) = (a p) ^ 2 * (1 + s) := by ring
      _ = (-p.1) * (1 + s) := by rw [ha2]
    rw [haa]
    field_simp [hu0.ne, (by linarith : 1 + s ≠ 0)]
  have hdiff : phiU c p - -c / p.1 * (1 - s) = (-c / p.1) * (s ^ 2 / (1 + s)) := by
    rw [hphiU]
    field_simp [hu0.ne, (by linarith : 1 + s ≠ 0)]
    ring
  have hcabs : |c| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [hc2, sq_nonneg (c + 1), sq_nonneg (c - 1)]
  have hs1 : (1 : ℝ) ≤ 1 + s := by linarith
  have h1 : |phiU c p - -c / p.1 * (1 - s)| ≤ (1 / |p.1|) * s ^ 2 := by
    rw [hdiff, abs_mul, abs_div, abs_neg, abs_div, abs_of_pos (by linarith : 0 < 1 + s),
      abs_of_nonneg (sq_nonneg s)]
    calc
      |c| / |p.1| * (s ^ 2 / (1 + s))
          ≤ 1 / |p.1| * (s ^ 2 / (1 + s)) := by gcongr
      _ ≤ 1 / |p.1| * (s ^ 2 / 1) := by gcongr
      _ = 1 / |p.1| * s ^ 2 := by rw [div_one]
  have h2 : (1 / |p.1|) * s ^ 2 = curveK c Λ * |p.1| ^ (c ^ 2) := by
    change (1 / |p.1|) * Real.sqrt (p.2 / p.1) ^ 2 = _
    rw [hsq, Real.rpow_add hUpos, Real.rpow_one]
    field_simp [hUpos.ne']
  have h3 : |p.1| ^ (c ^ 2) ≤ |p.1| ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) := by
    have hexp := (curveC_exponents hc1 hc2).2.2.2.2.2.1
    have hδ : 1 - alphaC c + alphaC c / (2 * c ^ 2) = 1 + alphaC c / (2 * c ^ 2) - alphaC c := by
      ring
    rw [hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hUpos hU1 hexp
  calc
    |phiU c p - -c / p.1 * (1 - s)| ≤ (1 / |p.1|) * s ^ 2 := h1
    _ = curveK c Λ * |p.1| ^ (c ^ 2) := h2
    _ ≤ curveK c Λ * |p.1| ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) :=
      mul_le_mul_of_nonneg_left h3 (curveK_pos c hΛ).le

/-- Graph node P:main-proposition-region-ii#data-on-curve-C (arXiv v1 L.1368, RR-64A-CLOSE A3):
exact formula and bound for `phiV c p` on `D0`. -/
lemma phiV_eq_curve_formula {c : ℝ} (hc2 : c ^ 2 < 1) {p : ℝ × ℝ} (hp0 : p ∈ D0) :
    phiV c p = c / (|p.2| + Real.sqrt (p.1 * p.2)) ∧
    |phiV c p| ≤ 1 / Real.sqrt (|p.1| * |p.2|) := by
  have hu0 : p.1 < 0 := lt_of_le_of_lt hp0.1 hp0.2
  have hv0 : p.2 < 0 := hp0.2
  obtain ⟨ha, hb, _, hb2⟩ := garfExact_roots hp0
  have heq : b p * (a p + b p) = |p.2| + Real.sqrt (p.1 * p.2) := by
    have hsq : b p * b p = |p.2| := by
      calc b p * b p = (b p) ^ 2 := by ring
      _ = -p.2 := hb2
      _ = |p.2| := (abs_of_neg hv0).symm
    have hab : b p * a p = Real.sqrt (p.1 * p.2) := by
      dsimp [a, b]
      rw [← Real.sqrt_mul (by linarith : 0 ≤ -p.2)]
      congr 1
      ring
    calc b p * (a p + b p) = b p * b p + b p * a p := by ring
    _ = |p.2| + Real.sqrt (p.1 * p.2) := by rw [hsq, hab]
  have hformula : phiV c p = c / (|p.2| + Real.sqrt (p.1 * p.2)) := by
    unfold phiV
    rw [heq]
  have hcabs : |c| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [hc2, sq_nonneg (c + 1), sq_nonneg (c - 1)]
  have hprod : p.1 * p.2 = |p.1| * |p.2| := by
    rw [abs_of_neg hu0, abs_of_neg hv0]
    ring
  have hsqrtpos : 0 < Real.sqrt (|p.1| * |p.2|) := by
    apply Real.sqrt_pos.2
    exact mul_pos (abs_pos.mpr hu0.ne) (abs_pos.mpr hv0.ne)
  have hle : Real.sqrt (|p.1| * |p.2|) ≤ |p.2| + Real.sqrt (p.1 * p.2) := by
    rw [hprod]
    linarith [abs_nonneg p.2]
  have hbound : |phiV c p| ≤ 1 / Real.sqrt (|p.1| * |p.2|) := by
    rw [hformula, abs_div, abs_of_pos (lt_of_lt_of_le hsqrtpos hle)]
    calc
      |c| / (|p.2| + Real.sqrt (p.1 * p.2))
          ≤ 1 / (|p.2| + Real.sqrt (p.1 * p.2)) := by gcongr
      _ ≤ 1 / Real.sqrt (|p.1| * |p.2|) := by gcongr
  exact ⟨hformula, hbound⟩

/-- Graph node P:main-proposition-region-ii#data-on-curve-C (arXiv v1 L.1370, RR-64A-CLOSE A5):
approximation error between `log(garfinkleGamma c p)` and `log 2 - 2 c² log(4 √(v/u))` on `𝒞`. -/
lemma log_garfinkleGamma_approx {c Λ : ℝ} (hΛ : Λ < 0) (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1)
    {p : ℝ × ℝ} (_hp0 : p ∈ D0) (hu0 : p.1 < 0) (hv0 : p.2 < 0)
    (hY : |p.2| = curveK c Λ * |p.1| ^ (c ^ 2 + 2)) (hU1 : |p.1| ≤ 1) :
    |Real.log (garfinkleGamma c p) -
        (Real.log 2 - 2 * c ^ 2 * Real.log (4 * Real.sqrt (p.2 / p.1)))| ≤
      4 * (curveK c Λ) ^ (1 / 2 : ℝ) * |p.1| ^ (2 - alphaC c) := by
  obtain ⟨hspos, _, _, _, hsle⟩ := curveC_sqrt_ratio hΛ hc1 hc2 hu0 hv0 hY hU1
  let s := Real.sqrt (p.2 / p.1)
  have h1s : 0 < 1 + s := by linarith
  have h4s : 0 < 4 * s := by linarith
  have hlog : Real.log (garfinkleGamma c p) =
      (Real.log 2 - 2 * c ^ 2 * Real.log (4 * s)) + 4 * c ^ 2 * Real.log (1 + s) := by
    unfold garfinkleGamma
    change Real.log (2 * ((1 + s) ^ 2 / (4 * s)) ^ (2 * c ^ 2)) = _
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos h1s) h4s) _).ne',
      Real.log_rpow (div_pos (sq_pos_of_pos h1s) h4s),
      Real.log_div (sq_pos_of_pos h1s).ne' h4s.ne',
      Real.log_pow]
    push_cast
    ring
  have hlog1s_nonneg : 0 ≤ Real.log (1 + s) := Real.log_nonneg (by linarith)
  have hlog1s_le : Real.log (1 + s) ≤ s := by
    linarith [Real.log_le_sub_one_of_pos h1s]
  rw [hlog, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  have hc4 : 4 * c ^ 2 ≤ 4 := by linarith
  calc
    4 * c ^ 2 * Real.log (1 + s) ≤ 4 * Real.log (1 + s) := by
      exact mul_le_mul_of_nonneg_right hc4 hlog1s_nonneg
    _ ≤ 4 * s := by linarith
    _ ≤ 4 * ((curveK c Λ) ^ (1 / 2 : ℝ) * |p.1| ^ (2 - alphaC c)) := by
      exact mul_le_mul_of_nonneg_left hsle (by norm_num)
    _ = 4 * (curveK c Λ) ^ (1 / 2 : ℝ) * |p.1| ^ (2 - alphaC c) := by ring

/-- Graph node P:main-proposition-region-ii#data-on-curve-C (arXiv v1 L.1368, RR-64A-CLOSE A3):
pointwise bound for `θ² ∂_v r - c² / |v_𝒞|` on `𝒞`. -/
lemma theta2_dvr_curveC_bound {c Λ C3 CR : ℝ} (hΛ : Λ < 0) (hc1 : 3 / 4 ≤ c ^ 2)
    (hc2 : c ^ 2 < 1) (hC3 : 0 ≤ C3) (hCR : 0 ≤ CR)
    {p : ℝ × ℝ} (hp0 : p ∈ D0) (huv : p.1 < p.2) (hv0 : p.2 < 0)
    (hYeq : |p.2| = curveK c Λ * |p.1| ^ (c ^ 2 + 2)) (hU1 : |p.1| ≤ 1)
    {rp vφ vr : ℝ} (hr_nonneg : 0 ≤ rp) (hvr_lo : 1 / 4 ≤ vr)
    (hdvphi_err : |vφ - c / (|p.2| + Real.sqrt (p.1 * p.2))| ≤ C3 * |p.1| ^ (1 - alphaC c))
    (hr_bound : |rp - (p.2 - p.1) / 2| ≤ CR * |p.1| ^ 3)
    (hdvr : |vr - 1 / 2| ≤ CR * (curveK c Λ) ^ (-c ^ 2) * |p.1| ^ (2 - alphaC c)) :
    let K := curveK c Λ
    let Csq := 1 + C3 * K ^ (1 / 2 : ℝ)
    let C4 := 4 * CR * Csq ^ 2 + 2 * C3 * (Csq + 1) * K ^ (1 / 2 : ℝ) +
      4 * CR * K ^ (-c ^ 2) + 2 * K ^ (1 / 2 : ℝ)
    |(Real.sqrt rp * vφ / vr) ^ 2 * vr - (c ^ 2 / (|p.2|))| ≤
      C4 * (|p.1| ^ (2 - alphaC c) * |p.2| ^ (-1 : ℝ)) := by
  intro K Csq C4
  have hK : 0 < K := curveK_pos c hΛ
  have hKsqrt : 0 ≤ K ^ (1 / 2 : ℝ) := by positivity
  have hu0 : p.1 < 0 := lt_of_lt_of_le huv hv0.le
  have hUpos : 0 < |p.1| := abs_pos.mpr hu0.ne
  have hVpos : 0 < |p.2| := abs_pos.mpr hv0.ne
  have hExp_2α : 0 < 2 - alphaC c := (curveC_exponents hc1 hc2).2.1
  let g := c / (|p.2| + Real.sqrt (p.1 * p.2))
  let rG := (p.2 - p.1) / 2
  have hvr_pos : 0 < vr := by linarith
  have hvr_ne : vr ≠ 0 := hvr_pos.ne'
  have hrew : (Real.sqrt rp * vφ / vr) ^ 2 * vr = rp * vφ ^ 2 / vr := by
    rw [div_pow, mul_pow, Real.sq_sqrt hr_nonneg]
    field_simp [hvr_ne]
  rw [hrew]
  have hVinv : |p.2| ^ (-1 : ℝ) = |p.2|⁻¹ := Real.rpow_neg_one |p.2|
  have hg_eq : g = phiV c p := (phiV_eq_curve_formula hc2 hp0).1.symm
  have hg_bound : |g| ≤ 1 / Real.sqrt (|p.1| * |p.2|) := by
    rw [hg_eq]
    exact (phiV_eq_curve_formula hc2 hp0).2
  have hsqrt_prod : Real.sqrt (|p.1| * |p.2|) =
      K ^ (1 / 2 : ℝ) * |p.1| ^ ((c ^ 2 + 3) / 2) := by
    have hprod_eq : |p.1| * (K * |p.1| ^ (c ^ 2 + 2)) = K * |p.1| ^ (c ^ 2 + 3) := by
      calc |p.1| * (K * |p.1| ^ (c ^ 2 + 2))
          = K * (|p.1| ^ (1 : ℝ) * |p.1| ^ (c ^ 2 + 2)) := by rw [Real.rpow_one]; ring
        _ = K * |p.1| ^ (1 + (c ^ 2 + 2)) := by rw [← Real.rpow_add hUpos]
        _ = K * |p.1| ^ (c ^ 2 + 3) := by congr 2; ring
    rw [hYeq, hprod_eq, Real.sqrt_eq_rpow, Real.mul_rpow hK.le (by positivity),
      ← Real.rpow_mul hUpos.le]
    congr 2
    ring
  have hsqrt_pos : 0 < Real.sqrt (|p.1| * |p.2|) := Real.sqrt_pos.2 (mul_pos hUpos hVpos)
  have hU_to_sqrt : |p.1| ^ (1 - alphaC c) ≤
      K ^ (1 / 2 : ℝ) * |p.1| ^ (2 - alphaC c) / Real.sqrt (|p.1| * |p.2|) := by
    rw [le_div_iff₀ hsqrt_pos, hsqrt_prod]
    have hpow : |p.1| ^ (1 - alphaC c) * |p.1| ^ ((c ^ 2 + 3) / 2) =
        |p.1| ^ (2 - alphaC c) * |p.1| ^ ((c ^ 2 + 1) / 2) := by
      rw [← Real.rpow_add hUpos, ← Real.rpow_add hUpos]
      congr 1
      ring
    calc |p.1| ^ (1 - alphaC c) * (K ^ (1 / 2 : ℝ) * |p.1| ^ ((c ^ 2 + 3) / 2))
        = K ^ (1 / 2 : ℝ) * (|p.1| ^ (1 - alphaC c) * |p.1| ^ ((c ^ 2 + 3) / 2)) := by ring
      _ = K ^ (1 / 2 : ℝ) * (|p.1| ^ (2 - alphaC c) * |p.1| ^ ((c ^ 2 + 1) / 2)) := by rw [hpow]
      _ ≤ K ^ (1 / 2 : ℝ) * (|p.1| ^ (2 - alphaC c) * 1) := by
          gcongr
          exact Real.rpow_le_one (abs_nonneg p.1) hU1 (by positivity)
      _ = K ^ (1 / 2 : ℝ) * |p.1| ^ (2 - alphaC c) := by ring
  have hU1_le_sqrt : |p.1| ^ (1 - alphaC c) ≤
      K ^ (1 / 2 : ℝ) / Real.sqrt (|p.1| * |p.2|) := by
    refine hU_to_sqrt.trans ?_
    have h2α_le : |p.1| ^ (2 - alphaC c) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg p.1) hU1 hExp_2α.le
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hKsqrt h2α_le) hsqrt_pos.le
  have hvφ_bound : |vφ| ≤ Csq / Real.sqrt (|p.1| * |p.2|) := by
    have h1 : |vφ| ≤ |g| + |vφ - g| := by
      simpa [sub_add_cancel] using abs_add_le g (vφ - g)
    have h2 : |vφ - g| ≤ C3 * (K ^ (1 / 2 : ℝ) / Real.sqrt (|p.1| * |p.2|)) :=
      hdvphi_err.trans (mul_le_mul_of_nonneg_left hU1_le_sqrt hC3)
    calc |vφ| ≤ |g| + |vφ - g| := h1
      _ ≤ 1 / Real.sqrt (|p.1| * |p.2|) +
          C3 * (K ^ (1 / 2 : ℝ) / Real.sqrt (|p.1| * |p.2|)) := add_le_add hg_bound h2
      _ = Csq / Real.sqrt (|p.1| * |p.2|) := by dsimp [Csq]; ring
  have hvφ_sq : vφ ^ 2 ≤ Csq ^ 2 * (|p.1| * |p.2|)⁻¹ := by
    calc vφ ^ 2 = |vφ| ^ 2 := (sq_abs vφ).symm
      _ ≤ (Csq / Real.sqrt (|p.1| * |p.2|)) ^ 2 := by gcongr
      _ = Csq ^ 2 * (|p.1| * |p.2|)⁻¹ := by
          rw [div_pow, Real.sq_sqrt (mul_pos hUpos hVpos).le, div_eq_mul_inv]
  have hg_sq : g ^ 2 ≤ (|p.1| * |p.2|)⁻¹ := by
    calc g ^ 2 = |g| ^ 2 := (sq_abs g).symm
      _ ≤ (1 / Real.sqrt (|p.1| * |p.2|)) ^ 2 := by gcongr
      _ = (|p.1| * |p.2|)⁻¹ := by
          rw [div_pow, one_pow, Real.sq_sqrt (mul_pos hUpos hVpos).le, one_div]
  have hrG_nonneg : 0 ≤ rG := by dsimp [rG]; linarith [huv]
  have hrG_le : rG ≤ |p.1| / 2 := by
    dsimp [rG]
    rw [abs_of_neg hu0]
    linarith [hv0]
  have hinv_pos : 0 < vr⁻¹ := inv_pos.2 hvr_pos
  have hinv_le : vr⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ hvr_pos]
    linarith
  have hT1 : |(rp - rG) * vφ ^ 2 / vr| ≤
      4 * CR * Csq ^ 2 * (|p.1| ^ (2 - alphaC c) * |p.2|⁻¹) := by
    rw [abs_div, abs_mul, abs_of_pos hvr_pos, abs_of_nonneg (sq_nonneg vφ), div_eq_mul_inv]
    have hU2 : |p.1| ^ 3 * (|p.1| * |p.2|)⁻¹ = |p.1| ^ 2 * |p.2|⁻¹ := by
      rw [mul_inv]; field_simp [hUpos.ne', hVpos.ne']
    have hU2_le : |p.1| ^ 2 ≤ |p.1| ^ (2 - alphaC c) := by
      have hExp_α : 0 < alphaC c := (curveC_exponents hc1 hc2).1
      rw [← Real.rpow_natCast |p.1| 2]
      exact Real.rpow_le_rpow_of_exponent_ge hUpos hU1 (by norm_num; linarith [hExp_α])
    calc |rp - rG| * vφ ^ 2 * vr⁻¹
        ≤ (CR * |p.1| ^ 3) * (Csq ^ 2 * (|p.1| * |p.2|)⁻¹) * 4 := by
          refine mul_le_mul (mul_le_mul hr_bound hvφ_sq (sq_nonneg vφ) (by positivity))
            hinv_le hinv_pos.le (by positivity)
      _ = 4 * CR * Csq ^ 2 * (|p.1| ^ 3 * (|p.1| * |p.2|)⁻¹) := by ring
      _ = 4 * CR * Csq ^ 2 * (|p.1| ^ 2 * |p.2|⁻¹) := by rw [hU2]
      _ ≤ 4 * CR * Csq ^ 2 * (|p.1| ^ (2 - alphaC c) * |p.2|⁻¹) := by gcongr
  have hT2 : |rG * (vφ ^ 2 - g ^ 2) / vr| ≤
      2 * C3 * (Csq + 1) * K ^ (1 / 2 : ℝ) * (|p.1| ^ (2 - alphaC c) * |p.2|⁻¹) := by
    rw [abs_div, abs_mul, abs_of_nonneg hrG_nonneg, abs_of_pos hvr_pos,
      div_eq_mul_inv, show vφ ^ 2 - g ^ 2 = (vφ - g) * (vφ + g) by ring, abs_mul]
    have hv_sum : |vφ + g| ≤ (Csq + 1) / Real.sqrt (|p.1| * |p.2|) := by
      have htri := abs_add_le vφ g
      linarith [hvφ_bound, hg_bound, show (Csq + 1) / Real.sqrt (|p.1| * |p.2|) =
        Csq / Real.sqrt (|p.1| * |p.2|) + 1 / Real.sqrt (|p.1| * |p.2|) by ring]
    have hsq_factor : (1 / Real.sqrt (|p.1| * |p.2|)) * (1 / Real.sqrt (|p.1| * |p.2|)) =
        (|p.1| * |p.2|)⁻¹ := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (mul_pos hUpos hVpos).le, one_div]
    calc rG * (|vφ - g| * |vφ + g|) * vr⁻¹
        ≤ (|p.1| / 2) * ((C3 * |p.1| ^ (1 - alphaC c)) *
          ((Csq + 1) / Real.sqrt (|p.1| * |p.2|))) * 4 := by
          refine mul_le_mul (mul_le_mul hrG_le
            (mul_le_mul hdvphi_err hv_sum (abs_nonneg _) (by positivity))
            (by positivity) (by positivity)) hinv_le hinv_pos.le (by positivity)
      _ = 2 * C3 * (Csq + 1) * (|p.1| * (|p.1| ^ (1 - alphaC c) /
            Real.sqrt (|p.1| * |p.2|))) := by ring
      _ ≤ 2 * C3 * (Csq + 1) * (|p.1| * ((K ^ (1 / 2 : ℝ) * |p.1| ^ (2 - alphaC c) /
            Real.sqrt (|p.1| * |p.2|)) / Real.sqrt (|p.1| * |p.2|))) := by gcongr
      _ = 2 * C3 * (Csq + 1) * K ^ (1 / 2 : ℝ) *
            (|p.1| ^ (2 - alphaC c) * (|p.1| * ((1 / Real.sqrt (|p.1| * |p.2|)) *
              (1 / Real.sqrt (|p.1| * |p.2|))))) := by ring
      _ = 2 * C3 * (Csq + 1) * K ^ (1 / 2 : ℝ) * (|p.1| ^ (2 - alphaC c) * |p.2|⁻¹) := by
            rw [hsq_factor, mul_inv]
            have hcan : |p.1| * (|p.1|⁻¹ * |p.2|⁻¹) = |p.2|⁻¹ := by
              field_simp [hUpos.ne', hVpos.ne']
            rw [hcan]
  have hT3 : |rG * g ^ 2 * (vr⁻¹ - 2)| ≤
      4 * CR * K ^ (-c ^ 2) * (|p.1| ^ (2 - alphaC c) * |p.2|⁻¹) := by
    have hv_err : |vr⁻¹ - 2| ≤ 8 * CR * K ^ (-c ^ 2) * |p.1| ^ (2 - alphaC c) := by
      have heq : vr⁻¹ - 2 = 2 * (1 / 2 - vr) * vr⁻¹ := by field_simp [hvr_ne]
      rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hinv_pos, abs_sub_comm]
      calc 2 * |vr - 1 / 2| * vr⁻¹
          ≤ 2 * (CR * K ^ (-c ^ 2) * |p.1| ^ (2 - alphaC c)) * 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdvr (by norm_num)) hinv_le hinv_pos.le
              (by positivity)
        _ = 8 * CR * K ^ (-c ^ 2) * |p.1| ^ (2 - alphaC c) := by ring
    rw [abs_mul, abs_mul, abs_of_nonneg hrG_nonneg, abs_of_nonneg (sq_nonneg g)]
    have hU_can : |p.1| / 2 * (|p.1| * |p.2|)⁻¹ = 1 / 2 * |p.2|⁻¹ := by
      rw [mul_inv]; field_simp [hUpos.ne', hVpos.ne']
    calc rG * g ^ 2 * |vr⁻¹ - 2|
        ≤ (|p.1| / 2) * (|p.1| * |p.2|)⁻¹ *
            (8 * CR * K ^ (-c ^ 2) * |p.1| ^ (2 - alphaC c)) :=
          mul_le_mul (mul_le_mul hrG_le hg_sq (sq_nonneg g) (by positivity))
            hv_err (abs_nonneg _) (by positivity)
      _ = (|p.1| / 2 * (|p.1| * |p.2|)⁻¹) * (8 * CR * K ^ (-c ^ 2) * |p.1| ^ (2 - alphaC c)) := by ring
      _ = (1 / 2 * |p.2|⁻¹) * (8 * CR * K ^ (-c ^ 2) * |p.1| ^ (2 - alphaC c)) := by rw [hU_can]
      _ = 4 * CR * K ^ (-c ^ 2) * (|p.1| ^ (2 - alphaC c) * |p.2|⁻¹) := by ring
  have hT4 : |2 * rG * g ^ 2 - c ^ 2 / (|p.2|)| ≤
      2 * K ^ (1 / 2 : ℝ) * (|p.1| ^ (2 - alphaC c) * |p.2|⁻¹) := by
    obtain ⟨hspos, hratio, _, _, hsle⟩ := curveC_sqrt_ratio hΛ hc1 hc2 hu0 hv0 hYeq hU1
    let s := Real.sqrt (p.2 / p.1)
    have hprod : Real.sqrt (p.1 * p.2) = |p.1| * s := by
      dsimp [s]
      have hpp : p.1 * p.2 = |p.1| ^ 2 * (p.2 / p.1) := by
        rw [sq_abs]; field_simp [hu0.ne]
      rw [hpp, Real.sqrt_mul (sq_nonneg |p.1|), Real.sqrt_sq (abs_nonneg p.1)]
    have hY_s : |p.2| = |p.1| * s ^ 2 := by
      have hdiv : -p.2 / -p.1 = p.2 / p.1 := by ring
      have hs2 : s ^ 2 = p.2 / p.1 := Real.sq_sqrt (div_pos_of_neg_of_neg hv0 hu0).le
      rw [abs_of_neg hu0, abs_of_neg hv0]
      rw [← hdiv] at hs2
      field_simp [hu0.ne] at hs2 ⊢
      linarith
    have hrG_s : 2 * rG = |p.1| * (1 - s) * (1 + s) := by
      have h2rG : 2 * rG = |p.1| - |p.2| := by
        dsimp [rG]; rw [abs_of_neg hu0, abs_of_neg hv0]; ring
      rw [h2rG, hY_s]
      ring
    have hden_s : |p.2| + Real.sqrt (p.1 * p.2) = |p.1| * s * (1 + s) := by
      rw [hY_s, hprod]; ring
    have h2rGg2 : 2 * rG * g ^ 2 = c ^ 2 / |p.2| * ((1 - s) / (1 + s)) := by
      dsimp [g]
      rw [hrG_s, hden_s, hY_s]
      field_simp [hUpos.ne', hspos.ne', (by linarith : 1 + s ≠ 0)]
    have hdiff_s : 2 * rG * g ^ 2 - c ^ 2 / |p.2| = -(c ^ 2 / |p.2| * (2 * s / (1 + s))) := by
      rw [h2rGg2]
      field_simp [(by linarith : 1 + s ≠ 0)]
      ring
    rw [hdiff_s, abs_neg, abs_mul, abs_div, abs_div,
      abs_of_nonneg (sq_nonneg c), abs_of_pos hVpos,
      abs_of_pos (by linarith : 0 < 2 * s), abs_of_pos (by linarith : 0 < 1 + s)]
    have hs1 : (1 : ℝ) ≤ 1 + s := by linarith
    calc c ^ 2 / |p.2| * (2 * s / (1 + s))
        ≤ 1 / |p.2| * (2 * s / 1) := by gcongr
      _ = 2 * s * |p.2|⁻¹ := by rw [div_one, one_div]; ring
      _ ≤ 2 * (K ^ (1 / 2 : ℝ) * |p.1| ^ (2 - alphaC c)) * |p.2|⁻¹ := by gcongr
      _ = 2 * K ^ (1 / 2 : ℝ) * (|p.1| ^ (2 - alphaC c) * |p.2|⁻¹) := by ring
  have hsplit : rp * vφ ^ 2 / vr - c ^ 2 / |p.2| =
      ((rp - rG) * vφ ^ 2 / vr + rG * (vφ ^ 2 - g ^ 2) / vr) +
      (rG * g ^ 2 * (vr⁻¹ - 2) + (2 * rG * g ^ 2 - c ^ 2 / (|p.2|))) := by
    rw [div_eq_mul_inv (rp * vφ ^ 2) vr, div_eq_mul_inv ((rp - rG) * vφ ^ 2) vr,
      div_eq_mul_inv (rG * (vφ ^ 2 - g ^ 2)) vr]
    ring
  rw [hsplit, hVinv]
  calc |((rp - rG) * vφ ^ 2 / vr + rG * (vφ ^ 2 - g ^ 2) / vr) +
        (rG * g ^ 2 * (vr⁻¹ - 2) + (2 * rG * g ^ 2 - c ^ 2 / (|p.2|)))|
      ≤ |(rp - rG) * vφ ^ 2 / vr + rG * (vφ ^ 2 - g ^ 2) / vr| +
        |rG * g ^ 2 * (vr⁻¹ - 2) + (2 * rG * g ^ 2 - c ^ 2 / (|p.2|))| := abs_add_le _ _
    _ ≤ (|(rp - rG) * vφ ^ 2 / vr| + |rG * (vφ ^ 2 - g ^ 2) / vr|) +
        (|rG * g ^ 2 * (vr⁻¹ - 2)| + |2 * rG * g ^ 2 - c ^ 2 / (|p.2|)|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ ≤ (4 * CR * Csq ^ 2 * (|p.1| ^ (2 - alphaC c) * |p.2|⁻¹) +
          2 * C3 * (Csq + 1) * K ^ (1 / 2 : ℝ) * (|p.1| ^ (2 - alphaC c) * |p.2|⁻¹)) +
        (4 * CR * K ^ (-c ^ 2) * (|p.1| ^ (2 - alphaC c) * |p.2|⁻¹) +
          2 * K ^ (1 / 2 : ℝ) * (|p.1| ^ (2 - alphaC c) * |p.2|⁻¹)) :=
          add_le_add (add_le_add hT1 hT2) (add_le_add hT3 hT4)
    _ = C4 * (|p.1| ^ (2 - alphaC c) * |p.2|⁻¹) := by dsimp [C4]; ring

/-- Graph node P:main-proposition-region-ii#data-on-curve-C:
pointwise `HasCurveCData` on `curveC c Λ uIn` from the Region I `C^0`/`C^1`
scalar estimates, radius estimates, and `log γ` estimate. -/
lemma hasCurveCData_of_regionIBounds {c Λ uIn Cφ CR CG : ℝ}
    (hΛ : Λ < 0) (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1)
    (hCφ : 0 ≤ Cφ) (hCR : 0 ≤ CR) (hCG : 0 ≤ CG)
    (huIn : uIn ∈ Ico (-Riabc272.bootstrapThreshold Λ (c ^ 2) (curveK c Λ)) 0)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω2 r φ)
    (hdata : HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω2 r φ)
    (hPhi : ∀ p ∈ regionI c Λ uIn,
      |φ p - garfinklePhi c p| ≤
        Cφ * r p * |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c) ∧
      |partialU (regionI c Λ uIn) (fun q => φ q - garfinklePhi c q) p| ≤
        Cφ * |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c) ∧
      |partialV (regionI c Λ uIn) (fun q => φ q - garfinklePhi c q) p| ≤
        Cφ * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2) +
          |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c)))
    (hRad : ∀ p ∈ regionI c Λ uIn,
      1 / 4 ≤ partialV (regionI c Λ uIn) r p ∧
      partialV (regionI c Λ uIn) r p ≤ 3 / 4 ∧
      r p ≤ 3 * (p.2 - p.1) / 4 ∧
      |partialU (regionI c Λ uIn) r p + 1 / 2| ≤
        CR * min (r p ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) (r p * |p.1|) ∧
      |r p - garfinkleR p| ≤
        CR * min (r p ^ 3 * (|p.1| / |p.2|) ^ (c ^ 2)) (r p ^ 2 * |p.1|) ∧
      |partialV (regionI c Λ uIn) r p - 1 / 2| ≤
        CR * (curveK c Λ) ^ (-c ^ 2) * |p.1| ^ (2 - alphaC c))
    (hGam : ∀ p ∈ regionI c Λ uIn,
      |Real.log (Ω2 p / partialV (regionI c Λ uIn) r p) - Real.log (garfinkleGamma c p)| ≤
        CG * |p.1| ^ (2 - alphaC c)) :
    let K := curveK c Λ
    let C3 := Cφ * (K ^ (-c ^ 2) + 1)
    let Csq := 1 + C3 * K ^ (1 / 2 : ℝ)
    let C4 := 4 * CR * Csq ^ 2 + 2 * C3 * (Csq + 1) * K ^ (1 / 2 : ℝ) +
      4 * CR * K ^ (-c ^ 2) + 2 * K ^ (1 / 2 : ℝ)
    let A := Cφ + K + C3 + C4 + CR + CR * K ^ (-c ^ 2) + CG + 4 * K ^ (1 / 2 : ℝ)
    HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ := by
  intro K C3 Csq C4 A
  have hc0 : 0 < c ^ 2 := by linarith
  have hK : 0 < K := curveK_pos c hΛ
  have hKsqrt : 0 ≤ K ^ (1 / 2 : ℝ) := by positivity
  have hKneg : 0 ≤ K ^ (-c ^ 2) := by positivity
  have hCRK : 0 ≤ CR * K ^ (-c ^ 2) := by positivity
  have h4K : 0 ≤ 4 * K ^ (1 / 2 : ℝ) := by positivity
  have hC3 : 0 ≤ C3 := by dsimp [C3]; positivity
  have hCsq : 1 ≤ Csq := by dsimp [Csq]; linarith [mul_nonneg hC3 hKsqrt]
  have hC4 : 0 ≤ C4 := by dsimp [C4]; positivity
  have hCA_phi : Cφ ≤ A := by dsimp [A]; linarith [hK, hC3, hC4, hCR, hCRK, hCG, h4K]
  have hCA_duphi : Cφ + K ≤ A := by dsimp [A]; linarith [hC3, hC4, hCR, hCRK, hCG, h4K]
  have hCA_dvphi : C3 ≤ A := by dsimp [A]; linarith [hCφ, hK, hC4, hCR, hCRK, hCG, h4K]
  have hCA_th : C4 ≤ A := by dsimp [A]; linarith [hCφ, hK, hC3, hCR, hCRK, hCG, h4K]
  have hCA_r : CR ≤ A := by dsimp [A]; linarith [hCφ, hK, hC3, hC4, hCRK, hCG, h4K]
  have hCA_dvr : CR * K ^ (-c ^ 2) ≤ A := by dsimp [A]; linarith [hCφ, hK, hC3, hC4, hCR, hCG, h4K]
  have hCA_gam : CG + 4 * K ^ (1 / 2 : ℝ) ≤ A := by dsimp [A]; linarith [hCφ, hK, hC3, hC4, hCR, hCRK]
  intro p hpC
  obtain ⟨hU1, _, hYeq, _, huv, hv0, hpR, hp0⟩ := curveC_mem_regionI hΛ hc1 hc2 huIn hpC
  have hu0 : p.1 < 0 := lt_of_lt_of_le huv hv0.le
  have hUpos : 0 < |p.1| := abs_pos.mpr hu0.ne
  have hVpos : 0 < |p.2| := abs_pos.mpr hv0.ne
  let R := regionI c Λ uIn
  have hRsub : R ⊆ D0 := by
    intro q hq
    have hq' : q ∈ regionI c Λ uIn := hq
    rw [Ria279.regionI_eq_regionK hc0] at hq'
    exact ⟨hq'.2.2.1, hq'.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hq'.2.1.ne) _)))⟩
  obtain ⟨_, hExp_2α, _, _, _, _, hExp_δ1, _, _, _⟩ := curveC_exponents hc1 hc2
  obtain ⟨hp_phi, hp_duphi, hp_dvphi⟩ := hPhi p hpR
  obtain ⟨hvr_lo, _, hr_hi, hdur, hr_err, hdvr⟩ := hRad p hpR
  have hgam := hGam p hpR
  have hr_nonneg : 0 ≤ r p := (hdata.1 p hpR).1
  have hr_le_U : r p ≤ |p.1| := by
    have hdiff : p.2 - p.1 ≤ |p.1| := by
      rw [abs_of_neg hu0]
      linarith [hv0]
    linarith [hr_hi]
  have hgPart := garfinkle_partials_within (c := c) hs.2.1 hRsub hpR
  have hphi_diff : DifferentiableWithinAt ℝ φ R p :=
    (hs.2.2.2.2.1.differentiableOn (by norm_num)) p hpR
  have hgar_diff : DifferentiableWithinAt ℝ (garfinklePhi c) R p := by
    have hePhi : EqOn (garfinklePhi c) (phi c) R := (GarfProv.phi_eq c).mono hRsub
    exact (((garfExact_phi_jet c hp0).hasFDerivWithinAt (s := R)).congr
      (fun q hq => hePhi hq) (hePhi hpR)).differentiableWithinAt
  -- 1. `φ` on `C`
  have hc_phi : |φ p - (-c * Real.log (-p.1) -
      2 * c * Real.log (1 / 2 * (1 + Real.sqrt (p.2 / p.1))))| ≤
      A * |p.1| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2)) := by
    have h1 : r p * |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c) ≤
        |p.1| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2)) := by
      have hpow : |p.1| * |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c) =
          |p.1| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2)) := by
        calc |p.1| * |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c)
            = |p.1| ^ (1 : ℝ) * |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c) := by
                rw [Real.rpow_one]
          _ = |p.1| ^ (1 + (1 + alphaC c / (2 * c ^ 2) - alphaC c)) := by
                rw [← Real.rpow_add hUpos]
          _ = |p.1| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2)) := by
                congr 1; ring
      calc r p * |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c)
          ≤ |p.1| * |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c) := by gcongr
        _ = |p.1| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2)) := hpow
    have h2 : Cφ * (r p * |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c)) ≤
        A * |p.1| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2)) := by
      calc Cφ * (r p * |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c))
          ≤ Cφ * |p.1| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hCφ
        _ ≤ A * |p.1| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2)) :=
            mul_le_mul_of_nonneg_right hCA_phi (by positivity)
    change |φ p - garfinklePhi c p| ≤ _
    calc |φ p - garfinklePhi c p|
        ≤ Cφ * r p * |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c) := hp_phi
      _ = Cφ * (r p * |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c)) := by ring
      _ ≤ A * |p.1| ^ (2 - alphaC c + alphaC c / (2 * c ^ 2)) := h2
  -- 2. `∂_u φ` on `C`
  have hc_duphi : |partialU R φ p - -c / p.1 * (1 - Real.sqrt (p.2 / p.1))| ≤
      A * |p.1| ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) := by
    have hsub : partialU R (fun q => φ q - garfinklePhi c q) p =
        partialU R φ p - phiU c p := by
      rw [partialU_sub (hs.2.1 p hpR) hphi_diff hgar_diff, hgPart.1]
    rw [hsub] at hp_duphi
    have happrox : |phiU c p - -c / p.1 * (1 - Real.sqrt (p.2 / p.1))| ≤
        K * |p.1| ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) :=
      phiU_curveC_approx hΛ hc1 hc2 hp0 hu0 hv0 hYeq hU1
    have htri := abs_add_le (partialU R φ p - phiU c p)
      (phiU c p - -c / p.1 * (1 - Real.sqrt (p.2 / p.1)))
    have heq : partialU R φ p - phiU c p + (phiU c p - -c / p.1 * (1 - Real.sqrt (p.2 / p.1))) =
        partialU R φ p - -c / p.1 * (1 - Real.sqrt (p.2 / p.1)) := by ring
    rw [heq] at htri
    have hpoweq : (1 - alphaC c + alphaC c / (2 * c ^ 2)) =
        (1 + alphaC c / (2 * c ^ 2) - alphaC c) := by ring
    rw [← hpoweq] at hp_duphi
    calc |partialU R φ p - -c / p.1 * (1 - Real.sqrt (p.2 / p.1))|
        ≤ |partialU R φ p - phiU c p| + |phiU c p - -c / p.1 * (1 - Real.sqrt (p.2 / p.1))| := htri
      _ ≤ Cφ * |p.1| ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) +
          K * |p.1| ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) :=
            add_le_add hp_duphi happrox
      _ = (Cφ + K) * |p.1| ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) := by ring
      _ ≤ A * |p.1| ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) :=
            mul_le_mul_of_nonneg_right hCA_duphi (by positivity)
  -- 3. `∂_v φ` on `C`
  have hdvphi_err : |partialV R φ p - c / (|p.2| + Real.sqrt (p.1 * p.2))| ≤
      C3 * |p.1| ^ (1 - alphaC c) := by
    have hsub : partialV R (fun q => φ q - garfinklePhi c q) p =
        partialV R φ p - phiV c p := by
      rw [partialV_sub (hs.2.1 p hpR) hphi_diff hgar_diff, hgPart.2.1]
    rw [hsub] at hp_dvphi
    have hphiV_eq := (phiV_eq_curve_formula hc2 hp0).1
    rw [hphiV_eq] at hp_dvphi
    have hmono1 : |p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2) =
        K ^ (-c ^ 2) * |p.1| ^ (1 - alphaC c) := by
      rw [hYeq, Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hUpos.le,
        mul_comm (K ^ (-c ^ 2)), ← mul_assoc, ← Real.rpow_add hUpos, mul_comm _ (K ^ (-c ^ 2))]
      congr 2
      unfold alphaC
      ring
    have hmono2 : |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c) ≤ |p.1| ^ (1 - alphaC c) :=
      Real.rpow_le_rpow_of_exponent_ge hUpos hU1 hExp_δ1
    calc |partialV R φ p - c / (|p.2| + Real.sqrt (p.1 * p.2))|
        ≤ Cφ * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2) +
          |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c)) := hp_dvphi
      _ ≤ Cφ * (K ^ (-c ^ 2) * |p.1| ^ (1 - alphaC c) + |p.1| ^ (1 - alphaC c)) := by
            rw [hmono1]; gcongr
      _ = C3 * |p.1| ^ (1 - alphaC c) := by dsimp [C3]; ring
  have hc_dvphi : |partialV R φ p - c / (|p.2| + Real.sqrt (p.1 * p.2))| ≤
      A * |p.1| ^ (1 - alphaC c) :=
    hdvphi_err.trans (mul_le_mul_of_nonneg_right hCA_dvphi (by positivity))
  -- 4. `θ² ∂_v r` on `C`
  have hc_th : |(Real.sqrt (r p) * partialV R φ p / partialV R r p) ^ 2 * partialV R r p -
      (c ^ 2 / (|p.2|))| ≤ A * (|p.1| ^ (2 - alphaC c) * |p.2| ^ (-1 : ℝ)) := by
    have hr_bound : |r p - (p.2 - p.1) / 2| ≤ CR * |p.1| ^ 3 := by
      have hm := min_le_right (r p ^ 3 * (|p.1| / |p.2|) ^ (c ^ 2)) (r p ^ 2 * |p.1|)
      have hr2' : r p ^ 2 ≤ |p.1| ^ 2 := pow_le_pow_left₀ hr_nonneg hr_le_U 2
      have hr2 : r p ^ 2 * |p.1| ≤ |p.1| ^ 3 := by
        calc r p ^ 2 * |p.1| ≤ |p.1| ^ 2 * |p.1| := mul_le_mul_of_nonneg_right hr2' (abs_nonneg p.1)
          _ = |p.1| ^ 3 := by ring
      exact hr_err.trans (mul_le_mul_of_nonneg_left (hm.trans hr2) hCR)
    have hth := theta2_dvr_curveC_bound hΛ hc1 hc2 hC3 hCR hp0 huv hv0 hYeq hU1
      hr_nonneg hvr_lo hdvphi_err hr_bound hdvr
    exact hth.trans (mul_le_mul_of_nonneg_right hCA_th (by positivity))
  -- 5. `r` on `C`
  have hc_r : |r p - (p.2 - p.1) / 2| ≤ A * |p.1| ^ 3 := by
    change |r p - garfinkleR p| ≤ A * |p.1| ^ 3
    have hm := min_le_right (r p ^ 3 * (|p.1| / |p.2|) ^ (c ^ 2)) (r p ^ 2 * |p.1|)
    have hr2' : r p ^ 2 ≤ |p.1| ^ 2 := pow_le_pow_left₀ hr_nonneg hr_le_U 2
    have hr2 : r p ^ 2 * |p.1| ≤ |p.1| ^ 3 := by
      calc r p ^ 2 * |p.1| ≤ |p.1| ^ 2 * |p.1| := mul_le_mul_of_nonneg_right hr2' (abs_nonneg p.1)
        _ = |p.1| ^ 3 := by ring
    exact hr_err.trans ((mul_le_mul_of_nonneg_left (hm.trans hr2) hCR).trans
      (mul_le_mul_of_nonneg_right hCA_r (by positivity)))
  -- 6. `∂_u r` on `C`
  have hc_dur : |partialU R r p + 1 / 2| ≤ A * |p.1| ^ 2 := by
    have hm := min_le_right (r p ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) (r p * |p.1|)
    have hr1 : r p * |p.1| ≤ |p.1| ^ 2 := by
      calc r p * |p.1| ≤ |p.1| * |p.1| := mul_le_mul_of_nonneg_right hr_le_U (abs_nonneg p.1)
        _ = |p.1| ^ 2 := by ring
    exact hdur.trans ((mul_le_mul_of_nonneg_left (hm.trans hr1) hCR).trans
      (mul_le_mul_of_nonneg_right hCA_r (by positivity)))
  -- 7. `∂_v r` on `C`
  have hc_dvr : |partialV R r p - 1 / 2| ≤ A * |p.1| ^ (2 - alphaC c) :=
    hdvr.trans (mul_le_mul_of_nonneg_right hCA_dvr (by positivity))
  -- 8. `log γ` on `C`
  have hc_gam : |Real.log (Ω2 p / partialV R r p) -
      (Real.log 2 - 2 * c ^ 2 * Real.log (4 * Real.sqrt (p.2 / p.1)))| ≤
      A * |p.1| ^ (2 - alphaC c) := by
    have happrox := log_garfinkleGamma_approx hΛ hc1 hc2 hp0 hu0 hv0 hYeq hU1
    have htri := abs_add_le
      (Real.log (Ω2 p / partialV R r p) - Real.log (garfinkleGamma c p))
      (Real.log (garfinkleGamma c p) -
        (Real.log 2 - 2 * c ^ 2 * Real.log (4 * Real.sqrt (p.2 / p.1))))
    have heq : Real.log (Ω2 p / partialV R r p) - Real.log (garfinkleGamma c p) +
        (Real.log (garfinkleGamma c p) -
          (Real.log 2 - 2 * c ^ 2 * Real.log (4 * Real.sqrt (p.2 / p.1)))) =
        Real.log (Ω2 p / partialV R r p) -
          (Real.log 2 - 2 * c ^ 2 * Real.log (4 * Real.sqrt (p.2 / p.1))) := by ring
    rw [heq] at htri
    calc |Real.log (Ω2 p / partialV R r p) -
          (Real.log 2 - 2 * c ^ 2 * Real.log (4 * Real.sqrt (p.2 / p.1)))|
        ≤ |Real.log (Ω2 p / partialV R r p) - Real.log (garfinkleGamma c p)| +
          |Real.log (garfinkleGamma c p) -
            (Real.log 2 - 2 * c ^ 2 * Real.log (4 * Real.sqrt (p.2 / p.1)))| := htri
      _ ≤ CG * |p.1| ^ (2 - alphaC c) +
          4 * K ^ (1 / 2 : ℝ) * |p.1| ^ (2 - alphaC c) := add_le_add hgam happrox
      _ = (CG + 4 * K ^ (1 / 2 : ℝ)) * |p.1| ^ (2 - alphaC c) := by ring
      _ ≤ A * |p.1| ^ (2 - alphaC c) :=
          mul_le_mul_of_nonneg_right hCA_gam (by positivity)
  exact ⟨hc_phi, hc_duphi, hc_dvphi, hc_th, hc_r, hc_dur, hc_dvr, hc_gam⟩

/-- Graph node P:main-proposition-region-ii#data-on-curve-C
(arXiv v1 L.1359–1372, `data-on-C`): any Region I solution `(Ω², r, φ)` with
centre data `φ_Γ(u) = -c log(-u)` on `ℛ^I = regionI c Λ u_in` satisfies the
curve-`𝒞` asymptotic traces `HasCurveCData` with a uniform constant `A(c, |Λ|)`
for `|u_in|` sufficiently small in terms of `c` and `|Λ|`. -/
theorem mainPropositionRegionII_dataOnCurveC_of_solution (Λ : ℝ) (hΛ : Λ < 0)
    (c : ℝ) (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) :
    ∃ U > 0, ∃ A > 0, ∀ uIn ∈ Set.Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω2 r φ →
        HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω2 r φ →
        HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ := by
  have hc0 : 0 < c ^ 2 := by linarith
  let K := curveK c Λ
  have hK : 0 < K := curveK_pos c hΛ
  obtain ⟨Cφ, hCφ, Uφ, hUφ, hPhi⟩ :=
    Ria279.mainPropositionRegionI_c1_phiEstimates c Λ hΛ hc₁ hc₂
  let UB := Riabc272.bootstrapThreshold Λ (c ^ 2) K
  have hUB : 0 < UB := Riabc272.riaBc_threshold_positive hΛ hc₁ hc₂ hK
  obtain ⟨hCR_pos, _, hCG_pos⟩ := Riabc272.riaBc_constants_positive (Λ := Λ) (d := c ^ 2) hK
  let CR := Riabc272.radiusConstant Λ (c ^ 2)
  let CG := Riabc272.gammaConstant Λ (c ^ 2) K
  have hCR : 0 ≤ CR := by dsimp [CR]; linarith
  have hCG : 0 ≤ CG := hCG_pos.le
  let C3 := Cφ * (K ^ (-c ^ 2) + 1)
  let Csq := 1 + C3 * K ^ (1 / 2 : ℝ)
  let C4 := 4 * CR * Csq ^ 2 + 2 * C3 * (Csq + 1) * K ^ (1 / 2 : ℝ) +
    4 * CR * K ^ (-c ^ 2) + 2 * K ^ (1 / 2 : ℝ)
  let A := Cφ + K + C3 + C4 + CR + CR * K ^ (-c ^ 2) + CG + 4 * K ^ (1 / 2 : ℝ)
  have hA : 0 < A := by
    have hC3 : 0 ≤ C3 := by dsimp [C3]; positivity
    have hC4 : 0 ≤ C4 := by dsimp [C4]; positivity
    dsimp [A]
    linarith [hCφ, hK, hC3, hC4, hCR, hCG, show 0 ≤ CR * K ^ (-c ^ 2) by positivity,
      show 0 ≤ 4 * K ^ (1 / 2 : ℝ) by positivity]
  let U := min Uφ UB
  refine ⟨U, lt_min hUφ hUB, A, hA, ?_⟩
  intro uIn huIn Ω2 r φ hs hdata
  have huIn_φ : uIn ∈ Ico (-Uφ) 0 := ⟨by
    have hmin : U ≤ Uφ := min_le_left _ _
    linarith [huIn.1, hmin], huIn.2⟩
  have huIn_B : uIn ∈ Ico (-UB) 0 := ⟨by
    have hmin : U ≤ UB := min_le_right _ _
    linarith [huIn.1, hmin], huIn.2⟩
  have hcut : |uIn| ≤ UB := by
    rw [abs_of_neg huIn_B.2]
    linarith [huIn_B.1]
  have heR : regionI c Λ uIn = Ri211.regionK (c ^ 2) K uIn :=
    Ria279.regionI_eq_regionK hc0
  have hsK : IsDoubleNullSolution 2 Λ (Ri211.regionK (c ^ 2) K uIn) Ω2 r φ := by
    simpa only [heR] using hs
  have hdataK : HasCenterData (Ri211.regionK (c ^ 2) K uIn) (phiCenterLog c) Ω2 r φ := by
    simpa only [heR] using hdata
  have hpos : ∀ p ∈ Ri211.regionK (c ^ 2) K uIn, p.1 < p.2 → 0 < r p := by
    intro p hp hlt
    have hh := hdataK.1 p hp
    exact lt_of_le_of_ne hh.1 (fun he => hlt.ne (hh.2.mp he.symm))
  have hcentre : ∀ t, (t, t) ∈ Ri211.regionK (c ^ 2) K uIn → r (t, t) = 0 ∧
      partialV (Ri211.regionK (c ^ 2) K uIn) r (t, t) = 1 / 2 ∧
      Ω2 (t, t) = 1 ∧ φ (t, t) = phiCenterLog c t := by
    intro t ht
    have hh := hdataK.2 (t, t) ht rfl
    exact ⟨(hdataK.1 (t, t) ht).2.mpr rfl, hh.1, hh.2.2.2.2.1, hh.2.1⟩
  have hRads := Riabc272.riaBc_global_radius_errors hΛ hc₁ hc₂ hK huIn_B.2 hcut hsK hpos hcentre
  have hComp := Riabc272.riaBc_global_comparisons hΛ hc₁ hc₂ hK huIn_B.2 hcut hsK hpos hcentre
  have hGamK := Riabc272.riaBc_global_gamma hΛ hc₁ hc₂ hK huIn_B.2 hcut hsK hpos hcentre
  have hPhi' := hPhi uIn huIn_φ Ω2 r φ hs hdata
  refine hasCurveCData_of_regionIBounds hΛ hc₁ hc₂ hCφ.le hCR hCG huIn_B hs hdata ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp0, _, _, hpU, hpV⟩ := hPhi' p hp
    exact ⟨hp0, hpU, hpV⟩
  · intro p hp
    have hpK : p ∈ Ri211.regionK (c ^ 2) K uIn := by rwa [← heR]
    obtain ⟨hv_lo, hv_hi, _, _, _, hr_hi, _, hdu, hrr⟩ := hRads p hpK
    have hdvr := (hComp p hpK).2.2.2.2.2.2
    rw [← heR] at hv_lo hv_hi hdu hdvr
    exact ⟨hv_lo, hv_hi, hr_hi, hdu, hrr, by simpa only [alphaC] using hdvr⟩
  · intro p hp
    have hpK : p ∈ Ri211.regionK (c ^ 2) K uIn := by rwa [← heR]
    have hD0 : Ri211.regionK (c ^ 2) K uIn ⊆ GarfExact.D0 :=
      Rij276.regionK_subset_D0 hK
    have hgk := hGamK p hpK
    rw [← LocexRi184.garfinkleGamma_eq c (hD0 hpK)] at hgk
    rw [← heR] at hgk
    simpa only [alphaC] using hgk

/-- Graph node P:main-proposition-region-ii#data-on-curve-C
(arXiv v1 L.1359–1372, `data-on-C`): for `Λ < 0` and `3/4 ≤ c² < 1`, there exist
`U > 0` and `A > 0` (depending only on `c, |Λ|`) such that for every
`u_in ∈ [-U, 0)` the `C^∞` Region I solution `(Ω², r, φ)` with centre data
`φ_Γ(u) = -c log(-u)` exists on `ℛ^I` and satisfies `HasCurveCData` on `𝒞`. -/
theorem mainPropositionRegionII_dataOnCurveC (Λ : ℝ) (hΛ : Λ < 0)
    (c : ℝ) (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) :
    ∃ U > 0, ∃ A > 0, ∀ uIn ∈ Set.Ico (-U) 0,
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionI c Λ uIn) Ω2 r φ) ∧
        HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω2 r φ ∧
        HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ := by
  have hc0 : 0 < c ^ 2 := by linarith
  let K := curveK c Λ
  have hK : 0 < K := curveK_pos c hΛ
  let UB := Riabc272.bootstrapThreshold Λ (c ^ 2) K
  have hUB : 0 < UB := Riabc272.riaBc_threshold_positive hΛ hc₁ hc₂ hK
  obtain ⟨U₁, hU₁, A, hA, H⟩ :=
    mainPropositionRegionII_dataOnCurveC_of_solution Λ hΛ c hc₁ hc₂
  let U := min U₁ UB
  refine ⟨U, lt_min hU₁ hUB, A, hA, ?_⟩
  intro uIn huIn
  have huIn₁ : uIn ∈ Ico (-U₁) 0 := ⟨by
    have hmin : U ≤ U₁ := min_le_left _ _
    linarith [huIn.1, hmin], huIn.2⟩
  have huIn_B : uIn ∈ Ico (-UB) 0 := ⟨by
    have hmin : U ≤ UB := min_le_right _ _
    linarith [huIn.1, hmin], huIn.2⟩
  have hcut : |uIn| ≤ UB := by
    rw [abs_of_neg huIn_B.2]
    linarith [huIn_B.1]
  obtain ⟨_, _, ⟨Ω2, r, φ, hsK, hdataK, hpos, _⟩, _⟩ :=
    Riabc272.riaBc hΛ hc₁ hc₂ hK huIn_B.2 hcut
  have hcentre : ∀ t, (t, t) ∈ Ri211.regionK (c ^ 2) K uIn → r (t, t) = 0 ∧
      partialV (Ri211.regionK (c ^ 2) K uIn) r (t, t) = 1 / 2 ∧
      Ω2 (t, t) = 1 ∧ φ (t, t) = phiCenterLog c t := by
    intro t ht
    have hh := hdataK.2 (t, t) ht rfl
    exact ⟨(hdataK.1 (t, t) ht).2.mpr rfl, hh.1, hh.2.2.2.2.1, hh.2.1⟩
  have heR : regionI c Λ uIn = Ri211.regionK (c ^ 2) K uIn :=
    Ria279.regionI_eq_regionK hc0
  have hs : IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω2 r φ := by
    simpa only [heR] using hsK
  have hdata : HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω2 r φ := by
    simpa only [heR] using hdataK
  refine ⟨Ω2, r, φ, ?_, hdata, H uIn huIn₁ Ω2 r φ hs hdata⟩
  intro k hk
  have hsm := Riasm275.riaSm_finite hk hΛ hc₁ hc₂ hK huIn_B.2 hcut hsK hpos hcentre
  rw [heR]
  exact ⟨hk, hsK.2.1, hsm.1, hsm.2.1, hsm.2.2, hsK.2.2.2.2.2⟩

end CriticalCollapse.Riid288
