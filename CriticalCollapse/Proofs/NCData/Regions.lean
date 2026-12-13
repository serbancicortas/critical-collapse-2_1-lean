module

public import Mathlib

@[expose] public section

/-!
# Epsilon-dependent non-collapsing regions

Graph node P:non-collapsing-data-definition#regions-decomposition, source
`source/amendments/main-2026-12-04.tex` L.2385-L.2394.  No landed epsilon-region
carrier exists; these are the source's sets in the `(u,v)` and `(u,V)` charts.
-/

namespace CriticalCollapse
namespace NCData

/-- Source L.2385-L.2394: `c_ε=(1-ε)c`. -/
def cEps (c eps : ℝ) : ℝ := (1 - eps) * c

/-- Source L.2389-L.2390: `z_ε=-2-1/(2c_ε²)`. -/
noncomputable def zEps (c eps : ℝ) : ℝ := -2 - 1 / (2 * (cEps c eps) ^ 2)

/-- Source L.2389-L.2390: `α_ε=c_ε²(c_ε²+1)`. -/
def alphaEps (c eps : ℝ) : ℝ := (cEps c eps) ^ 2 * ((cEps c eps) ^ 2 + 1)

/-- Source L.2385-L.2389: the separating graph `v_{C_ε}(u)`. -/
noncomputable def vCurveEps (c Lambda eps u : ℝ) : ℝ :=
  - Real.rpow 4 (zEps c eps) * Real.rpow |Lambda| (1 / (cEps c eps) ^ 2) *
    |u| ^ (1 + alphaEps c eps / (cEps c eps) ^ 2)

/-- The positive coefficient `K_ε` in `v_{C_ε}(u)=-K_ε|u|^(c_ε²+2)`;
source L.2385-L.2390 F-07. -/
noncomputable def curveCoeffEps (c Lambda eps : ℝ) : ℝ :=
  Real.rpow 4 (zEps c eps) * Real.rpow |Lambda| (1 / (cEps c eps) ^ 2)

/-- Source L.2385-L.2389: `R^I_ε` in double-null `(u,v)` coordinates. -/
noncomputable def regionIEps (uIn uEps c Lambda eps : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ p.1 ≤ p.2 ∧ p.2 ≤ vCurveEps c Lambda eps p.1}

/-- Source L.2385-L.2388: `R^II_ε` in double-null `(u,v)` coordinates. -/
noncomputable def regionIIEps (uIn uEps c Lambda eps : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ vCurveEps c Lambda eps p.1 ≤ p.2 ∧ p.2 ≤ 0}

/-- Source L.2390-L.2392: the separating curve `C_ε`. -/
noncomputable def curveEps (uIn uEps c Lambda eps : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ p.2 = vCurveEps c Lambda eps p.1}

/-- Source L.2393-L.2394: `R^Ext_ε` in the `(u,V)` chart. -/
def regionExtEps (uIn uEps V0 : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ 0 ≤ p.2 ∧ p.2 ≤ V0}

/-- Graph node P:non-collapsing-data-definition#regions-decomposition
(`main-2026-12-04.tex` L.2385-L.2390): `K_ε>0` when `Λ<0`. -/
private lemma curveCoeffEps_pos {c Lambda eps : ℝ} (hLambda : Lambda < 0) :
    0 < curveCoeffEps c Lambda eps := by
  unfold curveCoeffEps
  have hLambdaAbs : 0 < |Lambda| := abs_pos.mpr hLambda.ne
  have h4 : 0 < (4 : ℝ) := by norm_num
  exact mul_pos (Real.rpow_pos_of_pos h4 _) (Real.rpow_pos_of_pos hLambdaAbs _)

/-- Graph node P:non-collapsing-data-definition#regions-decomposition
( F-07): convert `K a^q<1` to the exact threshold on `a`. -/
private lemma curveCoeffEps_mul_rpow_lt_one_iff {K a q : ℝ} (hK : 0 < K)
    (ha : 0 < a) (hq : 0 < q) :
    K * a ^ q < 1 ↔ a < K ^ (-(1 / q)) := by
  have h1 : K * a ^ q < 1 ↔ a ^ q < K⁻¹ := by
    rw [mul_comm, ← one_div, lt_div_iff₀ hK]
  have h2 : K ^ (-(1 / q)) = (K⁻¹) ^ q⁻¹ := by
    rw [one_div, Real.rpow_neg hK.le, Real.inv_rpow hK.le]
  rw [h1, h2, Real.lt_rpow_inv_iff_of_pos ha.le (inv_nonneg.mpr hK.le) hq]

/-- Graph node P:non-collapsing-data-definition#regions-decomposition
(`main-2026-12-04.tex` L.2385-L.2390; F-07): on `u<0`,
the curve lies above `u` exactly when `|u|<K_ε^(-1/(c_ε²+1))`. -/
theorem vCurveEps_gt_u_iff (c Lambda eps u : ℝ) (hLambda : Lambda < 0)
    (hc : cEps c eps ≠ 0) (hu : u < 0) :
    vCurveEps c Lambda eps u > u ↔
      |u| < (curveCoeffEps c Lambda eps) ^
        (-(1 / ((cEps c eps) ^ 2 + 1))) := by
  have hK : 0 < curveCoeffEps c Lambda eps := curveCoeffEps_pos hLambda
  have hc2 : (cEps c eps) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hq : 0 < (cEps c eps) ^ 2 + 1 := by positivity
  have hratio : alphaEps c eps / (cEps c eps) ^ 2 =
      (cEps c eps) ^ 2 + 1 := by
    unfold alphaEps
    field_simp
  have hua : 0 < |u| := abs_pos.mpr hu.ne
  have hneg : |u| = -u := abs_of_neg hu
  have huPos : 0 < -u := neg_pos.mpr hu
  rw [← curveCoeffEps_mul_rpow_lt_one_iff hK hua hq]
  unfold vCurveEps curveCoeffEps
  rw [hratio]
  have hsplit : (-u) ^ ((cEps c eps) ^ 2 + 2) =
      (-u) ^ ((cEps c eps) ^ 2 + 1) * (-u) := by
    rw [show (cEps c eps) ^ 2 + 2 = ((cEps c eps) ^ 2 + 1) + 1 by ring,
      Real.rpow_add huPos, Real.rpow_one]
  rw [hneg]
  rw [show 1 + ((cEps c eps) ^ 2 + 1) = (cEps c eps) ^ 2 + 2 by ring, hsplit]
  have hp : 0 < (-u) ^ ((cEps c eps) ^ 2 + 1) := Real.rpow_pos_of_pos huPos _
  generalize (-u) ^ ((cEps c eps) ^ 2 + 1) = t at hp ⊢
  constructor
  · intro h
    by_contra hcon
    have hcon' := not_lt.mp hcon
    nlinarith [mul_pos hK hp]
  · intro h
    nlinarith [mul_pos hK hp]

/-- Graph node P:non-collapsing-data-definition#regions-decomposition
( F-07): a strict cutoff at `ε=0` persists for all sufficiently
small positive `ε`, with `c_ε` remaining nonzero. -/
theorem exists_smallEps_orderCutoff {c Lambda uIn : ℝ}
    (hLambda : Lambda < 0) (hc : c ≠ 0)
    (hBase : |uIn| < (curveCoeffEps c Lambda 0) ^ (-(1 / (c ^ 2 + 1)))) :
    ∃ δ > 0, ∀ eps, 0 < eps → eps < δ →
      cEps c eps ≠ 0 ∧
        |uIn| < (curveCoeffEps c Lambda eps) ^
          (-(1 / ((cEps c eps) ^ 2 + 1))) := by
  have hcAt : ContinuousAt (fun eps : ℝ => cEps c eps) 0 := by
    unfold cEps
    fun_prop
  have hc0 : cEps c 0 = c := by simp [cEps]
  have hcNZ : cEps c 0 ≠ 0 := by simpa [cEps] using hc
  have hSqAt : ContinuousAt (fun eps : ℝ => (cEps c eps) ^ 2) 0 := hcAt.pow 2
  have hSq0 : (cEps c 0) ^ 2 ≠ 0 := pow_ne_zero 2 hcNZ
  have hDenAt : ContinuousAt (fun eps : ℝ => 2 * (cEps c eps) ^ 2) 0 :=
    continuousAt_const.mul hSqAt
  have hDen0 : 2 * (cEps c 0) ^ 2 ≠ 0 := by positivity
  have hInvDenAt : ContinuousAt (fun eps : ℝ => 1 / (2 * (cEps c eps) ^ 2)) 0 := by
    convert hDenAt.inv₀ hDen0 using 1; ext eps; simp [one_div]
  have hzAt : ContinuousAt (fun eps : ℝ => zEps c eps) 0 := by
    change ContinuousAt (fun eps : ℝ => (-2 : ℝ) - 1 / (2 * (cEps c eps) ^ 2)) 0
    exact continuousAt_const.sub hInvDenAt
  have hInvSqAt : ContinuousAt (fun eps : ℝ => 1 / (cEps c eps) ^ 2) 0 := by
    convert hSqAt.inv₀ hSq0 using 1; ext eps; simp [one_div]
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have hrpow4At : ContinuousAt (fun eps : ℝ => Real.rpow 4 (zEps c eps)) 0 :=
    (show ContinuousAt (fun _ : ℝ => (4 : ℝ)) 0 from continuousAt_const).rpow hzAt
      (Or.inl h4)
  have hLambdaAbs : |Lambda| ≠ 0 := abs_ne_zero.mpr hLambda.ne
  have hrpowLambdaAt :
      ContinuousAt (fun eps : ℝ => Real.rpow |Lambda| (1 / (cEps c eps) ^ 2)) 0 :=
    (show ContinuousAt (fun _ : ℝ => |Lambda|) 0 from continuousAt_const).rpow hInvSqAt
      (Or.inl hLambdaAbs)
  have hKAt : ContinuousAt (fun eps : ℝ => curveCoeffEps c Lambda eps) 0 := by
    change ContinuousAt
      (fun eps : ℝ => Real.rpow 4 (zEps c eps) * Real.rpow |Lambda| (1 / (cEps c eps) ^ 2)) 0
    exact hrpow4At.mul hrpowLambdaAt
  have hQAt : ContinuousAt (fun eps : ℝ => (cEps c eps) ^ 2 + 1) 0 :=
    hSqAt.add continuousAt_const
  have hQ0 : (cEps c 0) ^ 2 + 1 ≠ 0 := by positivity
  have hExponentAt :
      ContinuousAt (fun eps : ℝ => -(1 / ((cEps c eps) ^ 2 + 1))) 0 := by
    convert (hQAt.inv₀ hQ0).neg using 1; ext eps; simp [one_div]
  have hK0 : 0 < curveCoeffEps c Lambda 0 := curveCoeffEps_pos hLambda
  have hThresholdAt :
    ContinuousAt
        (fun eps : ℝ => (curveCoeffEps c Lambda eps) ^
          (-(1 / ((cEps c eps) ^ 2 + 1)))) 0 :=
    hKAt.rpow hExponentAt (Or.inl (ne_of_gt hK0))
  have hAt : |uIn| <
      (curveCoeffEps c Lambda 0) ^ (-(1 / (c ^ 2 + 1))) := hBase
  have hAt' : |uIn| <
      (curveCoeffEps c Lambda 0) ^ (-(1 / ((cEps c 0) ^ 2 + 1))) := by
    simpa [hc0] using hAt
  have hCutoffEvent : ∀ᶠ eps : ℝ in nhds 0,
      |uIn| < (curveCoeffEps c Lambda eps) ^
        (-(1 / ((cEps c eps) ^ 2 + 1))) :=
    continuousAt_const.eventually_lt hThresholdAt hAt'
  have hNonzeroEvent : ∀ᶠ eps : ℝ in nhds 0, cEps c eps ≠ 0 :=
    hcAt.eventually_ne hcNZ
  obtain ⟨a, b, h0, hIoo⟩ := (hNonzeroEvent.and hCutoffEvent).exists_Ioo_subset
  refine ⟨b, h0.2, ?_⟩
  intro eps heps hsmall
  have hmem : eps ∈ Set.Ioo a b := ⟨lt_trans h0.1 heps, hsmall⟩
  exact hIoo hmem

/-- Graph node P:non-collapsing-data-definition#regions-decomposition
( F-07): the pointwise cutoff gives strict curve ordering
throughout the negative centre interval. -/
theorem vCurveEps_gt_u_onInterval {c Lambda eps uIn uEps : ℝ}
    (hLambda : Lambda < 0) (hc : cEps c eps ≠ 0) (huIn : uIn < 0)
    (huEps : uEps < 0)
    (hSmall : |uIn| < (curveCoeffEps c Lambda eps) ^
      (-(1 / ((cEps c eps) ^ 2 + 1)))) :
    ∀ u ∈ Set.Icc uIn uEps, vCurveEps c Lambda eps u > u := by
  intro u hu
  have hu0 : u < 0 := lt_of_le_of_lt hu.2 huEps
  have hAbs : |u| ≤ |uIn| := by
    rw [abs_of_neg hu0, abs_of_neg huIn]
    linarith [hu.1]
  exact (vCurveEps_gt_u_iff c Lambda eps u hLambda hc hu0).2 (lt_of_le_of_lt hAbs hSmall)

/-- Graph node P:non-collapsing-data-definition#regions-decomposition
(`main-2026-12-04.tex` L.2385-L.2390): the separating curve is negative on `u<0`. -/
theorem vCurveEps_neg (c Lambda eps u : ℝ) (hLambda : Lambda < 0)
    (hc : cEps c eps ≠ 0) (hu : u < 0) : vCurveEps c Lambda eps u < 0 := by
  have hK : 0 < curveCoeffEps c Lambda eps := curveCoeffEps_pos hLambda
  have hc2pos : 0 < (cEps c eps) ^ 2 := sq_pos_of_ne_zero hc
  have hq : 0 < alphaEps c eps / (cEps c eps) ^ 2 := by
    unfold alphaEps
    exact div_pos (mul_pos hc2pos (by positivity)) hc2pos
  have huAbs : 0 < |u| := abs_pos.mpr hu.ne
  have hpow : 0 < |u| ^ (1 + alphaEps c eps / (cEps c eps) ^ 2) :=
    Real.rpow_pos_of_pos huAbs _
  calc
    vCurveEps c Lambda eps u =
        -(curveCoeffEps c Lambda eps * |u| ^ (1 + alphaEps c eps / (cEps c eps) ^ 2)) := by
          unfold vCurveEps curveCoeffEps
          ring
    _ < 0 := neg_neg_of_pos (mul_pos hK hpow)

/-- Graph node P:non-collapsing-data-definition#regions-decomposition
(`main-2026-12-04.tex` L.2385-L.2390; F-07): the two strips
cover the interior triangle when `v_{C_ε}(u)>u`. -/
theorem interiorRegions_union {c Lambda eps uIn uEps : ℝ}
    (hLambda : Lambda < 0) (hc : cEps c eps ≠ 0)
    (huEps : uEps < 0)
    (hOrder : ∀ u ∈ Set.Icc uIn uEps, vCurveEps c Lambda eps u > u) :
    regionIEps uIn uEps c Lambda eps ∪ regionIIEps uIn uEps c Lambda eps =
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ p.1 ≤ p.2 ∧ p.2 ≤ 0} := by
  ext p
  constructor
  · rintro (⟨hu0, hu1, huv, hvc⟩ | ⟨hu0, hu1, hcv, hv0⟩)
    · refine ⟨hu0, hu1, huv, le_of_lt ?_⟩
      have hu : p.1 < 0 := lt_of_le_of_lt hu1 huEps
      exact lt_of_le_of_lt hvc (vCurveEps_neg c Lambda eps p.1 hLambda hc hu)
    · refine ⟨hu0, hu1, ?_, hv0⟩
      have horder := hOrder p.1 ⟨hu0, hu1⟩
      exact (lt_of_lt_of_le horder hcv).le
  · rintro ⟨hu0, hu1, huv, hv0⟩
    rcases le_total p.2 (vCurveEps c Lambda eps p.1) with h | h
    · exact Or.inl ⟨hu0, hu1, huv, h⟩
    · exact Or.inr ⟨hu0, hu1, h, hv0⟩

/-- Graph node P:non-collapsing-data-definition#regions-decomposition
( F-07): the explicit cutoff implies the interior union identity. -/
theorem interiorRegions_union_of_smallness {c Lambda eps uIn uEps : ℝ}
    (hLambda : Lambda < 0) (hc : cEps c eps ≠ 0) (huIn : uIn < 0)
    (huEps : uEps < 0)
    (hSmall : |uIn| < (curveCoeffEps c Lambda eps) ^
      (-(1 / ((cEps c eps) ^ 2 + 1)))) :
    regionIEps uIn uEps c Lambda eps ∪ regionIIEps uIn uEps c Lambda eps =
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ p.1 ≤ p.2 ∧ p.2 ≤ 0} := by
  apply interiorRegions_union hLambda hc huEps
  exact vCurveEps_gt_u_onInterval hLambda hc huIn huEps hSmall

/-- Graph node P:non-collapsing-data-definition#regions-decomposition
( F-07): a strict background cutoff yields an epsilon range
on which the two interior regions form the source triangle. -/
theorem exists_smallEps_interiorUnion {c Lambda uIn uEps : ℝ}
    (hLambda : Lambda < 0) (hc : c ≠ 0) (huIn : uIn < 0) (huEps : uEps < 0)
    (hBase : |uIn| < (curveCoeffEps c Lambda 0) ^ (-(1 / (c ^ 2 + 1)))) :
    ∃ δ > 0, ∀ eps, 0 < eps → eps < δ →
      regionIEps uIn uEps c Lambda eps ∪ regionIIEps uIn uEps c Lambda eps =
        {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ p.1 ≤ p.2 ∧ p.2 ≤ 0} := by
  obtain ⟨δ, hδ, hcut⟩ := exists_smallEps_orderCutoff hLambda hc hBase
  refine ⟨δ, hδ, ?_⟩
  intro eps heps hlt
  obtain ⟨hcEps, hSmall⟩ := hcut eps heps hlt
  exact interiorRegions_union_of_smallness hLambda hcEps huIn huEps hSmall

/-- Graph node P:non-collapsing-data-definition#regions-decomposition
(`main-2026-12-04.tex` L.2390-L.2392): the two epsilon strips meet exactly
on the separating curve under the same ordering condition as their union. -/
theorem interiorRegions_intersection {c Lambda eps uIn uEps : ℝ}
    (hLambda : Lambda < 0) (hc : cEps c eps ≠ 0)
    (huEps : uEps < 0)
    (hOrder : ∀ u ∈ Set.Icc uIn uEps, vCurveEps c Lambda eps u > u) :
    regionIEps uIn uEps c Lambda eps ∩ regionIIEps uIn uEps c Lambda eps =
      curveEps uIn uEps c Lambda eps := by
  ext p
  constructor
  · rintro ⟨⟨hu0, hu1, huv, hvc⟩, ⟨_, _, hcv, _⟩⟩
    have hEq : p.2 = vCurveEps c Lambda eps p.1 := le_antisymm hvc hcv
    exact ⟨hu0, hu1, hEq⟩
  · rintro ⟨hu0, hu1, hEq⟩
    have hu : p.1 < 0 := lt_of_le_of_lt hu1 huEps
    have hOrderU := hOrder p.1 ⟨hu0, hu1⟩
    have hCurveNeg := vCurveEps_neg c Lambda eps p.1 hLambda hc hu
    refine ⟨?_, ?_⟩
    · refine ⟨hu0, hu1, ?_, hEq.le⟩
      rw [hEq]
      exact hOrderU.le
    · refine ⟨hu0, hu1, hEq.ge, ?_⟩
      rw [hEq]
      exact hCurveNeg.le

end NCData
end CriticalCollapse
