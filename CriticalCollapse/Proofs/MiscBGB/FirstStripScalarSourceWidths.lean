module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripVerticalGeometry
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarIncoming

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem NCData

/-- IIF-PHI width conversion (II-F-CLOSE section 4.5, (4.5.3)).
The source upper bound for |V| also bounds |V|^n, with the exact
half exponent used in both incoming bulk integrals. -/
theorem firstStrip_width_half_power {n : ℕ} (hn : 1 ≤ n)
    {Z U w a : ℝ} (hw : 0 ≤ w) (hU : 0 ≤ U)
    (hWidth : w ≤ Z * U ^ ((a+2)/(2*(n:ℝ)))) :
    w ^ n ≤ Z ^ n * U ^ ((a+2)/2) := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  calc
    _ ≤ (Z * U ^ ((a+2)/(2*(n:ℝ)))) ^ n := pow_le_pow_left₀ hw hWidth _
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast hU]
      congr 2
      field_simp

/-- IIF-PHI matching logarithm (II-F-CLOSE section 4.5, (4.5.2)).
The literal matching-curve equation converts its incoming logarithm
to the outgoing logarithm. Only the uniform upper coefficient is
needed; no new matching-data assumption is imposed. -/
theorem firstStrip_matching_log_from_curve
    {n : ℕ} (hn : 1 ≤ n) {c Lambda eps u v M : ℝ}
    (hc : cEps c eps ≠ 0) (hu : u < 0) (hu1 : |u| ≤ 1)
    (hv : v < 0) (hV1 : |B0.b0Vchart n v| ≤ 1)
    (hK : 0 < curveCoeffEps c Lambda eps)
    (hM : 1 ≤ M) (hKM : curveCoeffEps c Lambda eps ≤ M)
    (hCurve : vCurveEps c Lambda eps u = v) :
    1 + Real.log (1/|u|) ≤
      (1 + Real.log M + 2*(n:ℝ)) *
        (1 + Real.log (1/|B0.b0Vchart n v|)) := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hU := abs_pos.mpr hu.ne
  have hV := abs_pos.mpr hv.ne
  have hW := abs_pos.mpr (B0.b0Vchart_neg (n := n) hv).ne
  have hlogU : 0 ≤ Real.log (1/|u|) :=
    Real.log_nonneg ((one_le_div hU).2 hu1)
  have hlogW : 0 ≤ Real.log (1/|B0.b0Vchart n v|) :=
    Real.log_nonneg ((one_le_div hW).2 hV1)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hlogK : Real.log (curveCoeffEps c Lambda eps) ≤ Real.log M :=
    Real.log_le_log hK hKM
  have hraw : |v| = curveCoeffEps c Lambda eps * |u| ^ ((cEps c eps)^2+2) := by
    rw [← hCurve,epsilon_curve_monomial hc,abs_neg,abs_of_nonneg (by positivity)]
  have hchart : (2*(n:ℝ)) * Real.log (1/|B0.b0Vchart n v|) = -Real.log |v| := by
    change (2*(n:ℝ)) * Real.log (1/|-(|v|^(1/(2*(n:ℝ))))|) = _
    rw [abs_neg,abs_of_nonneg (by positivity),one_div,Real.log_inv,Real.log_rpow hV]
    field_simp
  have hlogEq : ((cEps c eps)^2+2) * Real.log (1/|u|) =
      Real.log (curveCoeffEps c Lambda eps) +
        (2*(n:ℝ)) * Real.log (1/|B0.b0Vchart n v|) := by
    rw [hchart,hraw,Real.log_mul hK.ne' (Real.rpow_pos_of_pos hU _).ne',
      Real.log_rpow hU,one_div,Real.log_inv]
    ring
  have hIncoming : Real.log (1/|u|) ≤ Real.log M +
      (2*(n:ℝ)) * Real.log (1/|B0.b0Vchart n v|) := by
    nlinarith only [hlogEq,hlogK,hlogU,
      mul_nonneg (sq_nonneg (cEps c eps)) hlogU]
  have hExtra : 0 ≤ (1+Real.log M) * Real.log (1/|B0.b0Vchart n v|) := by positivity
  have hnR : (0:ℝ) ≤ n := by positivity
  nlinarith only [hIncoming,hExtra,hnR]

/-- IIF-PHI actual incoming widths (II-F-CLOSE section 4.5).
Both upper and lower endpoint bulk inequalities and the comparison
of matching logarithms follow uniformly from the selected source
curve. Constants and cutoffs precede epsilon, cone and observation.
The full reflected segment remains in the actual first strip. -/
theorem iifPhi_actual_incoming_geometry {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ U E Z H : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < E ∧ E ≤ 1/16 ∧
      0 < Z ∧ 0 < H ∧
      ∀ eps uIn u v : ℝ, 0 < eps → eps ≤ E → uIn ∈ Ico (-U) 0 →
        u ∈ Icc uIn (Elem.uEps eps) →
        vCurveEps (b0c n) Lambda eps u ≤ v →
        v ≤ vCurveEps (b0c n) Lambda eps (Elem.uEps eps) →
        let uC := uCurve (cEps (b0c n) eps) Lambda v
        let V := B0.b0Vchart n v
        let s := |uC|
        let t := |u|
        let W := |V| ^ (n-1)
        let Y := |V| ^ (2*n-1)
        let G := (b0c n^2+2)/2
        0 < s ∧ s ≤ t ∧ t ≤ 1 ∧ 0 < |V| ∧ |V| ≤ 1 ∧
        Y ≤ W*Z*t^G ∧ Y ≤ W*Z*s^G ∧
        1+Real.log (1/s) ≤ H*(1+Real.log (1/|V|)) ∧
        ∀ x ∈ Icc s t, (-x,V) ∈ firstStripCommonDomain n (b0c n) Lambda eps uIn := by
  have hc := b0Par_c_sq n hn
  obtain ⟨U,E,Z0,H0,L,hU,hU1,_,hE,hE16,_,_,_,HG⟩ :=
    firstStrip_actual_slice_geometry hn hLambda
  obtain ⟨Z1,hZ1,HZ1⟩ := firstStrip_uniform_source_width hn hc hLambda
  obtain ⟨M,hM,HM⟩ := epsilon_curve_coefficient_uniform hn hc hLambda
  let Z := Z1^n
  let H := 1+Real.log M+2*(n:ℝ)
  have hH : 0 < H := by
    have := Real.log_nonneg hM
    dsimp [H]
    positivity
  refine ⟨U,E,Z,H,hU,hU1,hE,hE16,by dsimp [Z]; positivity,hH,?_⟩
  intro eps uIn u v he heE huIn hu hvlo hvhi uC V s t W Y G
  have he16 := heE.trans hE16
  have hce : cEps (b0c n) eps ≠ 0 :=
    mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  obtain ⟨hUC,hUC0,hInv,_,hSeg⟩ :=
    firstStrip_vertical_segment (n := n) hLambda he hce hu hvlo hvhi
  have hu0 := hu.2.trans_lt (Elem.uEps_neg he)
  have hv0 := hvhi.trans_lt (vCurveEps_neg _ _ _ _ hLambda hce (Elem.uEps_neg he))
  have hGeom := HG eps uIn u v he heE huIn hu hvlo hvhi
  have ht : t ≤ 1 := hGeom.2.1
  have hV1 : |V| ≤ 1 := hGeom.2.2.2.1.trans hGeom.2.2.2.2.1
  have hs : 0 < s := abs_pos.mpr hUC0.ne
  have hst : s ≤ t := by
    dsimp [s,t,uC]
    rw [abs_of_neg hUC0,abs_of_neg hu0]
    exact neg_le_neg hUC.1
  have hY : Y = W * |V|^n := by
    dsimp [Y,W]
    rw [← pow_add,show n-1+n = 2*n-1 by omega]
  have hPow (x : ℝ) (hx : x ≤ Elem.uEps eps)
      (hvc : vCurveEps (b0c n) Lambda eps x ≤ v) :
      |V|^n ≤ Z*|x|^G :=
    firstStrip_width_half_power (by omega) (abs_nonneg _) (abs_nonneg _)
      (HZ1 eps x v he he16 hx hv0 hvc)
  refine ⟨hs,hst,ht,hGeom.2.2.1,hV1,?_,?_,?_,?_⟩
  · rw [hY]
    convert mul_le_mul_of_nonneg_left (hPow u hu.2 hvlo) (by positivity : 0 ≤ W) using 1 <;> ring
  · rw [hY]
    convert mul_le_mul_of_nonneg_left (hPow uC hUC.2 hInv.le) (by positivity : 0 ≤ W) using 1 <;> ring
  · exact firstStrip_matching_log_from_curve (by omega) hce hUC0 (hst.trans ht)
      hv0 hV1 (HM eps he.le he16).1 hM (HM eps he.le he16).2 hInv
  · exact fun x hx => (hSeg x hx).1

end CriticalCollapse.MiscBGB
