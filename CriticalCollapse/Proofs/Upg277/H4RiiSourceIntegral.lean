module

public import CriticalCollapse.Proofs.Upg277.H4RiiFixedCone

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory

/-- Graph node H4-RII#exponent-bookkeeping, finite-sum integration
: on a positive U interval the displayed source
monomial sum integrates term by term, with V and the curve endpoint W fixed. -/
theorem h4Rii_integral_monomial_sum (L : List (ℝ × ℝ × ℝ))
    {U W V : ℝ} (hW : 0 < W) (hWU : W ≤ U) :
    (∫ x in W..U, (L.map (fun m => V^m.2.1*W^m.2.2*x^m.1)).sum) =
      (L.map (fun m => V^m.2.1*W^m.2.2*(∫ x in W..U, x^m.1))).sum := by
  have hc (m : ℝ × ℝ × ℝ) : ContinuousOn (fun x : ℝ => V^m.2.1*W^m.2.2*x^m.1) (Icc W U) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun x hx => Or.inl ((hW.trans_le hx.1).ne')))
  have hs (K : List (ℝ × ℝ × ℝ)) :
      ContinuousOn (fun x : ℝ => (K.map (fun m => V^m.2.1*W^m.2.2*x^m.1)).sum) (Icc W U) := by
    induction K with
    | nil => simpa only [List.map_nil,List.sum_nil] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc W U))
    | cons m K ih =>
      simp only [List.map_cons,List.sum_cons]
      exact fun x hx => (hc m x hx).add (ih x hx)
  induction L with
  | nil => simp
  | cons m L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [intervalIntegral.integral_add ((hc m).intervalIntegrable_of_Icc hWU)
      ((hs L).intervalIntegrable_of_Icc hWU),intervalIntegral.integral_const_mul,ih]

/-- Graph node H4-RII#exponent-bookkeeping, comparison step
: a continuous source dominated by the displayed
monomial sum satisfies the separated integral bound. This numerical helper
isolates the remaining physical H4-TRANS/MIX majorant; it is not the node root.
Its coefficient is chosen before U,W,V and the actual source function. -/
theorem h4Rii_source_integral_of_monomial_majorant (n c0 C0 : ℝ)
    (hn : 4 ≤ n) (hc0 : 0 < c0) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U W V : ℝ) (q : ℝ → ℝ),
      0 < V → V ≤ 1 → c0*V^(4*n^2/(6*n-1)) ≤ W → W ≤ U →
      ContinuousOn q (Icc W U) →
      (∀ x ∈ Icc W U, |q x| ≤ C0*((h4RiiMonomials n).map
        (fun m => V^m.2.1*W^m.2.2*x^m.1)).sum) →
      (∫ x in W..U, |q x|) ≤ C*(((h4RiiMonomials n).map
        (fun m => if 0 < m.1+1 then U^(m.1+1) else 1)).sum+V^(h4RiiBeta n)) := by
  obtain ⟨C,hC,hbound⟩ := h4Rii_monomial_sum_bound n c0 hn hc0
  refine ⟨(C0+1)*C,by positivity,?_⟩
  intro U W V q hV hV1 hcurve hWU hq hmajor
  have hW : 0 < W := (show 0 < c0*V^(4*n^2/(6*n-1)) by positivity).trans_le hcurve
  have hU : 0 < U := hW.trans_le hWU
  let L := h4RiiMonomials n
  have hs (K : List (ℝ × ℝ × ℝ)) :
      ContinuousOn (fun x : ℝ => (K.map (fun m => V^m.2.1*W^m.2.2*x^m.1)).sum) (Icc W U) := by
    induction K with
    | nil => simpa only [List.map_nil,List.sum_nil] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc W U))
    | cons m K ih =>
      have hm : ContinuousOn (fun x : ℝ => V^m.2.1*W^m.2.2*x^m.1) (Icc W U) :=
        continuousOn_const.mul (continuousOn_id.rpow_const (fun x hx => Or.inl ((hW.trans_le hx.1).ne')))
      simp only [List.map_cons,List.sum_cons]
      exact fun x hx => (hm x hx).add (ih x hx)
  have hsc : ContinuousOn (fun x : ℝ => C0*(L.map (fun m => V^m.2.1*W^m.2.2*x^m.1)).sum) (Icc W U) :=
    fun x hx => continuousWithinAt_const.mul (hs L x hx)
  have hi := intervalIntegral.integral_mono_on (μ := volume) hWU
    (hq.abs.intervalIntegrable_of_Icc hWU)
    (hsc.intervalIntegrable_of_Icc hWU) hmajor
  rw [intervalIntegral.integral_const_mul,h4Rii_integral_monomial_sum L hW hWU] at hi
  have hb := hbound U W V hV hV1 hcurve hWU
  have hK : 0 ≤ (L.map (fun m => if 0 < m.1+1 then U^(m.1+1) else 1)).sum :=
    List.sum_nonneg (fun x hx => by
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp hx
      split_ifs <;> positivity)
  calc _ ≤ C0*(L.map (fun m => V^m.2.1*W^m.2.2*(∫ x in W..U, x^m.1))).sum := hi
       _ ≤ C0*(C*((L.map (fun m => if 0 < m.1+1 then U^(m.1+1) else 1)).sum+V^(h4RiiBeta n))) :=
         mul_le_mul_of_nonneg_left hb hC0
       _ ≤ ((C0+1)*C)*((L.map (fun m => if 0 < m.1+1 then U^(m.1+1) else 1)).sum+V^(h4RiiBeta n)) := by
         nlinarith only [mul_nonneg hC.le (add_nonneg hK (Real.rpow_nonneg hV.le (h4RiiBeta n)))]

/-- Graph node H4-RII#exponent-bookkeeping, physical outgoing coordinate
(52–69): the positive-coordinate estimate is the
actual oriented u' integral on [-U,-W]. The remaining physical premise is
exactly a monomial majorant for the continuous commuted source. -/
theorem h4Rii_physical_integral_of_monomial_majorant (n c0 C0 : ℝ)
    (hn : 4 ≤ n) (hc0 : 0 < c0) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U W V : ℝ) (q : ℝ → ℝ),
      0 < V → V ≤ 1 → c0*V^(4*n^2/(6*n-1)) ≤ W → W ≤ U →
      ContinuousOn q (Icc (-U) (-W)) →
      (∀ x ∈ Icc (-U) (-W), |q x| ≤ C0*((h4RiiMonomials n).map
        (fun m => V^m.2.1*W^m.2.2*|x|^m.1)).sum) →
      (∫ x in (-U)..(-W), |q x|) ≤ C*(((h4RiiMonomials n).map
        (fun m => if 0 < m.1+1 then U^(m.1+1) else 1)).sum+V^(h4RiiBeta n)) := by
  obtain ⟨C,hC,hbound⟩ := h4Rii_source_integral_of_monomial_majorant n c0 C0 hn hc0 hC0
  refine ⟨C,hC,?_⟩
  intro U W V q hV hV1 hcurve hWU hq hmajor
  have hW : 0 < W := (show 0 < c0*V^(4*n^2/(6*n-1)) by positivity).trans_le hcurve
  have hmap : MapsTo (fun x : ℝ => -x) (Icc W U) (Icc (-U) (-W)) :=
    fun x hx => ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩
  have hq' : ContinuousOn (fun x => q (-x)) (Icc W U) :=
    hq.comp continuous_neg.continuousOn hmap
  have hm : ∀ x ∈ Icc W U, |q (-x)| ≤ C0*((h4RiiMonomials n).map
      (fun m => V^m.2.1*W^m.2.2*x^m.1)).sum := by
    intro x hx
    simpa only [abs_neg,abs_of_pos (hW.trans_le hx.1)] using hmajor (-x) (hmap hx)
  have hh := hbound U W V (fun x => q (-x)) hV hV1 hcurve hWU hq' hm
  rw [intervalIntegral.integral_comp_neg (f := fun x => |q x|)] at hh
  exact hh

end CriticalCollapse.Upg277
