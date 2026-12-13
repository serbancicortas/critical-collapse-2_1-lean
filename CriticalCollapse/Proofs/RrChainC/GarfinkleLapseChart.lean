module

public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GarfExact

/-- RR-F1-T2 and STRIP2-DT. The exact Garfinkle lapse in the negative
power chart has no residual logarithmic power of the outgoing coordinate
when (2mc^2=2m-1). This uses a real index (m), including the first
strip's perturbed index. -/
theorem rrF1T2_garfinkleChartLogLapse {u c m V : ℝ}
    (hu : u < 0) (hm : 0 < m) (hV : V < 0) (hc : 2*m*c^2 = 2*m-1)
    (hp : u ≤ -|V|^(2*m)) :
    Real.log (2*m*|V|^(2*m-1)*garfinkleOmega2 c (u,-|V|^(2*m))) =
      Real.log (2*m)+c^2*Real.log |u|-2*c^2*Real.log 4+
        4*c^2*Real.log (1+|V|^m*|u|^(-(1 : ℝ)/2)) := by
  let W := |V|
  let U := |u|
  let p : ℝ × ℝ := (u,-W^(2*m))
  let q := W^m*U^(-(1 : ℝ)/2)
  have hW : 0 < W := abs_pos.mpr hV.ne
  have hU : 0 < U := abs_pos.mpr hu.ne
  have hpow : 0 < W^(2*m) := Real.rpow_pos_of_pos hW _
  have hpD : p ∈ D0 := ⟨hp,neg_neg_of_pos hpow⟩
  obtain ⟨ha,hb,_,_⟩ := garfExact_roots hpD
  have haEq : a p = U^((1 : ℝ)/2) := by
    simp only [a,p,U,abs_of_neg hu,Real.sqrt_eq_rpow]
  have hbEq : b p = W^m := by
    change Real.sqrt (-(-W^(2*m))) = _
    rw [neg_neg,Real.sqrt_eq_rpow,← Real.rpow_mul hW.le]
    congr 1
    ring
  have hab : b p/a p = q := by
    rw [haEq,hbEq,div_eq_mul_inv]
    dsimp only [q]
    rw [show (-1 : ℝ)/2 = -((1 : ℝ)/2) by ring,Real.rpow_neg hU.le]
  have hq : 0 < q := mul_pos (Real.rpow_pos_of_pos hW _) (Real.rpow_pos_of_pos hU _)
  have hbase : base p = (1+q)^2/(4*q) := by
    rw [← hab]
    unfold base
    field_simp
  change Real.log (2*m*W^(2*m-1)*garfinkleOmega2 c p) =
    Real.log (2*m)+c^2*Real.log U-2*c^2*Real.log 4+4*c^2*Real.log (1+q)
  rw [GarfProv.lapse_eq c hpD,Real.log_mul
    (mul_pos (by positivity : 0 < 2*m) (Real.rpow_pos_of_pos hW _)).ne'
    (garfExact_lapse_pos c p).1.ne',
    Real.log_mul (by positivity : (2*m) ≠ 0) (Real.rpow_pos_of_pos hW _).ne',
    Real.log_rpow hW,lapse,Real.log_exp,logLapse,hbase,
    Real.log_div (by positivity : (1+q)^2 ≠ 0) (by positivity : (4*q) ≠ 0),
    Real.log_pow,Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hq.ne']
  have hlogq : Real.log q = m*Real.log W+(-(1 : ℝ)/2)*Real.log U := by
    rw [show q = W^m*U^(-(1 : ℝ)/2) from rfl,
      Real.log_mul (Real.rpow_pos_of_pos hW _).ne' (Real.rpow_pos_of_pos hU _).ne',
      Real.log_rpow hW,Real.log_rpow hU]
  rw [hlogq]
  linear_combination -Real.log W * hc

/-- RR-F1-T2 and STRIP2-DT. Every positive-order jet of the normalized
Garfinkle log lapse on the negative source interval is the corresponding
jet of the scalar logarithmic factor times (4c^2). -/
theorem rrF1T2_garfinkleChartLapseJets {u c m : ℝ}
    (hu : u < 0) (hm : 0 < m) (hc : 2*m*c^2 = 2*m-1)
    {S : Set ℝ}
    (hneg : ∀ V ∈ S, V < 0 ∧ u ≤ -|V|^(2*m))
    {j : ℕ} (hj : 0 < j) {V : ℝ} (hV : V ∈ S) :
    iteratedDerivWithin j
        (fun x => Real.log (2*m*|x|^(2*m-1)*garfinkleOmega2 c (u,-|x|^(2*m)))) S V =
      4*c^2*iteratedDerivWithin j
        (fun x => Real.log (1+|x|^m*|u|^(-(1 : ℝ)/2))) S V := by
  let A := Real.log (2*m)+c^2*Real.log |u|-2*c^2*Real.log 4
  have he : EqOn
      (fun x => Real.log (2*m*|x|^(2*m-1)*garfinkleOmega2 c (u,-|x|^(2*m))))
      (fun x => A+4*c^2*Real.log (1+|x|^m*|u|^(-(1 : ℝ)/2))) S :=
    fun x hx => rrF1T2_garfinkleChartLogLapse hu hm (hneg x hx).1 hc (hneg x hx).2
  rw [iteratedDerivWithin_congr he hV]
  rw [iteratedDerivWithin_const_add hj,iteratedDerivWithin_const_mul_field]

end CriticalCollapse.RrChainC
