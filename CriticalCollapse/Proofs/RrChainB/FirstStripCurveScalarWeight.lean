module

public import CriticalCollapse.Proofs.GarfExact.Exact

@[expose] public section

namespace CriticalCollapse.RrChainB

/-- RR-64-B1 (B1-φ), RR64B-CLOSE §4.1. The matching scalar jet
and radius comparison give the outgoing flux weight after the real
power change of coordinate. -/
theorem rr64B1_curveScalarPowerWeight {c u v r f A M : ℝ}
    (hu : u < 0) (hv : v < 0) (huv : u ≤ v) (hU : |u| ≤ 1)
    (hc : |c| ≤ 1) (ha : c^2 < 1) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hM' : (1-c^2)⁻¹ ≤ M) (hr : r ≤ |u|)
    (hf : |f-GarfExact.phiV c (u,v)| ≤ A*|u|^(1-c^2*(c^2+1))) :
    let b := 1-c^2
    let m := 1/(2*b)
    let V := -(-v)^b
    |Real.sqrt r*((b⁻¹*|v|^(c^2))*f)| ≤ M*(1+A)*|V|^(m-1) := by
  intro b m V
  let U := |u|
  let Y := |v|
  let Z := Real.sqrt U*Real.sqrt Y
  have hUp : 0 < U := abs_pos.mpr hu.ne
  have hYp : 0 < Y := abs_pos.mpr hv.ne
  have hb : 0 < b := sub_pos.mpr ha
  have hYU : Y ≤ U := by dsimp only [U,Y]; rw [abs_of_neg hv,abs_of_neg hu]; linarith
  have hZ : 0 < Z := mul_pos (Real.sqrt_pos.2 hUp) (Real.sqrt_pos.2 hYp)
  have hZu : Z ≤ U := by
    calc
      Z ≤ Real.sqrt U*Real.sqrt U :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hYU) (Real.sqrt_nonneg _)
      _ = U := Real.mul_self_sqrt hUp.le
  have hG : GarfExact.phiV c (u,v) = c/(Y+Z) := by
    unfold GarfExact.phiV GarfExact.a GarfExact.b
    change c/(Real.sqrt (-v)*(Real.sqrt (-u)+Real.sqrt (-v))) = _
    dsimp only [Z,U,Y]
    rw [abs_of_neg hu,abs_of_neg hv,mul_add,Real.mul_self_sqrt (neg_nonneg.mpr hv.le)]
    congr 1
    ring
  have hG' : Z*|GarfExact.phiV c (u,v)| ≤ 1 := by
    rw [hG,abs_div,abs_of_pos (add_pos hYp hZ),← mul_div_assoc]
    apply (div_le_iff₀ (add_pos hYp hZ)).2
    rw [one_mul]
    exact
      ((mul_le_of_le_one_right hZ.le hc).trans (le_add_of_nonneg_left hYp.le))
  have hα : 0 ≤ 2-c^2*(c^2+1) := by
    have := mul_nonneg (sub_nonneg.mpr ha.le) (show 0 ≤ c^2+2 by positivity)
    nlinarith
  have hF : Z*|f| ≤ 1+A := by
    have hDiff : Z*|f-GarfExact.phiV c (u,v)| ≤ A := by
      calc
        _ ≤ U*(A*U^(1-c^2*(c^2+1))) := mul_le_mul hZu hf (abs_nonneg _) hUp.le
        _ = A*U^(2-c^2*(c^2+1)) := by
          rw [show U*(A*U^(1-c^2*(c^2+1))) = A*(U*U^(1-c^2*(c^2+1))) by ring,
            show U*U^(1-c^2*(c^2+1)) = U^(1:ℝ)*U^(1-c^2*(c^2+1)) by rw [Real.rpow_one],
            ← Real.rpow_add hUp]
          congr 2
          ring
        _ ≤ A := mul_le_of_le_one_right hA (Real.rpow_le_one hUp.le hU hα)
    have hTri := abs_add_le (f-GarfExact.phiV c (u,v)) (GarfExact.phiV c (u,v))
    rw [sub_add_cancel] at hTri
    exact (mul_le_mul_of_nonneg_left hTri hZ.le).trans (by rw [mul_add]; linarith)
  have hRoot : Real.sqrt Y*Real.sqrt r*|f| ≤ 1+A := by
    apply le_trans _ hF
    rw [show Z*|f| = Real.sqrt Y*Real.sqrt U*|f| by dsimp [Z]; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _)) (abs_nonneg _)
  have hScale : |V|^(m-1)*Real.sqrt Y = Y^(c^2) := by
    have hV : |V| = Y^b := by
      dsimp only [V,Y]
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hv.le) _),abs_of_neg hv]
    rw [hV,← Real.rpow_mul hYp.le,Real.sqrt_eq_rpow,← Real.rpow_add hYp]
    congr 1
    dsimp only [m,b]
    field_simp [show 1-c^2 ≠ 0 from hb.ne']
    ring
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hb.le) (Real.rpow_nonneg hYp.le _)), ← hScale]
  calc
    _ = (b⁻¹*|V|^(m-1))*(Real.sqrt Y*Real.sqrt r*|f|) := by ring
    _ ≤ (M*|V|^(m-1))*(1+A) := mul_le_mul
      (mul_le_mul_of_nonneg_right hM' (by positivity)) hRoot (by positivity) (by positivity)
    _ = _ := by ring

end CriticalCollapse.RrChainB
