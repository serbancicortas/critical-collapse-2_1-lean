module

public import CriticalCollapse.Proofs.Rij276.SourceGeometry
public import CriticalCollapse.Proofs.Ri211.PowerKernels

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Ri211 Riabc272 GarfExact

/-- Graph node RR-63A-C1, final incoming lapse weight in clause 6.6
(RR-63A-CLOSE L236–239): the defining Region I boundary and the exact
identity delta=1-(d+1)(d-1/2) give the source K^(1/2-d) coefficient. -/
theorem rr63aC1_lapse_weight {d K uIn : ℝ} (hd : 1/2 ≤ d) (hK : 0 < K)
    {p : ℝ × ℝ} (hp : p ∈ regionK d K uIn) :
    |p.1| *(|p.1|/|p.2|)^d ≤ K^(1/2-d)*|p.1|^((1-d)*(3+2*d)/2)*Real.sqrt (|p.1|/|p.2|) := by
  let U := |p.1|
  let V := |p.2|
  let e := d-1/2
  let δ := (1-d)*(3+2*d)/2
  have hU : 0 < U := abs_pos.mpr hp.2.1.ne
  have hv := (regionK_subset_D0 hK hp).2
  have hV : 0 < V := abs_pos.mpr hv.ne
  have he : 0 ≤ e := by dsimp [e]; linarith only [hd]
  have hbase : K*U^(d+2) ≤ V := by
    dsimp [V,U]
    rw [abs_of_neg hv]
    linarith only [hp.2.2.2]
  have hb := Real.rpow_le_rpow (by positivity : 0 ≤ K*U^(d+2)) hbase he
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hU.le _),← Real.rpow_mul hU.le] at hb
  have hm := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ K^(-e)*U^(δ+1/2)*V^(-d) by positivity)
  have hleft : (K^(-e)*U^(δ+1/2)*V^(-d))*(K^e*U^((d+2)*e)) = U^(d+1)*V^(-d) := by
    calc
      _ = (K^(-e)*K^e)*(U^(δ+1/2)*U^((d+2)*e))*V^(-d) := by ring
      _ = _ := by
        rw [← Real.rpow_add hK,← Real.rpow_add hU]
        have hex : δ+1/2+(d+2)*e = d+1 := by dsimp [δ,e]; ring
        simp only [neg_add_cancel,Real.rpow_zero,one_mul,hex]
  have hright : (K^(-e)*U^(δ+1/2)*V^(-d))*V^e = K^(-e)*U^(δ+1/2)*V^(-(1:ℝ)/2) := by
    rw [mul_assoc,← Real.rpow_add hV]
    congr 2
    dsimp [e]
    ring
  rw [hleft,hright] at hm
  have hL : U*(U/V)^d = U^(d+1)*V^(-d) := by
    rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv,← Real.rpow_neg hV.le]
    calc
      _ = (U^d*U)*V^(-d) := by ring
      _ = _ := by
        have hh := (Real.rpow_add hU d 1).symm
        simpa only [Real.rpow_one] using congrArg (fun z => z*V^(-d)) hh
  have hR : K^(1/2-d)*U^δ*Real.sqrt (U/V) = K^(-e)*U^(δ+1/2)*V^(-(1:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,Real.div_rpow hU.le hV.le,
      div_eq_mul_inv (U^((1:ℝ)/2)) (V^((1:ℝ)/2)),← Real.rpow_neg hV.le]
    have heq : 1/2-d = -e := by dsimp [e]; ring
    rw [heq]
    calc
      _ = K^(-e)*(U^δ*U^((1:ℝ)/2))*V^(-((1:ℝ)/2)) := by ring
      _ = _ := by rw [← Real.rpow_add hU]; congr 2; ring
  change U*(U/V)^d ≤ K^(1/2-d)*U^δ*Real.sqrt (U/V)
  rw [hL,hR]
  exact hm

end CriticalCollapse.Rij276
