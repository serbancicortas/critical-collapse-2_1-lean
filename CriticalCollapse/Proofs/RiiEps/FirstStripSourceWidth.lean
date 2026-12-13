module

public import CriticalCollapse.Proofs.RiiEps.FirstStripDomain
public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Elem Rrx294

/-- Graph node RIIE1-BD (RIIE1-CLOSE §6.2): the literal first strip
has the width in the integer-n chart used by the Bondi product estimates.
The exponent shift from the perturbed matching curve is uniform down
to the source future cone by RR-P1. -/
theorem first_strip_source_width (n : ℕ) (hn : 4 ≤ n) {L : ℝ} (hL : L < 0) :
    ∃ K ≥ 1, ∃ U0 > 0, U0 ≤ 1 ∧
    ∀ eps uIn : ℝ, 0 < eps → eps ≤ 1/16 → uIn ∈ Ico (-U0) 0 →
      ∀ p ∈ firstStripSourceDomain n L uIn eps,
        p.1 < 0 ∧ p.2 < 0 ∧ |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧
        |p.2| ≤ K*|p.1|^((1-1/(2*(n : ℝ))+2)/(2*(n : ℝ))) := by
  let a := (b0c n)^2
  let q := 1/(2*(n : ℝ))
  let b := (a+2)*q
  let M := max 1 (|L|^2)
  let K := 2*M
  have hM1 : 1 ≤ M := le_max_left _ _
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hq : 0 < q := by dsimp [q]; positivity
  have hq8 : q ≤ 1/8 := by dsimp [q]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hb : 0 < b := mul_pos (by dsimp [a]; positivity) hq
  let U0 := (1/K)^(1/b)
  have hbase : 0 < 1/K := by positivity
  have hU0 : 0 < U0 := Real.rpow_pos_of_pos hbase _
  have hU01 : U0 ≤ 1 :=
    Real.rpow_le_one hbase.le ((div_le_one hK0).mpr hK1) (by positivity)
  have hbU : U0^b = 1/K := by
    dsimp [U0]
    rw [← Real.rpow_mul hbase.le,one_div_mul_cancel hb.ne',Real.rpow_one]
  refine ⟨K,hK1,U0,hU0,hU01,?_⟩
  intro eps uIn he he16 hu p hp
  have hu0 : p.1 < 0 := hp.2.1.trans_lt (uEps_neg he)
  have hv0 : p.2 < 0 := hp.2.2.2.trans_lt (source_strip_endpoint_bound n hn hL he he16).1
  let U := |p.1|
  have hU : 0 < U := abs_pos.mpr hu0.ne
  have hUU : U ≤ U0 := by
    dsimp [U]
    rw [abs_of_neg hu0]
    linarith only [hp.1,hu.1]
  have hU1 := hUU.trans hU01
  have hT : |uEps eps| ≤ U := by
    dsimp [U]
    rw [abs_of_neg (uEps_neg he),abs_of_neg hu0]
    exact neg_le_neg hp.2.1
  let cE := (1-eps)*b0c n
  let aE := cE^2
  let B := (4 : ℝ)^(-2-1/(2*aE))*|L|^(1/aE)
  obtain ⟨_,hB,hBM⟩ := perturbed_curve_parameters n hn hL he he16
  change 0 < B at hB
  change B ≤ M at hBM
  have hBq : B^q ≤ M := calc
    _ ≤ M^q := Real.rpow_le_rpow hB.le hBM hq.le
    _ ≤ M^((1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    _ = M := Real.rpow_one _
  have hcE : 0 < cE := mul_pos (by linarith) (b0Par_c_pos n hn)
  have hcurve : |vCurve cE L p.1| = B*U^(aE+2) := by
    have hexp : 1+alphaC cE/cE^2 = aE+2 := by
      rw [alphaC,mul_div_cancel_left₀ _ (sq_pos_of_pos hcE).ne']
      dsimp [aE]
      ring
    unfold vCurve
    change |- (B * U^(1+alphaC cE/cE^2))| = _
    rw [hexp,abs_neg,abs_of_pos (mul_pos hB (Real.rpow_pos_of_pos hU _))]
  let d := (eps-2)*a*q
  have ha : 0 ≤ a := sq_nonneg _
  have ha1 : a ≤ 1 := (b0Par_c_sq_mem n hn).1.2.le
  have hd : |d| ≤ 1 := by
    have hneg : d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha) hq.le
    rw [abs_of_nonpos hneg]
    calc
      -d = (2-eps)*a*q := by dsimp [d]; ring
      _ ≤ (2*1)*(1/8) := by gcongr <;> linarith
      _ ≤ 1 := by norm_num
  have hshift : U^(d*eps) ≤ 2 :=
    (rrP_powerWidth he hT hU1 d).2.trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hd).trans_eq (Real.rpow_one 2))
  have hpower : (aE+2)*q = b+d*eps := by dsimp [aE,cE,b,d,a]; ring
  have hW : |p.2| ≤ K*U^b := calc
    |p.2| ≤ |vCurve cE L p.1|^q := by
      rw [abs_of_neg hv0]
      simpa only [B0.b0Vchart,neg_neg] using neg_le_neg hp.2.2.1
    _ = B^q*(U^b * U^(d*eps)) := by
      rw [hcurve,Real.mul_rpow hB.le (by positivity),← Real.rpow_mul hU.le,
        hpower,Real.rpow_add hU]
    _ ≤ M*(U^b*2) := mul_le_mul hBq
      (mul_le_mul_of_nonneg_left hshift (by positivity)) (by positivity)
      ((by norm_num : (0 : ℝ) ≤ 1).trans hM1)
    _ = K*U^b := by dsimp [K]; ring
  have hW1 : |p.2| ≤ 1 := calc
    _ ≤ K*U^b := hW
    _ ≤ K*U0^b := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hU.le hUU hb.le) hK0.le
    _ = 1 := by rw [hbU, mul_one_div_cancel hK0.ne']
  have hExp : b = (1-1/(2*(n : ℝ))+2)/(2*(n : ℝ)) := by
    dsimp [b,q,a]
    rw [b0Par_c_sq n hn]
    ring
  rw [hExp] at hW
  exact ⟨hu0,hv0,hU1,hW1,hW⟩

end CriticalCollapse.RiiEps
