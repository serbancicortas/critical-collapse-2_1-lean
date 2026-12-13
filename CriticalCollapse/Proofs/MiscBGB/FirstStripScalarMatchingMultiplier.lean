module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripLogGeometry
public import CriticalCollapse.Proofs.MiscBGB.FirstStripMultiplier
public import CriticalCollapse.Proofs.Rrx294.LogPower

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem NCData

/-- IIF-PHI matching multiplier (II-F-CLOSE section 4.5, (4.5.1)).
On the literal perturbed matching curve, the source exponential
cutoff bounds the multiplier and its difference from one. The latter
retains epsilon times the incoming logarithm, as required by the
matching scalar datum. All coefficients precede epsilon and u. -/
theorem iifPhi_actual_matching_multiplier {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ U E M N : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < E ∧ E ≤ 1/16 ∧
      0 < M ∧ 0 < N ∧ ∀ eps u : ℝ,
        0 < eps → eps ≤ E → u ≤ Elem.uEps eps → |u| ≤ U →
        let V := B0.b0Vchart n (vCurveEps (b0c n) Lambda eps u)
        let mu := vEpsFactor n eps V
        0 < mu ∧ |mu| ≤ M ∧
          |mu-1| ≤ N*eps*(1+Real.log (1/|u|)) := by
  have hc := b0Par_c_sq n hn
  obtain ⟨U,hU,hU1,HU⟩ := epsilon_curve_sixth hn hc hLambda
  obtain ⟨E,hE,hE16,H,hH,HH⟩ := firstStrip_boundary_log hn hc hLambda
  let B := 4*(n:ℝ)*H
  let K := B*(1+Real.log 2)
  let M := Real.exp K
  let N := M*B
  have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hB : 0 < B := by dsimp [B]; positivity
  have hM : 0 < M := Real.exp_pos _
  refine ⟨U,E,M,N,hU,hU1,hE,hE16,hM,mul_pos hM hB,?_⟩
  intro eps u he heE hu huU V mu
  have he16 := heE.trans hE16
  have he1 : eps ≤ 1 := by linarith only [he16]
  have hu0 := hu.trans_lt (Elem.uEps_neg he)
  have hu1 : |u| ≤ 1 := huU.trans hU1
  have hc0 := (b0Par_c_pos n hn).ne'
  have hce : cEps (b0c n) eps ≠ 0 :=
    mul_ne_zero (by linarith only [he16]) hc0
  have hv := vCurveEps_neg (b0c n) Lambda eps u hLambda hce hu0
  have hV : V < 0 := B0.b0Vchart_neg hv
  have hSixth := HU eps u u he he16 huU ⟨le_rfl,hu⟩
  have hV1 : |V| ≤ 1 := by
    change |-(|vCurveEps (b0c n) Lambda eps u|^(1/(2*(n:ℝ))))| ≤ 1
    rw [abs_neg,abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one (abs_nonneg _) (by linarith only [hSixth,hu1]) (by positivity)
  have hLog := (HH eps u he.le heE hu0 hu1).2
  obtain ⟨hmu,hmuLog⟩ := iifR_vEpsFactor_log (by omega : 1 ≤ n) he.le he1 hV hV1
  change 0 < mu at hmu
  have hmuSharp : |Real.log mu| ≤ B*eps*(1+Real.log (1/|u|)) := by
    exact hmuLog.trans (by
      convert mul_le_mul_of_nonneg_left hLog (by positivity : 0 ≤ 4*(n:ℝ)*eps) using 1 <;> ring)
  have hmuBound : |Real.log mu| ≤ K := by
    apply hmuSharp.trans
    dsimp [K]
    convert mul_le_mul_of_nonneg_left (firstStrip_epsilon_log_scale he he1 hu) hB.le using 1 <;> ring
  have hmuM : mu ≤ M := by
    rw [← Real.exp_log hmu]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hmuBound)
  refine ⟨hmu,by simpa only [abs_of_pos hmu] using hmuM,?_⟩
  have hExp := Rrx294.rrP_exp_sub_one hmuBound
  rw [Real.exp_log hmu] at hExp
  calc
    _ ≤ Real.exp K * |Real.log mu| := hExp
    _ ≤ Real.exp K * (B*eps*(1+Real.log (1/|u|))) :=
      mul_le_mul_of_nonneg_left hmuSharp (Real.exp_pos _).le
    _ = _ := by dsimp [N,M]; ring

end CriticalCollapse.MiscBGB
