module

/- Characteristic scalar comparison for Proposition 6.4, adapted from CondIIF_PHI/Matching.lean. -/

public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarMatchingPowers
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarMatchingMultiplier
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarMatching
public import CriticalCollapse.Proofs.MiscBGB.CaseIConversion
public import CriticalCollapse.Proofs.MiscBGB.CommonBackgroundChart

@[expose] public section
namespace CriticalCollapse.Cond.ScalarTransport
open Set B0 Elem NCData MiscBGB

/-- Transfer the physical outgoing datum using the background trace bound
    and the Jacobian at the same point of the matching curve. -/
theorem matchingP {n : ℕ} (hn : 4 ≤ n) {Lambda theta A : ℝ}
    (hLambda : Lambda < 0) (ht : 0 ≤ theta) (ht8 : theta ≤ 1/8) (hA : 0 ≤ A) :
    ∃ U E C : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < E ∧ E ≤ 1/16 ∧ 0 < C ∧
      ∀ eps u : ℝ, 0 < eps → eps ≤ E → u ≤ uEps eps → |u| ≤ U →
      let c := b0c n
      let a := c^2
      let v := vCurveEps c Lambda eps u
      let V := b0Vchart n v
      let J := 2*(n:ℝ)*|V|^(2*(n:ℝ)-1)
      let mu := vEpsFactor n eps V
      ∀ raw rawE P : ℝ,
        |raw| ≤ A*|u|^(-1/2:ℝ)*|v|^(-1/2:ℝ) →
        |rawE-(1-eps)*raw| ≤ A*eps*(|u|^(a+1)*|v|^(-a)*|u/v|^theta+
          |u|^(1-a*(a+1)+(a+1)/2-4*theta)) →
        P = J*(mu*(rawE-(1-eps)*raw)+(1-eps)*(mu-1)*raw) →
        |P| ≤ C*eps*(|u|^(a+1-2*theta)+
          (1+Real.log (1/|u|))*|V|^(n-1)*|u|^(-1/2:ℝ)) := by
  obtain ⟨UP,EP,M,N,hUP,hUP1,hEP,hEP16,hM,hN,HP⟩ := iifPhi_actual_matching_multiplier hn hLambda
  obtain ⟨EW,Kx,Ky,hEW,hEW16,hKx,hKy,HW⟩ := iifPhi_actual_matching_powers hn hLambda
  let E := min EP EW
  let D0 := M*(2*(n:ℝ)*A)*(Kx^theta+Ky)+N*(2*(n:ℝ)*A)
  let C := 1+D0
  have hD0 : 0 ≤ D0 := by dsimp [D0]; positivity
  have hE : 0 < E := lt_min hEP hEW
  have hEEP : E ≤ EP := min_le_left _ _
  have hEEW : E ≤ EW := min_le_right _ _
  have hE16 := hEEP.trans hEP16
  refine ⟨UP,E,C,hUP,hUP1,hE,hE16,by dsimp [C]; positivity,?_⟩
  intro eps u he heE hu huU c a v V J mu raw rawE P hRaw hD1v hIdentity
  have he16 := heE.trans hE16
  let dv := rawE-(1-eps)*raw
  have he1 : eps ≤ 1 := by linarith only [he16]
  have hu0 := hu.trans_lt (Elem.uEps_neg he)
  have hs := abs_pos.mpr hu0.ne
  have hu1 : |u| ≤ 1 := huU.trans hUP1
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hv0 : v < 0 := vCurveEps_neg _ _ _ _ hLambda hce hu0
  have hv := abs_pos.mpr hv0.ne
  have hp0 : V < 0 := B0.b0Vchart_neg hv0
  obtain ⟨hmu,hmuM,hmuDiff⟩ := HP eps u he (heE.trans hEEP) hu huU
  obtain ⟨hX,hY⟩ := HW eps u he (heE.trans hEEW) hu hu1
  have hJ : J = 2*(n:ℝ)*|v|^a := by
    dsimp only [J,V]
    rw [background_chart_power_weight hn]
  have hJ0 : 0 ≤ J := by dsimp [J]; positivity
  have hδ : |J*dv| ≤ (2*(n:ℝ)*A)*eps*
      (|u|^(a+1)*|u/v|^theta+|v|^a*|u|^(1-a*(a+1)+(a+1)/2-4*theta)) := by
    rw [abs_mul,abs_of_nonneg hJ0]
    apply (mul_le_mul_of_nonneg_left hD1v hJ0).trans_eq
    rw [hJ]
    have hCancel : |v|^a*|v|^(-a) = 1 := by rw [← Real.rpow_add hv]; simp
    calc
      _ = (2*(n:ℝ)*A)*eps*(|u|^(a+1)*(|v|^a*|v|^(-a))*|u/v|^theta+
        |v|^a*|u|^(1-a*(a+1)+(a+1)/2-4*theta)) := by ring
      _ = _ := by rw [hCancel,mul_one]
  have hRawPower : |V|^(2*n) = |v| := by
    change |-(|v|^(1/(2*(n:ℝ))))|^(2*n) = _
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) _),
      ← Real.rpow_mul_natCast (abs_nonneg v)]
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    norm_num only [Nat.cast_mul,Nat.cast_ofNat]
    rw [one_div_mul_cancel (by positivity : 2*(n:ℝ) ≠ 0),Real.rpow_one]
  have hRaw' : |raw| ≤ A*(|u| * |V|^(2*n))^(-1/2:ℝ) := by
    rw [hRawPower,Real.mul_rpow (abs_nonneg u) (abs_nonneg v)]
    simpa only [mul_assoc] using hRaw
  have hφ := iifBg_caseI_scalar hn hs hp0 hRaw'
  simp only [← Real.rpow_natCast,Nat.cast_sub (by omega : 1 ≤ 2*n),
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hφ
  have hφ' : |J*raw| ≤ (2*(n:ℝ)*A)*|V|^(n-1)*|u|^(-1/2:ℝ) := by
    convert hφ using 1 <;> simp only [← Real.rpow_natCast,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] <;> ring
  have ha := strip_exponent_margins hn
  rw [← b0Par_c_sq n hn] at ha
  have hell : 0 ≤ 1+Real.log (1/|u|) := by
    have := Real.log_nonneg ((one_le_div hs).2 hu1)
    linarith
  have hBound := iifPhi_P_curve_datum hs hu1 ha.2.1 ht
    (by linarith only [ha.1,ht8] : 2*theta ≤ (a+1)/2)
    he.le he1 (by positivity : 0 ≤ 2*(n:ℝ)*A) (by positivity : 0 ≤ 2*(n:ℝ)*A)
    hM.le hN.le hKx.le hKy.le (by positivity : 0 ≤ |V|^(n-1)) hell
    hX hY hmuM hmuDiff hδ hφ' hIdentity
  change |P| ≤
    D0*eps*(|u|^(a+1-2*theta)+(1+Real.log (1/|u|))*|V|^(n-1)*|u|^(-1/2:ℝ)) at hBound
  exact hBound.trans (by dsimp [C]; gcongr; linarith only [hD0])

end CriticalCollapse.Cond.ScalarTransport
