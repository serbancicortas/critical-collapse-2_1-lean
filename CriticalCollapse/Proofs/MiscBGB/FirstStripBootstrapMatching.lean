module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripLogGeometry
public import CriticalCollapse.Proofs.MiscBGB.FirstStripMultiplier
public import CriticalCollapse.Proofs.MiscBGB.FirstStripCurveSize
public import CriticalCollapse.Proofs.MiscBGB.FirstStripCurveTrace
public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Proofs.MiscBGB.FirstStripEpsilonChart
public import CriticalCollapse.Proofs.MiscBGB.FirstStripJacobian

@[expose] public section
namespace CriticalCollapse.MiscBGB

open Set B0 NCData Elem Ri211 Gt36

private theorem abs_log_sub_le_of_lower {x y m : ℝ} (hm : 0 < m)
    (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ |x-y| / m := by
  have hx0 := hm.trans_le hx
  have hy0 := hm.trans_le hy
  have upper {a b : ℝ} (ha : 0 < a) (hb : m ≤ b) :
      Real.log a - Real.log b ≤ |a-b| / m := by
    have hb0 := hm.trans_le hb
    have h := Real.log_le_sub_one_of_pos (div_pos ha hb0)
    rw [Real.log_div ha.ne' hb0.ne'] at h
    calc
      _ ≤ a/b-1 := h
      _ = (a-b)/b := by rw [sub_div,div_self hb0.ne']
      _ ≤ |a-b|/b := div_le_div_of_nonneg_right (le_abs_self _) hb0.le
      _ ≤ |a-b|/m := div_le_div_of_nonneg_left (abs_nonneg _) hm hb
  refine abs_le.mpr ⟨?_,upper hx0 hy⟩
  have h := upper hy0 hx
  rw [abs_sub_comm y x] at h
  linarith only [h]

/-- O2-BOOT, matching datum for (B3) (RR-O2 §4.0). The Region I
logarithmic lapse difference uses the rescaled background, so the
conversion retains the exact coefficient of log(gamma/2). -/
theorem firstStrip_bootstrap_matching_gamma {eps U B H d g ge : ℝ}
    (he : 0 < eps) (he1 : eps ≤ 1) (hU : 0 < U) (hU1 : U ≤ 1)
    (hB : 0 ≤ B) (hd : 0 ≤ d) (hg : 0 < g) (hge : 0 < ge)
    (hId : |Real.log ge - Real.log ((2:ℝ)^(eps*(2-eps))*g^((1-eps)^2))| ≤
      B*eps*U^d)
    (hbg : |Real.log (g/2)| ≤ H*(1+Real.log (1/U))) :
    |Real.log (ge/g)| ≤ (B+2*H)*eps*(1+Real.log (1/U)) := by
  let ell := 1+Real.log (1/U)
  have hell : 1 ≤ ell := by
    have h := Real.log_nonneg ((one_le_div hU).mpr hU1)
    dsimp [ell]
    linarith only [h]
  have hbg' : |Real.log (2/g)| ≤ H*ell := by
    rw [Real.log_div (by norm_num : (2:ℝ) ≠ 0) hg.ne',abs_sub_comm,
      ← Real.log_div hg.ne' (by norm_num : (2:ℝ) ≠ 0)]
    exact hbg
  have hscale : 0 ≤ eps*(2-eps) := mul_nonneg he.le (by linarith only [he1])
  have hscale' : eps*(2-eps) ≤ 2*eps := by nlinarith only [sq_nonneg eps]
  have hEq : Real.log (ge/g) =
      (Real.log ge - Real.log ((2:ℝ)^(eps*(2-eps))*g^((1-eps)^2))) +
      (eps*(2-eps))*Real.log (2/g) := by
    rw [Real.log_div hge.ne' hg.ne',Real.log_mul
      (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _).ne'
      (Real.rpow_pos_of_pos hg _).ne',Real.log_rpow (by norm_num : (0:ℝ) < 2),
      Real.log_rpow hg,Real.log_div (by norm_num : (2:ℝ) ≠ 0) hg.ne']
    ring
  have hFirst : B*eps*U^d ≤ B*eps*ell :=
    mul_le_mul_of_nonneg_left ((Real.rpow_le_one hU.le hU1 hd).trans hell)
      (mul_nonneg hB he.le)
  have hSecond : (eps*(2-eps))*|Real.log (2/g)| ≤ (2*eps)*(H*ell) :=
    mul_le_mul hscale' hbg' (abs_nonneg _) (by positivity)
  rw [hEq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hscale]
  calc
    _ ≤ B*eps*ell+(2*eps)*(H*ell) := add_le_add (hId.trans hFirst) hSecond
    _ = _ := by dsimp [ell]; ring

/-- O2-BOOT, matching datum for (B4) (RR-O2 §4.0). The common
Jacobian cancels in the log difference. The epsilon chart contributes
its actual multiplier on the matching curve, and the raw (I-e)
difference enters through a logarithm on the positive radial range. -/
theorem firstStrip_bootstrap_matching_radius {n : ℕ} (hn : 4 ≤ n)
    {Lambda B : ℝ} (hLambda : Lambda < 0) (hB : 0 ≤ B) :
    ∃ U E C : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < E ∧ E ≤ 1/16 ∧ 0 < C ∧
      ∀ eps u : ℝ, 0 < eps → eps ≤ E → u ≤ Elem.uEps eps → |u| ≤ U →
        let V := B0.b0Vchart n (vCurveEps (b0c n) Lambda eps u)
        ∀ rv rvE J : ℝ, 1/4 ≤ rv → 0 < J → |rvE-rv| ≤ B*eps →
          0 < rvE ∧
          |Real.log (vEpsFactor n eps V*(J*rvE)) - Real.log (J*rv)| <
            2*C*eps*(1+Real.log (1/|u|)) := by
  obtain ⟨U,hU,hU1,hWidth⟩ := epsilon_curve_sixth hn (b0Par_c_sq n hn) hLambda
  obtain ⟨E0,hE0,hE016,H,hH,hLog⟩ := firstStrip_boundary_log hn (b0Par_c_sq n hn) hLambda
  let E := min E0 (1/(8*(1+B)))
  let K := 4*(n:ℝ)*H
  let C := 1+K+8*B
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨U,E,C,hU,hU1,lt_min hE0 (by positivity),
    (min_le_left _ _).trans hE016,by dsimp [C]; positivity,?_⟩
  intro eps u he heE hu huU V rv rvE J hrv hJ hdiff
  have he0 := heE.trans (min_le_left E0 (1/(8*(1+B))))
  have he16 := he0.trans hE016
  have he1 : eps ≤ 1 := by linarith only [he16]
  have hu0 := hu.trans_lt (Elem.uEps_neg he)
  have hu1 := huU.trans hU1
  have hce : cEps (b0c n) eps ≠ 0 :=
    mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hv := vCurveEps_neg (b0c n) Lambda eps u hLambda hce hu0
  have hV : V < 0 := B0.b0Vchart_neg hv
  have hWidth' := hWidth eps u u he he16 huU ⟨le_rfl,hu⟩
  have hV1 : |V| ≤ 1 := by
    change |-(|vCurveEps (b0c n) Lambda eps u|^(1/(2*(n:ℝ))))| ≤ 1
    rw [abs_neg,abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one (abs_nonneg _) (by linarith only [hWidth',hu1]) (by positivity)
  have hsmall : B*eps ≤ 1/8 := by
    have h := heE.trans (min_le_right E0 (1/(8*(1+B))))
    have hh := (le_div_iff₀ (by positivity : 0 < 8*(1+B))).mp h
    nlinarith only [hh,he.le]
  have hrvE : 1/8 ≤ rvE := by
    have h := (abs_le.mp (hdiff.trans hsmall)).1
    linarith only [hrv,h]
  have hrvE0 : 0 < rvE := by linarith only [hrvE]
  have hrv0 : 0 < rv := by linarith only [hrv]
  obtain ⟨hmu,hmuLog⟩ := iifR_vEpsFactor_log (by omega : 1 ≤ n) he.le he1 hV hV1
  let ell := 1+Real.log (1/|u|)
  have hell : 1 ≤ ell := by
    have h := Real.log_nonneg ((one_le_div (abs_pos.mpr hu0.ne)).mpr hu1)
    dsimp [ell]
    linarith only [h]
  have hMu : |Real.log (vEpsFactor n eps V)| ≤ K*eps*ell := by
    refine hmuLog.trans ?_
    dsimp only [K,ell]
    rw [mul_assoc (4*(n:ℝ)) H eps,mul_comm H eps,← mul_assoc,mul_assoc (4*(n:ℝ)*eps)]
    exact mul_le_mul_of_nonneg_left (hLog eps u he.le he0 hu0 hu1).2 (by positivity)
  have hRaw : |Real.log rvE - Real.log rv| ≤ 8*B*eps := by
    have h := abs_log_sub_le_of_lower (by norm_num : (0:ℝ) < 1/8) hrvE
      (by linarith only [hrv] : 1/8 ≤ rv)
    calc
      _ ≤ |rvE-rv| / (1/8) := h
      _ ≤ (B*eps) / (1/8) := div_le_div_of_nonneg_right hdiff (by norm_num)
      _ = _ := by ring
  refine ⟨hrvE0,?_⟩
  rw [Real.log_mul hmu.ne' (mul_pos hJ hrvE0).ne',Real.log_mul hJ.ne' hrvE0.ne',
    Real.log_mul hJ.ne' hrv0.ne']
  rw [show Real.log (vEpsFactor n eps V)+(Real.log J+Real.log rvE)-
      (Real.log J+Real.log rv) =
      Real.log (vEpsFactor n eps V)+(Real.log rvE-Real.log rv) by ring]
  change _ < 2*C*eps*ell
  calc
    _ ≤ |Real.log (vEpsFactor n eps V)| + |Real.log rvE-Real.log rv| := abs_add_le _ _
    _ ≤ K*eps*ell+8*B*eps := add_le_add hMu hRaw
    _ ≤ (K+8*B)*eps*ell := by
      have h := mul_le_mul_of_nonneg_left hell (by positivity : 0 ≤ 8*B*eps)
      nlinarith only [h]
    _ < _ := by
      have h : K+8*B < 2*C := by dsimp [C]; linarith only [hK,hB]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h he) (by linarith only [hell])

/-- O2-BOOT, the (I-e) radial datum on the actual matching curve
(RR-O2 §4.0). The positive lower curve coefficient absorbs the
outgoing denominator in the Region I error. The resulting uniform
raw difference feeds the strict common-chart (B4) datum. -/
theorem firstStrip_bootstrap_matching_radius_of_Ie {n : ℕ} (hn : 4 ≤ n)
    {Lambda eta B : ℝ} (hLambda : Lambda < 0)
    (heta : 0 ≤ eta) (heta1 : eta ≤ 1) (hB : 0 ≤ B) :
    ∃ U E C : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < E ∧ E ≤ 1/16 ∧ 0 < C ∧
      ∀ eps u : ℝ, 0 < eps → eps ≤ E → u ≤ Elem.uEps eps → |u| ≤ U →
        let v := vCurveEps (b0c n) Lambda eps u
        let V := B0.b0Vchart n v
        ∀ r rv rvE J : ℝ, 0 ≤ r → r ≤ |u| → 1/4 ≤ rv → 0 < J →
          |rvE-rv| ≤ B*eps*r^2*(|u|/|v|)^(b0c n^2+eta/(40*(n:ℝ))) →
          0 < rvE ∧
          |Real.log (vEpsFactor n eps V*(J*rvE)) - Real.log (J*rv)| <
            2*C*eps*(1+Real.log (1/|u|)) := by
  let c := b0c n
  let a := c^2+eta/(40*(n:ℝ))
  let K := ((4:ℝ)^zC c*|Lambda|^(1/c^2))/4
  have hc0 := (b0Par_c_pos n hn).ne'
  have hc1 : c^2 ≤ 1 := by
    change b0c n^2 ≤ 1
    rw [b0Par_c_sq n hn]
    linarith only [show 0 ≤ 1/(2*(n:ℝ)) by positivity]
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    have h := div_le_div_of_nonneg_left (show 0 ≤ (1:ℝ) by norm_num)
      (show 0 < 2*(n:ℝ) by positivity) (show 2*(n:ℝ) ≤ 40*(n:ℝ) by linarith)
    dsimp only [a,c]
    rw [b0Par_c_sq n hn]
    linarith only [h,div_le_div_of_nonneg_right heta1 (show 0 ≤ 40*(n:ℝ) by positivity)]
  have hK : 0 < K := div_pos
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _)) (by norm_num)
  obtain ⟨EK,hEK,_,HK⟩ := u9Bg_coefficient_threshold hc0 hLambda
  obtain ⟨U,E0,C,hU,hU1,hE0,hE016,hC,H⟩ :=
    firstStrip_bootstrap_matching_radius hn hLambda
      (show 0 ≤ B*K⁻¹^a from mul_nonneg hB (Real.rpow_nonneg (inv_nonneg.mpr hK.le) _))
  let E := min E0 EK
  refine ⟨U,E,C,hU,hU1,lt_min hE0 hEK,(min_le_left _ _).trans hE016,hC,?_⟩
  intro eps u he heE hu huU v V r rv rvE J hr hr1 hrv hJ hdiff
  have he0 := heE.trans (min_le_left E0 EK)
  have he16 := he0.trans hE016
  have hu0 := hu.trans_lt (Elem.uEps_neg he)
  have hu1 := huU.trans hU1
  have huAbs := abs_pos.mpr hu0.ne
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16]) hc0
  have hv : v < 0 := vCurveEps_neg c Lambda eps u hLambda hce hu0
  have hce1 : (cEps c eps)^2 ≤ 1 := by
    unfold cEps
    rw [mul_pow]
    have he2 : 0 ≤ 2-eps := by linarith only [he16]
    have hs : (1-eps)^2 ≤ 1 := by nlinarith only [mul_nonneg he.le he2]
    exact (mul_le_mul_of_nonneg_right hs (sq_nonneg c)).trans (by simpa using hc1)
  have hvLower : K*|u|^(3:ℝ) ≤ |v| := by
    change K*|u|^(3:ℝ) ≤ |vCurveEps c Lambda eps u|
    have hv' : vCurveEps c Lambda eps u < 0 := hv
    change K*|u|^(3:ℝ) ≤ |vCurveEps c Lambda eps u|
    rw [abs_of_neg hv',epsilon_curve_monomial hce,neg_neg]
    exact mul_le_mul (HK eps he.le (heE.trans (min_le_right _ _)))
      (Real.rpow_le_rpow_of_exponent_ge huAbs hu1 (by linarith only [hce1]))
      (by positivity) (hK.le.trans (HK eps he.le (heE.trans (min_le_right _ _))))
  have hquot : |u|/|v| ≤ K⁻¹*|u|^(-2:ℝ) := by
    apply (div_le_iff₀ (abs_pos.mpr hv.ne)).mpr
    calc
      _ = (K⁻¹*|u|^(-2:ℝ))*(K*|u|^(3:ℝ)) := by
        rw [mul_mul_mul_comm,inv_mul_cancel₀ hK.ne',one_mul,← Real.rpow_add huAbs]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hvLower (by positivity)
  have hWeight : r^2*(|u|/|v|)^a ≤ K⁻¹^a := by
    calc
      _ ≤ |u|^2*(K⁻¹*|u|^(-2:ℝ))^a := by
        exact mul_le_mul (pow_le_pow_left₀ hr hr1 _) (Real.rpow_le_rpow (by positivity)
          hquot ha0) (by positivity) (by positivity)
      _ = K⁻¹^a*|u|^(2-2*a) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ K⁻¹) (by positivity),← Real.rpow_mul huAbs.le,
          ← Real.rpow_two, ← mul_assoc, mul_comm (|u|^(2:ℝ)) (K⁻¹^a),
          mul_assoc, ← Real.rpow_add huAbs]
        congr 2
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one huAbs.le hu1 (by linarith only [ha1]))
  apply H eps u he he0 hu huU rv rvE J hrv hJ
  calc
    _ ≤ B*eps*(r^2*(|u|/|v|)^a) := by simpa only [mul_assoc] using hdiff
    _ ≤ B*eps*(K⁻¹^a) := mul_le_mul_of_nonneg_left hWeight (mul_nonneg hB he.le)
    _ = _ := by ring

private theorem matching_gamma_log_from_power {U W a K C g : ℝ} (hU : 0 < U)
    (hU1 : U ≤ 1) (hW : 0 < W) (hWU : W ≤ U)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hK : 0 < K) (hC : 0 < C)
    (hWidth : K*U^(3:ℝ) ≤ W)
    (hg : C⁻¹*(U/W)^a ≤ g) (hg' : g ≤ C*(U/W)^a) :
    0 < g ∧ |Real.log (g/2)| ≤
      (|Real.log C|+|Real.log K|+Real.log 2+2)*(1+Real.log (1/U)) := by
  let L := Real.log (1/U)
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hU).mpr hU1)
  have hLU : L = -Real.log U := by simp [L,one_div,Real.log_inv]
  have hX := div_pos hU hW
  have hXlog : 0 ≤ Real.log (U/W) := Real.log_nonneg ((one_le_div hW).mpr hWU)
  have hlogWidth := Real.log_le_log (mul_pos hK (Real.rpow_pos_of_pos hU _)) hWidth
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hU _).ne',Real.log_rpow hU] at hlogWidth
  have hlogX : Real.log (U/W) ≤ |Real.log K|+2*L := by
    rw [Real.log_div hU.ne' hW.ne',hLU]
    linarith only [hlogWidth,neg_le_abs (Real.log K)]
  have hg0 := (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos hX _)).trans_le hg
  have hgMin := Real.log_le_log (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos hX _)) hg
  have hgMax := Real.log_le_log hg0 hg'
  rw [Real.log_mul (inv_pos.mpr hC).ne' (Real.rpow_pos_of_pos hX _).ne',
    Real.log_inv,Real.log_rpow hX] at hgMin
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hX _).ne',Real.log_rpow hX] at hgMax
  have hlow : -|Real.log C| ≤ Real.log g := by
    linarith only [hgMin,le_abs_self (Real.log C),mul_nonneg ha hXlog]
  have hhigh : Real.log g ≤ |Real.log C|+|Real.log K|+2*L := by
    have hh := mul_le_of_le_one_left hXlog ha1
    linarith only [hgMax,hh,hlogX,le_abs_self (Real.log C)]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hconstant : (2:ℝ) ≤ |Real.log C|+|Real.log K|+Real.log 2+2 := by
    linarith only [abs_nonneg (Real.log C),abs_nonneg (Real.log K),hlog2]
  have hscale := mul_le_mul_of_nonneg_right hconstant hL
  refine ⟨hg0,?_⟩
  rw [Real.log_div hg0.ne' (by norm_num : (2:ℝ) ≠ 0)]
  change |Real.log g-Real.log 2| ≤ _*(1+L)
  refine abs_le.mpr ⟨?_,?_⟩ <;>
    nlinarith only [hlow,hhigh,hscale,hL,hlog2,abs_nonneg (Real.log K)]

/-- O2-BOOT, the background gamma datum on the actual C-epsilon
(RR-O2 §4.0). The enlarged Region I package in U9 supplies both
gamma comparisons. They are transferred to the ambient physical
background, including its boundary, using within-domain derivatives. -/
theorem firstStrip_bootstrap_background_matching_gamma {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ U E H : ℝ, 0 < U ∧ U ≤ 1 ∧ U ≤ bgSourceCutoff hn hLambda ∧
      0 < E ∧ E ≤ 1/16 ∧ 0 < H ∧
      ∀ eps uIn : ℝ, 0 < eps → eps ≤ E → uIn ∈ Ico (-U) 0 →
        ∀ u ∈ Icc uIn (Elem.uEps eps),
          let p := (u,vCurveEps (b0c n) Lambda eps u)
          let g := bondiGamma (b0D uIn) (bgSourceLapse hn hLambda uIn)
            (bgSourceRadius hn hLambda uIn) p
          p ∈ regionIEps uIn (Elem.uEps eps) (b0c n) Lambda eps ∧ p ∈ b0D uIn ∧
          0 ≤ bgSourceRadius hn hLambda uIn p ∧ bgSourceRadius hn hLambda uIn p ≤ |u| ∧
          1/4 ≤ partialV (b0D uIn) (bgSourceRadius hn hLambda uIn) p ∧
          0 < g ∧ |Real.log (g/2)| ≤ H*(1+Real.log (1/|u|)) := by
  let c := b0c n
  let a := c^2
  let K := (4:ℝ)^(zC c-1)*|Lambda|^(1/a)
  obtain ⟨_,_,C,hC,U0,hU0,hU01,hU0S,_,_,_,_,HU⟩ := u9Bg hn hLambda
  obtain ⟨U1,hU1,_,E,hE,hE16,HC⟩ := bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hLambda
  let U := min U0 U1
  let H := |Real.log C|+|Real.log K|+Real.log 2+2
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _)
  have hH : 0 < H := by
    dsimp [H]
    have hlog2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    positivity
  have hU : 0 < U := lt_min hU0 hU1
  have hU01' := (min_le_left U0 U1).trans hU01
  have hUS := (min_le_left U0 U1).trans hU0S
  refine ⟨U,E,H,hU,hU01',hUS,hE,hE16,hH,?_⟩
  intro eps uIn he heE huIn u hu p g
  have hcut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hLambda) 0 :=
    ⟨by linarith only [huIn.1,hUS],huIn.2⟩
  let R := regionK a K uIn
  have hp : p ∈ R := HC eps uIn u he heE (hcut.trans (min_le_right _ _)) hu
  have hpI : p ∈ regionIEps uIn (Elem.uEps eps) c Lambda eps :=
    ⟨hu.1,hu.2,hp.2.2.1,le_rfl⟩
  have hsub := bgSource_regionI_subset hn hLambda uIn
  have hpD : p ∈ b0D uIn := hsub hp
  obtain ⟨O,r,phi,HS,_,Hid⟩ := HU 0 uIn (by norm_num) (by norm_num) huIn.2
    (hcut.trans (min_le_left _ _)) c (Or.inl rfl)
  obtain ⟨hO,hr,_,_⟩ := Hid rfl
  have hsol := (bgSource_solution hn hLambda uIn huS).1 2 le_rfl
  have hrV := Model2.partialV_subset hsub (HS.1 2 le_rfl).2.1 hp
    (hsol.2.2.2.1.differentiableOn (by norm_num) p hpD)
  have hEq : O p / partialV R r p = g := by
    have hrr := Calc.partialV_congr hr hp
    change O p / partialV R r p =
      bgSourceLapse hn hLambda uIn p / partialV (b0D uIn) (bgSourceRadius hn hLambda uIn) p
    rw [hO hp,hrr,← hrV]
  have hPower := (HS.2.2.2.2.2.2.1 p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  change C⁻¹*(|p.1|/|p.2|)^a ≤ O p/partialV R r p ∧
      O p/partialV R r p ≤ C*(|p.1|/|p.2|)^a at hPower
  rw [hEq] at hPower
  have hu0 := hu.2.trans_lt (Elem.uEps_neg he)
  have huAbs := abs_pos.mpr hu0.ne
  have hv := hpD.2.2
  have huAbs1 : |u| ≤ 1 := by rw [abs_of_neg hu0]; linarith only [huIn.1,hu.1,hU01']
  have ha1 : a ≤ 1 := by
    change b0c n^2 ≤ 1
    rw [b0Par_c_sq n hn]
    linarith only [show 0 ≤ 1/(2*(n:ℝ)) by positivity]
  have hwidth : K*|u|^(3:ℝ) ≤ |p.2| := by
    have h := hp.2.2.2
    change p.2 ≤ -(K*|u|^(a+2)) at h
    rw [abs_of_neg hv]
    have hpow : |u|^(3:ℝ) ≤ |u|^(a+2) :=
      Real.rpow_le_rpow_of_exponent_ge huAbs huAbs1 (by linarith only [ha1])
    exact (mul_le_mul_of_nonneg_left hpow hK.le).trans (by linarith only [h])
  have hvu : |p.2| ≤ |u| := by
    rw [abs_of_neg hv,abs_of_neg hu0]
    exact neg_le_neg hp.2.2.1
  have hRows := (HS.2.2.2.2.2.2.2.2.1.1 p hp).1
  have hrv : 1/4 ≤ partialV (b0D uIn) (bgSourceRadius hn hLambda uIn) p := by
    rw [← hrV,← Calc.partialV_congr hr hp]
    exact hRows.1
  have hr0 : 0 ≤ bgSourceRadius hn hLambda uIn p := by
    rw [← hr hp]
    linarith only [hRows.2.2.2.2.1,hp.2.2.1]
  have hr1 : bgSourceRadius hn hLambda uIn p ≤ |u| := by
    rw [← hr hp,abs_of_neg hu0]
    change r p ≤ -p.1
    change p.1 < 0 at hu0
    linarith only [hRows.2.2.2.2.2.1,hv,hu0]
  exact ⟨hpI,hpD,hr0,hr1,hrv,matching_gamma_log_from_power huAbs huAbs1 (abs_pos.mpr hv.ne) hvu
    (sq_nonneg c) ha1 hK hC hwidth hPower.1 hPower.2⟩

/-- O2-BOOT, initial strict (B3) and (B4) on the actual common
chart (RR-O2 §4.0). The entire RR-63-C predecessor is retained.
Within-domain restrictions and the two exact gauge transformations
identify the physical traces with the fields in the bootstrap. -/
theorem firstStrip_bootstrap_matching_of_rr63C {n : ℕ} (hn : 4 ≤ n)
    {Lambda eta : ℝ} (hLambda : Lambda < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1)
    (OeRaw reRaw phieRaw : ℝ → ℝ → ℝ × ℝ → ℝ) :
    let c := b0c n
    let a := c^2
    let alpha := a*(a+1)
    let theta := eta/(40*(n:ℝ))
    let RI := fun uIn eps => regionIEps uIn (Elem.uEps eps) c Lambda eps
    let T := fun uIn eps => {p : ℝ × ℝ | p.1 ∈ Icc uIn (Elem.uEps eps) ∧
      vCurveEps c Lambda eps p.1 ≤ p.2 ∧ p.2 ≤ vCurveEps c Lambda eps (Elem.uEps eps)}
    let R := fun uIn eps => RI uIn eps ∪ T uIn eps
    let S := fun uIn eps => firstStripCommonDomain n c Lambda eps uIn
    let inv := fun p : ℝ × ℝ => (p.1,B0.b0vOfV n p.2)
    let Oe := fun uIn eps (p : ℝ × ℝ) => OeRaw uIn eps (inv p) *
      derivWithin (B0.b0vOfV n) (Iio 0) p.2
    let re := fun uIn eps => reRaw uIn eps ∘ inv
    let g := fun uIn eps => bondiGamma (S uIn eps) (bgCommonLapse hn hLambda uIn)
      (bgCommonRadius hn hLambda uIn)
    let ge := fun uIn eps => bondiGamma (S uIn eps) (Oe uIn eps) (re uIn eps)
    (hSourceSolution : ∃ US ES : ℝ, 0 < US ∧ 0 < ES ∧
      ∀ uIn ∈ Ico (-US) 0, ∀ eps, 0 < eps → eps < min ES (Elem.eps1 uIn) →
      IsDoubleNullSolution 2 Lambda (R uIn eps) (OeRaw uIn eps) (reRaw uIn eps) (phieRaw uIn eps)) →
    (hRR63C : ∃ uRR epsRR B : ℝ, 0 < uRR ∧ 0 < epsRR ∧ 0 < B ∧ ∀ uIn ∈ Ico (-uRR) 0, ∀ eps, 0 < eps →
      eps < min epsRR (Elem.eps1 uIn) →
      let D := B0.b0D uIn
      let r := bgSourceRadius hn hLambda uIn
      let phi := bgSourceScalar hn hLambda uIn
      let gamma := bondiGamma D (bgSourceLapse hn hLambda uIn) r
      let gammaE := bondiGamma (R uIn eps) (OeRaw uIn eps) (reRaw uIn eps)
      let dv := fun q => partialV (R uIn eps) (phieRaw uIn eps) q - (1-eps)*partialV D phi q
      let du := fun q => partialU (R uIn eps) (phieRaw uIn eps) q - (1-eps)*partialU D phi q
      ∀ p ∈ RI uIn eps,
        (∫ v in p.1..p.2, (dv (p.1,v))^2) +
          (∫ u in p.1..min p.2 (Elem.uEps eps), (du (u,p.2))^2) ≤
          B*eps^2*r p*|p.1|^(2-alpha+alpha*(1-a)/a-4*theta) ∧
        |Real.log (gammaE p) - Real.log ((2:ℝ)^(eps*(2-eps))*(gamma p)^((1-eps)^2))| ≤
          B*eps*|p.1|^(2-alpha-4*theta) ∧
        |partialV (R uIn eps) (reRaw uIn eps) p-partialV D r p| ≤
          B*eps*(r p)^2*(|p.1|/|p.2|)^(a+theta) ∧
        |partialU (R uIn eps) (reRaw uIn eps) p-partialU D r p| ≤ B*eps*r p*|p.1| ∧
        |reRaw uIn eps p-r p| ≤ B*eps*(r p)^2*|p.1|) →
    ∃ U E C : ℝ, 0 < U ∧ 0 < E ∧ 0 < C ∧
      ∀ uIn ∈ Ico (-U) 0, ∀ eps, 0 < eps → eps < min E (Elem.eps1 uIn) →
        ∀ p ∈ S uIn eps, p.2 = b0Vchart n (vCurveEps c Lambda eps p.1) →
          |Real.log (ge uIn eps p/g uIn eps p)| <
            2*C*eps*(1+Real.log (1/|p.1|)) ∧
          |Real.log (vEpsFactor n eps p.2*partialV (S uIn eps) (re uIn eps) p) -
            Real.log (partialV (S uIn eps) (bgCommonRadius hn hLambda uIn) p)| <
            2*C*eps*(1+Real.log (1/|p.1|)) := by
  intro c a alpha theta RI T R S inv Oe re g ge hSourceSolution hRR63C
  obtain ⟨US,ES,hUS,hES,HS⟩ := hSourceSolution
  obtain ⟨UR,ER,B,hUR,hER,hB,HR⟩ := hRR63C
  obtain ⟨UG,EG,H,hUG,hUG1,hUGS,hEG,hEG16,hH,HG⟩ :=
    firstStrip_bootstrap_background_matching_gamma hn hLambda
  obtain ⟨UV,EV,CV,hUV,_,hEV,hEV16,hCV,HV⟩ :=
    firstStrip_bootstrap_matching_radius_of_Ie hn hLambda heta.le heta1 hB.le
  obtain ⟨UD,hUD,_,hUDS,ED,hED,_,HD⟩ := iifBg_firstStrip_radial_positive hn hLambda
  let U0 := min (min US UR) (min UG (min UV UD))
  let U := min (1/2 : ℝ) U0
  have hU0' : U ≤ U0 := min_le_right _ _
  let E := min (min ES ER) (min EG (min EV ED))
  let C := max CV (B+2*H+1)
  have hU : 0 < U := lt_min (by norm_num) (lt_min (lt_min hUS hUR) (lt_min hUG (lt_min hUV hUD)))
  have hE := lt_min (lt_min hES hER) (lt_min hEG (lt_min hEV hED))
  have hC : 0 < C := hCV.trans_le (le_max_left _ _)
  refine ⟨U,E,C,hU,hE,hC,?_⟩
  intro uIn huIn eps he heCut
  have hU1 : U ≤ UG := hU0'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hU2 : U ≤ UV := hU0'.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hU3 : U ≤ UD := hU0'.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have heE := (lt_min_iff.mp heCut).1
  have he1 := (lt_min_iff.mp heCut).2
  have hERest : E ≤ min EG (min EV ED) := min_le_right _ _
  have hE1 : E ≤ EG := hERest.trans (min_le_left _ _)
  have hE2 : E ≤ EV := hERest.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hE3 : E ≤ ED := hERest.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcone {X : ℝ} (hX : U ≤ X) : uIn ∈ Ico (-X) 0 :=
    ⟨by linarith only [huIn.1,hX],huIn.2⟩
  have hep {X : ℝ} (hX : E ≤ X) : eps < min X (Elem.eps1 uIn) :=
    lt_min (heE.trans_le hX) he1
  have hSol := HS uIn (hcone (hU0'.trans ((min_le_left _ _).trans (min_le_left _ _)))) eps he
    (hep ((min_le_left _ _).trans (min_le_left _ _)))
  have hRR := HR uIn (hcone (hU0'.trans ((min_le_left _ _).trans (min_le_right _ _)))) eps he
    (hep ((min_le_left _ _).trans (min_le_right _ _)))
  have he16 := heE.le.trans (hE1.trans hEG16)
  have hHalf : U ≤ 1/2 := min_le_left _ _
  have huOne : -1 < uIn := by linarith only [huIn.1,hHalf]
  have huStrict := ((Elem.bn01_between_iff huIn.2 huOne he).2 he1).1
  have hMap := firstStrip_epsilon_solution_pullback hn (b0Par_c_sq n hn) hLambda
    he he16 huStrict (k := 2) le_rfl (OeRaw uIn eps) (reRaw uIn eps) (phieRaw uIn eps) hSol
  let D := B0.toUV n '' b0D uIn
  let r := bgSourceRadius hn hLambda uIn
  let rV := bgCommonRadius hn hLambda uIn
  have hBG := hcone (hU3.trans hUDS)
  have hBg := bgSource_common_chart_solution hn hLambda uIn hBG 2 le_rfl
  have hBgRaw := (bgSource_solution hn hLambda uIn hBG).1 2 le_rfl
  have hInc : S uIn eps ⊆ D := by
    rintro _ ⟨⟨u,v⟩,hp,rfl⟩
    exact ⟨(u,v),(HD eps uIn he (heE.le.trans hE3) (hcone hU3)
      u v hp.1 hp.2.1 hp.2.2).1,rfl⟩
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  intro p hp hmatch
  obtain ⟨q,hqT,hqp⟩ := hp
  have hpS : p ∈ S uIn eps := ⟨q,hqT,hqp⟩
  have hu := hqT.1
  have hqneg := hu.2.trans_lt (Elem.uEps_neg he)
  have hqCurve : q.2 = vCurveEps c Lambda eps q.1 := by
    apply (background_power_chart 2 hn).strictMonoOn.injOn
    · exact hqT.2.2.trans_lt (vCurveEps_neg c Lambda eps _ hLambda hce (Elem.uEps_neg he))
    · exact vCurveEps_neg c Lambda eps _ hLambda hce hqneg
    · simpa only [← hqp,B0.toUV] using hmatch
  obtain ⟨hqI,hqD,hr0,hr1,hrv,hg0,hgLog⟩ :
      q ∈ RI uIn eps ∧ q ∈ b0D uIn ∧ 0 ≤ r q ∧ r q ≤ |q.1| ∧
      1/4 ≤ partialV (b0D uIn) r q ∧
      0 < bondiGamma (b0D uIn) (bgSourceLapse hn hLambda uIn) r q ∧
      |Real.log (bondiGamma (b0D uIn) (bgSourceLapse hn hLambda uIn) r q/2)| ≤
        H*(1+Real.log (1/|q.1|)) := by
    cases q with
    | mk u v =>
      dsimp at hqCurve
      subst v
      exact HG eps uIn he (heE.le.trans hE1) (hcone hU1) u hu
  have hqR : q ∈ R uIn eps := Or.inr hqT
  obtain ⟨_,_,_,_,hrEv,_,hgEv⟩ := hMap.2 q hqT
  let J := 2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1)
  have hPneg : p.2 < 0 := by
    rw [← hqp]
    exact B0.b0Vchart_neg hqD.2.2
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hJ : 0 < J := mul_pos (mul_pos (by norm_num) hn0)
    (Real.rpow_pos_of_pos (abs_pos.mpr hPneg.ne) _)
  have hrV : partialV (S uIn eps) rV p = J * partialV (b0D uIn) r q := by
    have hsmall := Model2.partialV_subset hInc hMap.1.2.1 hpS
      (hBg.2.2.2.1.differentiableOn (by norm_num) p (hInc hpS))
    refine hsmall.trans ?_
    have h := (bgCommon_pullback_partials hn hLambda uIn hBG
      (hBgRaw.2.2.2.1.of_le (by norm_num)) q hqD).2
    have hfield : bgCommonRadius hn hLambda uIn = fun z => r (z.1,b0vOfV n z.2) := by
      funext z
      rfl
    rw [hfield]
    simpa only [← hqp,J,D,r] using h
  have hgV : g uIn eps p = bondiGamma (b0D uIn) (bgSourceLapse hn hLambda uIn) r q := by
    change bgCommonLapse hn hLambda uIn p / partialV (S uIn eps) rV p =
      bgSourceLapse hn hLambda uIn q / partialV (b0D uIn) r q
    rw [hrV,bgCommon_lapse_eq hn hLambda uIn p hPneg]
    have hInv : (p.1,b0vOfV n p.2) = q := by
      rw [← hqp]
      exact Prod.ext rfl ((background_power_chart 2 hn).leftInvOn hqD.2.2)
    rw [hInv,mul_div_mul_left _ _ hJ.ne']
  have hrvE : partialV (S uIn eps) (re uIn eps) p =
      J * partialV (R uIn eps) (reRaw uIn eps) q := by simpa only [← hqp,J] using hrEv
  have hgE : ge uIn eps p = bondiGamma (R uIn eps) (OeRaw uIn eps) (reRaw uIn eps) q := by
    simpa only [← hqp] using hgEv
  obtain ⟨_,hId,hIe,_,_⟩ := hRR q hqI
  have huSize {X : ℝ} (hX : U ≤ X) : |q.1| ≤ X := by
    rw [abs_of_neg hqneg]
    linarith only [huIn.1,hu.1,hX]
  have hRadial := HV eps q.1 he (heE.le.trans hE2) hu.2 (huSize hU2)
    (r q) (partialV (b0D uIn) r q) (partialV (R uIn eps) (reRaw uIn eps) q)
    J hr0 hr1 hrv hJ (by simpa only [hqCurve] using hIe)
  have hgE0 : 0 < bondiGamma (R uIn eps) (OeRaw uIn eps) (reRaw uIn eps) q :=
    div_pos (hSol.2.2.2.2.2.1 q hqR) hRadial.1
  have hAbs := abs_pos.mpr hqneg.ne
  have hAbs1 := huSize (hU1.trans hUG1)
  have hel : 0 < 1+Real.log (1/|q.1|) := by
    have h := Real.log_nonneg ((one_le_div hAbs).mpr hAbs1)
    linarith only [h]
  have hExp : 0 ≤ 2-alpha-4*theta := by
    have ha := b0Par_c_sq n hn
    let x := 1/(2*(n:ℝ))
    have hx : 0 < x := by dsimp [x]; positivity
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hx1 : x ≤ 1 := (div_le_one (by positivity : 0 < 2*(n:ℝ))).mpr (by linarith)
    have ht : 4*theta = eta*x/5 := by dsimp [theta,x]; field_simp; ring
    change 0 ≤ 2-a*(a+1)-4*theta
    change a = 1-x at ha
    rw [ht,ha]
    nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hx1),
      mul_nonneg hx.le (sub_nonneg.mpr heta1),hx.le]
  have hGamma := firstStrip_bootstrap_matching_gamma he (by linarith only [he16]) hAbs hAbs1
    hB.le hExp hg0 hgE0 hId hgLog
  have hp1 : p.1 = q.1 := by simpa only [B0.toUV] using congrArg Prod.fst hqp.symm
  have hMuPoint : p.2 = b0Vchart n (vCurveEps c Lambda eps q.1) := by simpa only [hp1] using hmatch
  constructor
  · rw [hgV,hgE,hp1]
    exact hGamma.trans_lt (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (by
        have h := le_max_right CV (B+2*H+1)
        change B+2*H+1 ≤ C at h
        linarith only [h,hC]) he) hel)
  · rw [hrV,hrvE,hMuPoint,hp1]
    exact hRadial.2.trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left CV _) (by norm_num))
        he.le) hel.le)

end CriticalCollapse.MiscBGB
