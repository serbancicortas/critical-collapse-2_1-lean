module

public import CriticalCollapse.Proofs.RiiEps.FirstPhysicalChart
public import CriticalCollapse.Proofs.NCData.DifferenceOperators
public import CriticalCollapse.Proofs.RiiEps.FirstStripDomain

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE1-BD (RIIE1-CLOSE §6.2): the perturbed first-order
scalar and radius rows in the negative perturbed chart imply the
paired Bondi scalar size in the integer chart. The RR-P1 logarithmic
bound controls the change of transverse exponent. -/
theorem first_strip_perturbed_radial_scalar_size (n : ℕ) (hn : 4 ≤ n)
    {C H U V eps rV phiV : ℝ} (hC : 1 ≤ C) (hH : 0 ≤ H)
    (hU : 0 < U) (hU1 : U ≤ 1) (hV : V < 0)
    (he : 0 ≤ eps) (he1 : eps ≤ 1)
    (hlog : eps * (-Real.log |V|) ≤ H) :
    let a := 1-1/(2*(n : ℝ))
    let aE := (1-eps)^2*a
    let m := NCData.nEps n eps
    U^(aE+2)/C ≤ rV →
    |phiV| ≤ C*(U^(aE+1)+|firstChartCoordinate (n : ℝ) eps V|^(m-1)*U^(-(1/2):ℝ)) →
    |phiV/rV| ≤ (C^2*Real.exp (4*(n : ℝ)*H))*
      (U^(-(1:ℝ))+|V|^((n : ℝ)-1)*U^(-a-5/2)) := by
  intro a aE m hrV hphiV
  let N := (n : ℝ)
  have hN : 4 ≤ N := by
    change (4 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  let b := (2*N-1)*eps*(2-eps)
  have hb : 0 ≤ b := by
    dsimp [b]
    exact mul_nonneg (mul_nonneg (by linarith) he) (by linarith)
  have hm : m*(1+b) = N := by
    have hEq : 2*(1-(1-eps)^2*a)*N = 1+b := by
      dsimp only [a,b,N]
      field_simp [hN0.ne']
      ring
    have hdenE : 2*(1-(1-eps)^2*a) ≠ 0 := by
      intro h
      rw [h,zero_mul] at hEq
      linarith
    change (1/(2*(1-(1-eps)^2*a)))*(1+b) = N
    rw [← hEq]
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ hdenE, one_mul]
  have hW : 0 < |V| := abs_pos.mpr hV.ne
  have hcoord : |firstChartCoordinate N eps V| = |V|^(1+b) := by
    unfold firstChartCoordinate
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hV.le) _),abs_of_neg hV]
  have hlogb : Real.log |V| * (-b) ≤ 4*N*H := calc
    _ = ((2*N-1)*(2-eps))*(eps*(-Real.log |V|)) := by dsimp only [b]; ring
    _ ≤ ((2*N-1)*(2-eps))*H :=
      mul_le_mul_of_nonneg_left hlog (mul_nonneg (by linarith) (by linarith))
    _ ≤ 4*N*H := by
      apply mul_le_mul_of_nonneg_right _ hH
      calc
        (2*N-1)*(2-eps) ≤ (2*N-1)*2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ 4*N := by linarith
  let M := Real.exp (4*N*H)
  have hM : 1 ≤ M := by
    dsimp only [M]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have hnegPow : |V|^(-b) ≤ M := by
    rw [Real.rpow_def_of_pos hW]
    exact Real.exp_le_exp.mpr hlogb
  have hVweight : |firstChartCoordinate N eps V|^(m-1) ≤ M*|V|^(N-1) := by
    rw [hcoord,← Real.rpow_mul hW.le,show (1+b)*(m-1) = (N-1)+(-b) by nlinarith only [hm],
      Real.rpow_add hW]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hnegPow
      (Real.rpow_nonneg hW.le (N-1))
  have ha0 : 0 ≤ a := by
    dsimp only [a]
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity)).mpr (by linarith)
  have haE : aE ≤ a := by
    change (1-eps)^2*a ≤ a
    exact (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg he (sub_nonneg.mpr he1)])
      ha0).trans_eq (one_mul a)
  have hC0 : 0 < C := by linarith
  have hrv0 : 0 < rV := (div_pos (Real.rpow_pos_of_pos hU _) hC0).trans_le hrV
  rw [abs_div,abs_of_pos hrv0]
  calc
    _ ≤ C*(U^(aE+1)+|firstChartCoordinate N eps V|^(m-1)*U^(-(1/2):ℝ)) /
        (U^(aE+2)/C) :=
      div_le_div_of_nonneg_left (abs_nonneg phiV) (by positivity) hrV |>.trans
        (div_le_div_of_nonneg_right hphiV (by positivity))
    _ = C^2*(U^(-(1:ℝ))+|firstChartCoordinate N eps V|^(m-1)*U^(-aE-5/2)) := by
      have h1 : U^(aE+1)/U^(aE+2) = U^(-(1:ℝ)) := by
        rw [← Real.rpow_sub hU]
        congr 1
        ring
      have h2 : U^(-(1/2):ℝ)/U^(aE+2) = U^(-aE-5/2) := by
        rw [← Real.rpow_sub hU]
        congr 1
        ring
      calc
        _ = C^2*(U^(aE+1)/U^(aE+2) +
            |firstChartCoordinate N eps V|^(m-1)*(U^(-(1/2):ℝ)/U^(aE+2))) := by
          field_simp [hC0.ne', (Real.rpow_pos_of_pos hU (aE+2)).ne']
        _ = _ := by rw [h1,h2]
    _ ≤ C^2*(M*U^(-(1:ℝ))+M*|V|^(N-1)*U^(-a-5/2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply add_le_add (le_mul_of_one_le_left (by positivity) hM)
      exact mul_le_mul hVweight (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith))
        (by positivity) (by positivity)
    _ = _ := by change _ = (C^2*M)*(U^(-(1:ℝ))+|V|^(N-1)*U^(-a-5/2)); ring


/-- Graph node RIIE1-BD (RIIE1-CLOSE §6.2, RR-P1):
the logarithmic loss for the scalar size transfer is uniform on the
literal first strip, down to its moving terminal point. -/
theorem first_strip_source_log_width (n : ℕ) (hn : 4 ≤ n) {L eps uIn : ℝ}
    (hL : L < 0) (he : 0 < eps) (he16 : eps ≤ 1/16) :
    ∀ p ∈ firstStripSourceDomain n L uIn eps,
      eps*(-Real.log |p.2|) ≤ 3*Real.log 4+2*|Real.log (|L|)|+3*Real.log 2 := by
  intro p hp
  let c := (1-eps)*Elem.b0c n
  let a := c^2
  let q := 1/(2*(n : ℝ))
  let T := |sourceConeCutoff eps|
  let K := (4 : ℝ)^(-2-1/(2*a))*|L|^(1/a)
  obtain ⟨⟨haHalf,haOne⟩,hK,_⟩ := perturbed_curve_parameters n hn hL he he16
  change (1/2 : ℝ) ≤ a at haHalf
  change a < 1 at haOne
  change 0 < K at hK
  have ha : 0 < a := by linarith
  have hc : c ≠ 0 := by
    intro hz
    change 0 < c^2 at ha
    simp [hz] at ha
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hq1 : q ≤ 1 := by dsimp only [q]; apply (div_le_one (by positivity)).mpr; linarith
  have hT : T = (2 : ℝ)^(-(1/eps)) := by
    dsimp only [T,sourceConeCutoff]
    rw [abs_neg,abs_of_pos (by positivity)]
  have hT0 : 0 < T := by rw [hT]; positivity
  have hL0 := abs_pos.mpr hL.ne
  have hexp : 1+alphaC c/c^2 = a+2 := by
    unfold alphaC
    dsimp only [a]
    field_simp [hc]
    ring
  have hend : sourceStripEndpoint n L eps = -(K*T^(a+2))^q := by
    unfold sourceStripEndpoint vCurve
    change -|- (K*T^(1+alphaC c/c^2))|^q = _
    rw [hexp,abs_neg,abs_of_pos (by positivity)]
  have hendLog : Real.log |sourceStripEndpoint n L eps| =
      q*((-2-1/(2*a))*Real.log 4+(1/a)*Real.log |L|+(a+2)*(-(1/eps)*Real.log 2)) := by
    rw [hend,abs_neg,abs_of_pos (by positivity),Real.log_rpow (by positivity),
      Real.log_mul hK.ne' (Real.rpow_pos_of_pos hT0 _).ne',Real.log_rpow hT0,hT,
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    dsimp only [K]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by norm_num : (0 : ℝ) < 4),
      Real.log_rpow hL0]
  have hterm : eps*(-Real.log |sourceStripEndpoint n L eps|) =
      q*(eps*((2+1/(2*a))*Real.log 4-(1/a)*Real.log |L|)+(a+2)*Real.log 2) := by
    rw [hendLog]
    field_simp [he.ne']
    ring
  have h2a : 1/(2*a) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h1a : 1/a ≤ 2 := (div_le_iff₀ ha).mpr (by linarith)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let H := 3*Real.log 4+2*|Real.log (|L|)|
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hfactor : (2+1/(2*a))*Real.log 4-(1/a)*Real.log |L| ≤ H := by
    have hfirst := mul_le_mul_of_nonneg_right (show 2+1/(2*a) ≤ 3 by linarith) hlog4
    have hsecond : -(1/a)*Real.log |L| ≤ 2*|Real.log (|L|)| := calc
      _ = (1/a)*(-Real.log |L|) := by ring
      _ ≤ (1/a)*|Real.log (|L|)| := mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h1a (abs_nonneg _)
    dsimp only [H]
    linarith
  have hendNeg : sourceStripEndpoint n L eps < 0 := by
    rw [hend]
    exact neg_neg_of_pos (by positivity)
  have hpNeg := hp.2.2.2.trans_lt hendNeg
  have hvAbs : |sourceStripEndpoint n L eps| ≤ |p.2| := by
    rw [abs_of_neg hendNeg,abs_of_neg hpNeg]
    exact neg_le_neg hp.2.2.2
  calc
    _ ≤ eps*(-Real.log |sourceStripEndpoint n L eps|) :=
      mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log (abs_pos.mpr hendNeg.ne) hvAbs)) he.le
    _ ≤ q*(H+3*Real.log 2) := by
      rw [hterm]
      apply mul_le_mul_of_nonneg_left _ hq0
      have hA := (mul_le_mul_of_nonneg_left hfactor he.le).trans
        (mul_le_of_le_one_left hH (by linarith : eps ≤ 1))
      exact add_le_add hA (mul_le_mul_of_nonneg_right (by linarith) hlog2)
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hq1


/-- Graph node RIIE1-BD (RIIE1-CLOSE §6.2): the perturbed first-order
scalar size follows on the paired physical first strip from its two
local first-order null bounds. The actual endpoint supplies the
uniform logarithmic estimate used in the conversion. -/
theorem first_strip_perturbed_scalar_size_on_source (n : ℕ) (hn : 4 ≤ n)
    {L eps uIn C : ℝ} (hL : L < 0) (he : 0 < eps) (he16 : eps ≤ 1/16)
    (huIn : -1 ≤ uIn) (hC : 1 ≤ C) :
    let a := 1-1/(2*(n : ℝ))
    let aE := (1-eps)^2*a
    let m := NCData.nEps n eps
    let H := 3*Real.log 4+2*|Real.log (|L|)|+3*Real.log 2
    ∀ p ∈ firstStripSourceDomain n L uIn eps, ∀ rV phiV : ℝ,
      let U := |p.1|
      let V := p.2
      U^(aE+2)/C ≤ rV →
      |phiV| ≤ C*(U^(aE+1)+|firstChartCoordinate (n : ℝ) eps V|^(m-1)*U^(-(1/2):ℝ)) →
      |phiV/rV| ≤ (C^2*Real.exp (4*(n : ℝ)*H))*
        (U^(-(1:ℝ))+|V|^((n : ℝ)-1)*U^(-a-5/2)) := by
  intro a aE m H p hp rV phiV U V hrV hphiV
  have hcut : sourceConeCutoff eps < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
  have hu : p.1 < 0 := hp.2.1.trans_lt hcut
  have hU : 0 < U := abs_pos.mpr hu.ne
  have hU1 : U ≤ 1 := by
    change |p.1| ≤ 1
    rw [abs_of_neg hu]
    linarith only [hp.1,huIn]
  have hV : V < 0 := hp.2.2.2.trans_lt (source_strip_endpoint_bound n hn hL he he16).1
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  exact first_strip_perturbed_radial_scalar_size n hn hC hH hU hU1 hV he.le
    (by linarith) (first_strip_source_log_width n hn hL he he16 p hp) hrV hphiV

end CriticalCollapse.RiiEps
