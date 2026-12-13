module

public import CriticalCollapse.Proofs.RiiEps.SourceWidth
public import CriticalCollapse.Proofs.RrChainC.ComparabilityClosed
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Elem GammaCe Rrx294

/-- Graph node STRIP2-G (STRIP2-CLOSE §4.2): the actual matching
endpoint retains the terminal power needed by the characteristic
transport, uniformly in epsilon. -/
theorem source_strip_terminal_power (n : ℕ) (hn : 4 ≤ n) {L eps : ℝ}
    (hL : L < 0) (he : 0 < eps) (he16 : eps ≤ 1/16) :
    |sourceStripEndpoint n L eps|^(n : ℝ) ≤
      2*max 1 (|L|^2)*|sourceConeCutoff eps|^(((b0c n)^2+2)/2) := by
  let c := (1-eps)*b0c n
  let a := (b0c n)^2
  let aE := c^2
  let T := |sourceConeCutoff eps|
  let M := max 1 (|L|^2)
  let F := (4 : ℝ)^(-2-1/(2*aE))*|L|^(1/aE)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  obtain ⟨haE,hF,hFM⟩ := perturbed_curve_parameters n hn hL he he16
  have hc : c ≠ 0 := by dsimp [c]; exact mul_ne_zero (by linarith) (b0Par_c_pos n hn).ne'
  have hTform : T = (2 : ℝ)^(-(1/eps)) := by
    dsimp only [T,sourceConeCutoff]
    rw [abs_neg,abs_of_pos (by positivity)]
  have hT : 0 < T := by rw [hTform]; positivity
  have hT1 : T ≤ 1 := by
    rw [hTform]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  have hTe : T^(-eps) = 2 := by
    rw [hTform,← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (-(1/eps))*(-eps) = 1 by field_simp,Real.rpow_one]
  have ha : 0 ≤ a := sq_nonneg _
  have ha1 : a ≤ 1 := (b0Par_c_sq_mem n hn).1.2.le
  have hshift : -eps ≤ (aE-a)/2 := by
    have hid : aE = (1-eps)^2*a := by dsimp only [aE,a,c]; ring
    rw [hid]
    nlinarith only [mul_nonneg (sq_nonneg eps) ha,mul_nonneg he.le (sub_nonneg.mpr ha1)]
  have hTs : T^((aE-a)/2) ≤ 2 := by
    calc
      _ ≤ T^(-eps) := Real.rpow_le_rpow_of_exponent_ge hT hT1 hshift
      _ = 2 := hTe
  have hFhalf : F^((1 : ℝ)/2) ≤ M := by
    calc
      _ ≤ M^((1 : ℝ)/2) := Real.rpow_le_rpow hF.le hFM (by norm_num)
      _ ≤ M^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by norm_num)
      _ = M := Real.rpow_one _
  have hcurve : |vCurve c L (sourceConeCutoff eps)| = F*T^(aE+2) := by
    unfold vCurve
    rw [abs_neg,abs_of_pos (by positivity)]
    have he' : 1+alphaC c/c^2 = aE+2 := by
      change 1+c^2*(c^2+1)/c^2 = c^2+2
      field_simp [hc]
      <;> ring
    rw [he']
    rfl
  change |-(|vCurve c L (sourceConeCutoff eps)|^(1/(2*(n : ℝ))))|^(n : ℝ) ≤ _
  rw [hcurve,abs_neg,abs_of_pos (by positivity),← Real.rpow_mul (by positivity),
    show (1/(2*(n : ℝ)))*(n : ℝ) = 1/2 by field_simp,
    Real.mul_rpow hF.le (by positivity),← Real.rpow_mul hT.le]
  change F^((1 : ℝ)/2)*T^((aE+2)*(1/2)) ≤ 2*M*T^((a+2)/2)
  rw [show (aE+2)*(1/2) = (aE-a)/2+(a+2)/2 by ring,Real.rpow_add hT]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [mul_comm M 2] using mul_le_mul hFhalf hTs (by positivity) (by positivity : 0 ≤ M)

/-- Graph node STRIP2-G (STRIP2-CLOSE §4.2): the landed whole-cone
coordinate comparison and the actual matching endpoint give the uniform
width condition in the physical w-chart. -/
theorem strip_transport_width_from_data (n : ℕ) (hn : 4 ≤ n) (L : ℝ) (hL : L < 0) :
    ∃ U0 > 0, ∃ K ≥ (1 : ℝ),
      ∀ uIn ∈ Ico (-U0) 0, ∀ eps : ℝ, 0 < eps → eps ≤ 1/16 →
      uIn ≤ sourceConeCutoff eps → ∀ V0 : ℝ, 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (sourceConeCutoff eps) eps L)
        (E : NonCollapsingExteriorData D (epsilonSeam (b0c n) L eps)
          (epsilonVSeam n (b0c n) L eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 L S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog (b0c n)) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc (epsilonVSeam n (b0c n) L eps) 0, V < 0 →
        E.radius (sourceConeCutoff eps,V) = D.radius (Eiib299.chartW n (sourceConeCutoff eps,V))) →
      (∀ V ∈ Icc (epsilonVSeam n (b0c n) L eps) 0, V < 0 →
        E.OmegaSq (sourceConeCutoff eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
          D.OmegaSq (Eiib299.chartW n (sourceConeCutoff eps,V))) →
      let gamma := fun V => E.OmegaSq (sourceConeCutoff eps,V)/
        partialV E.domain E.radius (sourceConeCutoff eps,V)
      |sourceRenormalizedCoordinate n eps gamma (sourceStripEndpoint n L eps)|^(n : ℝ) ≤
        K*|sourceConeCutoff eps|^(((b0c n)^2+2)/2) := by
  obtain ⟨U0,hU0,A,hA,hcomp⟩ := RrChainC.tildeVComparability n hn L hL
  let M := max 1 (|L|^2)
  let K := (4*A)^(n : ℝ)*(2*M)
  have hA0 : 0 < A := by linarith
  have hK : 1 ≤ K := by
    have h1 : 1 ≤ (4*A)^(n : ℝ) := Real.one_le_rpow (by linarith) (by positivity)
    have h2 : 1 ≤ 2*M := by dsimp only [M]; linarith [le_max_left (1 : ℝ) (|L|^2)]
    simpa only [one_mul] using mul_le_mul h1 h2 zero_le_one (by positivity : 0 ≤ (4*A)^(n : ℝ))
  refine ⟨U0,hU0,K,hK,?_⟩
  intro uIn huIn eps he he16 hu V0 hV0 D E S hsol hcenter hradius hlapse gamma
  have hc : (b0c n)^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := by
    rw [b0Par_c_sq n hn]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have hseam : epsilonVSeam n (b0c n) L eps = sourceStripEndpoint n L eps := by
    simp only [epsilonVSeam,epsilonSeam,Eps290.vCurveEps_eq_vCurve,
      NCData.cEps,sourceStripEndpoint,sourceConeCutoff,uEps]
  have hneg := (source_strip_endpoint_bound n hn hL he he16).1
  have hmem : sourceStripEndpoint n L eps ∈ Icc (epsilonVSeam n (b0c n) L eps) 0 :=
    ⟨hseam.le,hneg.le⟩
  have hw := (hcomp (b0c n) eps uIn V0 hc he (by linarith) huIn hu hV0 D E
    hsol hcenter hradius hlapse _ hmem).2.2.2
  change |sourceRenormalizedCoordinate n eps gamma (sourceStripEndpoint n L eps)| ≤
    4*A*|sourceStripEndpoint n L eps| at hw
  calc
    _ ≤ (4*A*|sourceStripEndpoint n L eps|)^(n : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hw (by positivity)
    _ = (4*A)^(n : ℝ)*|sourceStripEndpoint n L eps|^(n : ℝ) :=
      Real.mul_rpow (by positivity) (abs_nonneg _)
    _ ≤ _ := by
      dsimp only [K,M]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (source_strip_terminal_power n hn hL he he16) (by positivity)

end CriticalCollapse.RiiEps
