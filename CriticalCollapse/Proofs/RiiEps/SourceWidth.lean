module

public import CriticalCollapse.Proofs.Rii295.SourceCarriers
public import CriticalCollapse.Proofs.Elem.B0Par
public import CriticalCollapse.Proofs.RiiEps.ExponentialWidth

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- The actual future matching cone u_epsilon of source L.2304. -/
noncomputable def sourceConeCutoff (eps : ℝ) : ℝ := -(2 : ℝ)^(-(1/eps))

/-- The actual original-chart strip endpoint V_epsilon, source
L.2639–2641: V_epsilon=-|v_Cepsilon(u_epsilon)|^(1/(2n)). -/
noncomputable def sourceStripEndpoint (n : ℕ) (L eps : ℝ) : ℝ :=
  -|vCurve ((1-eps)*Elem.b0c n) L (sourceConeCutoff eps)|^(1/(2*(n : ℝ)))

/-- The source L.2686 renormalized outgoing coordinate, with gamma the
fixed background trace gamma(u_epsilon,V). -/
noncomputable def sourceRenormalizedCoordinate (n : ℕ) (eps : ℝ)
    (gamma : ℝ → ℝ) (V : ℝ) : ℝ :=
  ∫ W in (0 : ℝ)..V,
    (2*|sourceConeCutoff eps|^((Elem.b0c n)^2)/gamma W)^(eps*(2-eps))

/-- Graph nodes RIIE1-BGREG and RIIE2-CIN (source L.2304, L.2389):
the perturbed matching-curve coefficient is bounded before epsilon or the
incoming cone is chosen. All statements are uniform for eps<=1/16. -/
theorem perturbed_curve_parameters (n : ℕ) (hn : 4 ≤ n)
    {L eps : ℝ} (hL : L < 0) (heps : 0 < eps) (heps16 : eps ≤ 1/16) :
    let c := (1-eps)*Elem.b0c n
    let a := c^2
    let K := (4 : ℝ)^(-2-1/(2*a))*|L|^(1/a)
    ((1/2 : ℝ) ≤ a ∧ a < 1) ∧ 0 < K ∧ K ≤ max 1 (|L|^2) := by
  dsimp only
  have hL0 : 0 < |L| := abs_pos.mpr hL.ne
  obtain ⟨hc1,hc2⟩ := (Elem.b0Par_c_sq_mem n hn).1
  have hscale : (15/16 : ℝ)^2 ≤ (1-eps)^2 := by nlinarith
  have hscale1 : (1-eps)^2 ≤ 1 := by nlinarith
  have haid : ((1-eps)*Elem.b0c n)^2 = (1-eps)^2*(Elem.b0c n)^2 := by ring
  have haRange : (1/2 : ℝ) ≤ ((1-eps)*Elem.b0c n)^2 ∧ ((1-eps)*Elem.b0c n)^2 < 1 := by
    rw [haid]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hscale (sq_nonneg (Elem.b0c n)),
        mul_le_mul_of_nonneg_left hc1 (by norm_num : (0 : ℝ) ≤ (15/16)^2)]
    · nlinarith [mul_le_mul_of_nonneg_right hscale1 (sq_nonneg (Elem.b0c n))]
  have ha : 0 < ((1-eps)*Elem.b0c n)^2 := by linarith [haRange.1]
  refine ⟨haRange,by positivity,?_⟩
  have hf : (4 : ℝ)^(-2-1/(2*((1-eps)*Elem.b0c n)^2)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have hh : 0 < 1/(2*((1-eps)*Elem.b0c n)^2) := by positivity
    linarith
  have hp : |L|^(1/((1-eps)*Elem.b0c n)^2) ≤ max 1 (|L|^2) := by
    by_cases hL1 : |L| ≤ 1
    · exact (Real.rpow_le_one hL0.le hL1 (by positivity)).trans (le_max_left _ _)
    · have hexp : 1/((1-eps)*Elem.b0c n)^2 ≤ 2 :=
        (div_le_iff₀ ha).mpr (by linarith [haRange.1])
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp).trans
        (by simpa only [Real.rpow_two] using le_max_right (1 : ℝ) (|L|^2))
  exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans (by simpa using hp)

/-- Graph node RIIE1-BGREG (review C-BG): one explicit incoming-cone
threshold places every moving first-strip interval in the fixed physical
negative half-cone. The threshold precedes u_in and epsilon. -/
theorem source_matching_interval_subset (n : ℕ) (hn : 4 ≤ n)
    (L : ℝ) (hL : L < 0) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∀ eps : ℝ, 0 < eps → eps ≤ 1/16 →
        Icc (vCurve ((1-eps)*Elem.b0c n) L uIn)
          (vCurve ((1-eps)*Elem.b0c n) L (sourceConeCutoff eps)) ⊆ Icc (uIn/2) 0 := by
  let M := max 1 (|L|^2)
  let U0 := min 1 (1/(2*M))
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  refine ⟨U0,by dsimp [U0]; positivity,min_le_left _ _,?_⟩
  intro uIn huLower huIn eps heps heps16
  have hU : 0 < |uIn| := abs_pos.mpr huIn.ne
  have hU0 : |uIn| ≤ U0 := by rw [abs_of_neg huIn]; linarith
  have hU1 : |uIn| ≤ 1 := hU0.trans (min_le_left _ _)
  have hsmall : M*|uIn| ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left (hU0.trans (min_le_right _ _)) hM0.le
    have heq : M*(1/(2*M)) = (1/2 : ℝ) := by field_simp
    rwa [heq] at hh
  let c := (1-eps)*Elem.b0c n
  let a := c^2
  let K := (4 : ℝ)^(-2-1/(2*a))*|L|^(1/a)
  obtain ⟨haRange,hK,hKbound⟩ := perturbed_curve_parameters n hn hL heps heps16
  change (1/2 : ℝ) ≤ a ∧ a < 1 at haRange
  change 0 < K at hK
  change K ≤ M at hKbound
  have hc : 0 < c := mul_pos (by linarith) (Elem.b0Par_c_pos n hn)
  have hexp : 1+alphaC c/c^2 = a+2 := by
    change 1+c^2*(c^2+1)/c^2 = c^2+2
    field_simp [hc.ne']
    <;> ring
  have hcurve (u : ℝ) : vCurve c L u = -(K*|u|^(a+2)) := by
    unfold vCurve
    change -((4 : ℝ)^(-2-1/(2*c^2))*|L|^(1/c^2)*|u|^(1+alphaC c/c^2)) = _
    rw [hexp]
  have hleft : uIn/2 ≤ vCurve c L uIn := by
    have hp := Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith [haRange.1] : (2 : ℝ) ≤ a+2)
    rw [Real.rpow_two] at hp
    have hh := mul_le_mul hKbound hp (by positivity) hM0.le
    have hsm := mul_le_mul_of_nonneg_right hsmall hU.le
    rw [hcurve]
    rw [abs_of_neg huIn] at hh hsm ⊢
    nlinarith
  have hright : vCurve c L (sourceConeCutoff eps) < 0 := by
    rw [hcurve]
    have hcut : 0 < |sourceConeCutoff eps| := by
      unfold sourceConeCutoff
      rw [abs_neg,abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
      positivity
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos hcut _))
  intro v hv
  exact ⟨hleft.trans hv.1,hv.2.trans hright.le⟩

/-- Graph node RIIE2-CIN (source L.2304, L.2639; review C5), parameter
helper: the actual matching endpoint is exponentially small with explicit
constants fixed before epsilon. No strip width premise is assumed. -/
theorem source_strip_endpoint_bound (n : ℕ) (hn : 4 ≤ n)
    {L eps : ℝ} (hL : L < 0) (heps : 0 < eps) (heps16 : eps ≤ 1/16) :
    sourceStripEndpoint n L eps < 0 ∧
    |sourceStripEndpoint n L eps| ≤
      max 1 (|L|^2)*Real.exp (-(Real.log 2/(n : ℝ))/eps) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hL0 : 0 < |L| := abs_pos.mpr hL.ne
  let c := (1-eps)*Elem.b0c n
  let a := c^2
  let q := 1/(2*(n : ℝ))
  let M := max 1 (|L|^2)
  let T := |sourceConeCutoff eps|
  let K := (4 : ℝ)^(-2-1/(2*a))*|L|^(1/a)
  have haRange : (1/2 : ℝ) ≤ a ∧ a < 1 := by
    obtain ⟨hc1,hc2⟩ := (Elem.b0Par_c_sq_mem n hn).1
    have hscale : (15/16 : ℝ)^2 ≤ (1-eps)^2 := by nlinarith
    have hscale1 : (1-eps)^2 ≤ 1 := by nlinarith
    have haid : a = (1-eps)^2*(Elem.b0c n)^2 := by dsimp [a,c]; ring
    rw [haid]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hscale (sq_nonneg (Elem.b0c n)),
        mul_le_mul_of_nonneg_left hc1 (by norm_num : (0 : ℝ) ≤ (15/16)^2)]
    · nlinarith [mul_le_mul_of_nonneg_right hscale1 (sq_nonneg (Elem.b0c n))]
  have ha : 0 < a := by linarith [haRange.1]
  have hc : 0 < c := mul_pos (by linarith) (Elem.b0Par_c_pos n hn)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by dsimp [q]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hK : 0 < K := by dsimp [K]; positivity
  have hKbound : K ≤ M := by
    have hf : (4 : ℝ)^(-2-1/(2*a)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (by
          have hh : 0 < 1/(2*a) := by positivity
          linarith)
    have hp : |L|^(1/a) ≤ M := by
      by_cases hL1 : |L| ≤ 1
      · exact (Real.rpow_le_one hL0.le hL1 (by positivity)).trans hM
      · have hexp : 1/a ≤ 2 := (div_le_iff₀ ha).mpr (by linarith [haRange.1])
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp).trans
          (by simpa only [Real.rpow_two] using le_max_right (1 : ℝ) (|L|^2))
    calc
      K ≤ 1*|L|^(1/a) := mul_le_mul_of_nonneg_right hf (by positivity)
      _ ≤ M := by simpa only [one_mul] using hp
  have hKq : K^q ≤ M := by
    calc
      _ ≤ M^q := Real.rpow_le_rpow hK.le hKbound hq.le
      _ ≤ M^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM hq1
      _ = M := Real.rpow_one M
  have hT : 0 < T := by
    dsimp [T,sourceConeCutoff]
    rw [abs_neg,abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
    positivity
  have hTformula : T = (2 : ℝ)^(-(1/eps)) := by
    dsimp [T,sourceConeCutoff]
    rw [abs_neg,abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
  have hT1 : T ≤ 1 := by
    rw [hTformula]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by
        have hh : 0 < 1/eps := by positivity
        linarith)
  have hexp : 1+alphaC c/c^2 = a+2 := by
    change 1+c^2*(c^2+1)/c^2 = c^2+2
    field_simp [hc.ne']
    <;> ring
  have hVend : sourceStripEndpoint n L eps = -(K*T^(a+2))^q := by
    unfold sourceStripEndpoint vCurve
    change -|-((4 : ℝ)^(-2-1/(2*c^2))*|L|^(1/c^2)*
      |sourceConeCutoff eps|^(1+alphaC c/c^2))|^q = _
    rw [hexp,abs_neg,abs_of_pos (by positivity)]
  have hVneg : sourceStripEndpoint n L eps < 0 := by
    rw [hVend]
    exact neg_neg_of_pos (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨hVneg,?_⟩
  rw [hVend,abs_neg,abs_of_pos (Real.rpow_pos_of_pos (by positivity) _),
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hT.le]
  have hp : 1/(n : ℝ) ≤ (a+2)*q := by
    dsimp [q]
    field_simp
    nlinarith
  have hTp := Real.rpow_le_rpow_of_exponent_ge hT hT1 hp
  have hTeq : T^(1/(n : ℝ)) = Real.exp (-(Real.log 2/(n : ℝ))/eps) := by
    rw [hTformula,← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  calc
    K^q*T^((a+2)*q) ≤ M*T^(1/(n : ℝ)) :=
      mul_le_mul hKq hTp (by positivity) hM0.le
    _ = _ := by rw [hTeq]

/-- Graph node RIIE2-CIN (source L.2686–2689; review C5), coordinate
helper: retain both clauses of the first-Jacobian comparison. Integration
of the actual source density gives the required exponential width. -/
theorem source_renormalized_width_bound (n : ℕ) (hn : 4 ≤ n)
    {L A eps : ℝ} (hL : L < 0) (hA : 1 ≤ A) (heps : 0 < eps) (heps16 : eps ≤ 1/16)
    (gamma : ℝ → ℝ)
    (comparison : ∀ V ∈ Icc (sourceStripEndpoint n L eps) 0,
      A⁻¹*4^(-((Elem.b0c n)^2+2)) ≤
        (2*|sourceConeCutoff eps|^((Elem.b0c n)^2)/gamma V)^(eps*(2-eps)) ∧
      (2*|sourceConeCutoff eps|^((Elem.b0c n)^2)/gamma V)^(eps*(2-eps)) ≤ 4*A) :
    |sourceRenormalizedCoordinate n eps gamma (sourceStripEndpoint n L eps)| ≤
      (4*A*max 1 (|L|^2))*Real.exp (-(Real.log 2/(n : ℝ))/eps) := by
  obtain ⟨hV,hwidth⟩ := source_strip_endpoint_bound n hn hL heps heps16
  have hA0 : 0 < A := by linarith
  have hnorm : ∀ V ∈ Set.uIoc (0 : ℝ) (sourceStripEndpoint n L eps),
      ‖(2*|sourceConeCutoff eps|^((Elem.b0c n)^2)/gamma V)^(eps*(2-eps))‖ ≤ 4*A := by
    intro V hmem
    have hVI : V ∈ Icc (sourceStripEndpoint n L eps) 0 := by
      rw [Set.uIoc_of_ge hV.le] at hmem
      exact ⟨hmem.1.le,hmem.2⟩
    have hh := comparison V hVI
    have hlower : 0 ≤ A⁻¹*4^(-((Elem.b0c n)^2+2)) := by positivity
    rw [Real.norm_eq_abs,abs_of_nonneg (hlower.trans hh.1)]
    exact hh.2
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  simp only [Real.norm_eq_abs,sub_zero] at hh
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hwidth (by positivity : 0 ≤ 4*A)])

/-- Graph node RIIE2-CIN (review C5): the explicit epsilon cutoff is
chosen before the background gamma trace. It proves strict negativity of
the actual renormalized endpoint, quadratic width, and the RR-F3 half-width
bound from the complete two-sided first-Jacobian comparison. -/
theorem source_width_cutoff (n : ℕ) (hn : 4 ≤ n)
    {L A : ℝ} (hL : L < 0) (hA : 1 ≤ A) :
    let k := Real.log 2/(n : ℝ)
    let Cw := 4*A*max 1 (|L|^2)
    0 < min (1/16 : ℝ) (k^3/(27*(Cw+1))) ∧
    ∀ (eps : ℝ) (gamma : ℝ → ℝ), 0 < eps →
      eps ≤ min (1/16 : ℝ) (k^3/(27*(Cw+1))) →
      ContinuousOn gamma (Icc (sourceStripEndpoint n L eps) 0) →
      (∀ V ∈ Icc (sourceStripEndpoint n L eps) 0,
        A⁻¹*4^(-((Elem.b0c n)^2+2)) ≤
          (2*|sourceConeCutoff eps|^((Elem.b0c n)^2)/gamma V)^(eps*(2-eps)) ∧
        (2*|sourceConeCutoff eps|^((Elem.b0c n)^2)/gamma V)^(eps*(2-eps)) ≤ 4*A) →
      sourceRenormalizedCoordinate n eps gamma (sourceStripEndpoint n L eps) < 0 ∧
      |sourceRenormalizedCoordinate n eps gamma (sourceStripEndpoint n L eps)| ≤ eps^2 ∧
      |sourceRenormalizedCoordinate n eps gamma (sourceStripEndpoint n L eps)|^((1 : ℝ)/2) ≤ eps := by
  dsimp only
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hA0 : 0 < A := by linarith
  have hk : 0 < Real.log 2/(n : ℝ) := div_pos (Real.log_pos (by norm_num)) hn0
  have hCw : 0 ≤ 4*A*max 1 (|L|^2) := by positivity
  refine ⟨by positivity,?_⟩
  intro eps gamma heps hepsCut hgamma comparison
  have heps16 := hepsCut.trans (min_le_left _ _)
  have hepsExp := hepsCut.trans (min_le_right _ _)
  have hs : 0 < eps*(2-eps) := mul_pos heps (by linarith)
  have hlow : 0 < A⁻¹*4^(-((Elem.b0c n)^2+2)) := by positivity
  have hg : ∀ V ∈ Icc (sourceStripEndpoint n L eps) 0, gamma V ≠ 0 := by
    intro V hV hz
    have hh := (comparison V hV).1
    rw [hz,div_zero,Real.zero_rpow hs.ne'] at hh
    exact (not_le_of_gt hlow) hh
  have hdensity : ContinuousOn
      (fun V => (2*|sourceConeCutoff eps|^((Elem.b0c n)^2)/gamma V)^(eps*(2-eps)))
      (Icc (sourceStripEndpoint n L eps) 0) :=
    (continuousOn_const.div hgamma hg).rpow_const (fun _ _ => Or.inr hs.le)
  have hV := (source_strip_endpoint_bound n hn hL heps heps16).1
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hdensity.intervalIntegrable_of_Icc hV.le)
    (fun V hmem => hlow.trans_le (comparison V (Ioo_subset_Icc_self hmem)).1) hV
  have hneg : sourceRenormalizedCoordinate n eps gamma (sourceStripEndpoint n L eps) < 0 := by
    unfold sourceRenormalizedCoordinate
    rw [intervalIntegral.integral_symm]
    linarith
  exact ⟨hneg,exponential_half_width hCw hk heps hepsExp
    (source_renormalized_width_bound n hn hL hA heps heps16 gamma comparison)⟩

end CriticalCollapse.RiiEps
