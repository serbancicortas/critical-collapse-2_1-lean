module

public import CriticalCollapse.Proofs.RiEps.ThirdRadiusRadialTransport

@[expose] public section
namespace CriticalCollapse.RiEps

open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2): control the third outgoing
radius jet from its terminal trace and the first two gamma weights.
The exact radius-slope normalization gives uniform constants even on
segments with an endpoint on the centre. -/
theorem rieBC3_thirdRadius_bound_onSegment
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L a b v U V w A J : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (hclosure : D ⊆ closure (interior D))
    (hpos : ∀ p ∈ D, 0 < partialV D r p)
    (hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, (t,v) ∈ D)
    (hV : 0 < V) (hVU : V ≤ U) (hlen : b-a ≤ U)
    (hA : 0 ≤ A) (hw : 0 ≤ w)
    (hEnd : |partialV D (partialV D (partialV D r)) (b,v)| ≤ J/V^2)
    (hrows : ∀ t ∈ Icc a b,
      let p := (t,v)
      let P := partialV D r
      let G := fun q => O q/P q
      0 ≤ r p ∧ r p ≤ U ∧ P p ∈ Icc (1/4) (3/4) ∧
      |partialV D P p| ≤ A/V ∧ |G p| ≤ A*w ∧
      |partialV D G p| ≤ A*w/V ∧ |partialV D (partialV D G) p| ≤ A*w/V^2) :
    |partialV D (partialV D (partialV D r)) (a,v)| ≤
      (4*J+|L/2| *(3*A+11*A^2)*(U^2*w))/V^2 := by
  let P := partialV D r
  let K := partialV D P
  let Z := partialV D K
  let G := fun p => O p/P p
  let H := fun p => (L/2)*(r p*partialV D (partialV D G) p+
        2*(r p*K p/P p+P p)*partialV D G p+3*G p*K p)
  let M := |L/2| *((3*A+11*A^2)*(U*w)/V^2)
  have hU : 0 < U := hV.trans_le hVU
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hD := hs.2.1
  have hP : ContDiffOn ℝ 3 P D := contDiffOn_partialV hs.2.2.2.1 hD
  have hK : ContDiffOn ℝ 2 K D := contDiffOn_partialV hP hD
  have hG : ContDiffOn ℝ 3 G D := hs.2.2.1.div hP (fun q hq => (hpos q hq).ne')
  have hG1 : ContDiffOn ℝ 2 (partialV D G) D := contDiffOn_partialV hG hD
  have hG2 : ContDiffOn ℝ 1 (partialV D (partialV D G)) D := contDiffOn_partialV hG1 hD
  have hcP := hP.continuousOn
  have hcK := hK.continuousOn
  have hcr := hs.2.2.2.1.continuousOn
  have hcH : ContinuousOn H D := by
    dsimp only [H]
    exact continuousOn_const.mul
      (((hcr.mul hG2.continuousOn).add
        ((continuousOn_const.mul (((hcr.mul hcK).div hcP
          (fun q hq => (hpos q hq).ne')).add hcP)).mul hG1.continuousOn)).add
        ((continuousOn_const.mul hG.continuousOn).mul hcK))
  have hBound (t : ℝ) (ht : t ∈ Icc a b) : |H (t,v)| ≤ M := by
    let p := (t,v)
    obtain ⟨hr,hrU,hp,hk,hg,hg1,hg2⟩ := hrows t ht
    have hp0 : 0 < P p := hpos p (hseg t ht)
    have hp4 : (P p)⁻¹ ≤ 4 := by
      have h := (inv_le_inv₀ hp0 (by norm_num : (0:ℝ) < 1/4)).2 hp.1
      norm_num at h
      exact h
    have hp1 : P p ≤ 1 := hp.2.trans (by norm_num)
    have hUV : 1 ≤ U/V := (one_le_div hV).2 hVU
    have hAUX : |r p*K p/P p+P p| ≤ (4*A+1)*U/V := by
      calc
        _ ≤ |r p*K p/P p| + |P p| := abs_add_le _ _
        _ = r p*|K p| *(P p)⁻¹ + P p := by
          rw [abs_div,abs_mul,abs_of_nonneg hr,abs_of_pos hp0,div_eq_mul_inv]
        _ ≤ U*(A/V)*4+1 := by gcongr
        _ ≤ U*(A/V)*4+U/V := add_le_add_right hUV _
        _ = _ := by ring
    have hsum (x y z : ℝ) : |x+y+z| ≤ |x|+|y|+|z| :=
      (abs_add_le (x+y) z).trans (add_le_add_left (abs_add_le x y) |z|)
    have hZ : |3*G p*K p| ≤ 3*(A*w)*(A/V) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
      gcongr
    change |H p| ≤ M
    dsimp only [H,M]
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((hsum _ _ _).trans ?_) (abs_nonneg _)
    calc
      _ ≤ U*(A*w/V^2) + 2*((4*A+1)*U/V)*(A*w/V) + 3*(A*w)*(A/V) := by
        rw [abs_mul,abs_of_nonneg hr,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact add_le_add (add_le_add (by gcongr) (by gcongr)) hZ
      _ ≤ U*(A*w/V^2) + 2*((4*A+1)*U/V)*(A*w/V) + 3*(A*w)*(A/V)*(U/V) := by
        have h := mul_le_mul_of_nonneg_left hUV (show 0 ≤ 3*(A*w)*(A/V) by positivity)
        rw [mul_one] at h
        exact add_le_add_right h _
      _ = (3*A+11*A^2)*(U*w)/V^2 := by ring
  have hI := rieBC3_thirdRadius_normalizedIntegral hs hclosure hpos hab hseg
  change Z (a,v)/P (a,v) = Z (b,v)/P (b,v) + ∫ t in b..a, H (t,v) at hI
  have hcont : ContinuousOn (fun t => H (t,v)) (Icc a b) := hcH.comp (by fun_prop) hseg
  have hint : |∫ t in b..a, H (t,v)| ≤ M*(b-a) := by
    rw [intervalIntegral.integral_symm a b,abs_neg]
    calc
      _ ≤ ∫ t in a..b, |H (t,v)| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ _t in a..b, M := intervalIntegral.integral_mono_on hab
        (hcont.abs.intervalIntegrable_of_Icc hab) intervalIntegrable_const hBound
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  have hpa := hpos _ (hseg a ⟨le_rfl,hab⟩)
  have hpA := (hrows a ⟨le_rfl,hab⟩).2.2.1.2.trans (by norm_num : (3:ℝ)/4 ≤ 1)
  have hpB := (hrows b ⟨hab,le_rfl⟩).2.2.1.1
  have hEb : |Z (b,v)/P (b,v)| ≤ 4*(J/V^2) :=
    calc
      _ = |Z (b,v)| /(P (b,v)) := by rw [abs_div,abs_of_pos (hpos _ (hseg b ⟨hab,le_rfl⟩))]
      _ ≤ |Z (b,v)| /(1/4) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hpB
      _ ≤ (J/V^2)/(1/4) := div_le_div_of_nonneg_right hEnd (by norm_num)
      _ = _ := by ring
  have hZa : |Z (a,v)| ≤ |Z (a,v)/P (a,v)| := by
    rw [abs_div,abs_of_pos hpa]
    exact (le_div_iff₀ hpa).2 (mul_le_of_le_one_right (abs_nonneg _) hpA)
  calc
    _ ≤ |Z (a,v)/P (a,v)| := hZa
    _ ≤ |Z (b,v)/P (b,v)| + |∫ t in b..a, H (t,v)| := by rw [hI]; exact abs_add_le _ _
    _ ≤ 4*(J/V^2) + M*(b-a) := add_le_add hEb hint
    _ ≤ 4*(J/V^2) + M*U := by gcongr
    _ = _ := by dsimp [M]; ring

end CriticalCollapse.RiEps
