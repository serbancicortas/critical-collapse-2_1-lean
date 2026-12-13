module

public import CriticalCollapse.Proofs.RiEps.PowerTransport
public import CriticalCollapse.Proofs.RiEps.CentreGeometry

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph nodes RIE-BC3/RIE-BCU (RIEPS-CLOSE §5.3;
 §4): the integrable first-v scalar weight gives
oscillation at most 2B from the centre. The proof uses the explicit
half-power primitive, including the degenerate centre segment. -/
theorem scalar_centreSegment_bound
    {D : Set (ℝ × ℝ)} {phi : ℝ × ℝ → ℝ} {u v B : ℝ}
    (hphi : ContDiffOn ℝ 1 phi D) (huv : u ≤ v) (hv : v < 0)
    (hB : 0 ≤ B) (hsegment : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hrow : ∀ t ∈ Icc u v,
      |partialV D phi (u,t)| ≤ B*((-u)^(-(1:ℝ)/2)*(-t)^(-(1:ℝ)/2))) :
    |phi (u,v)| ≤ |phi (u,u)|+2*B := by
  have hU : 0 < -u := neg_pos.mpr (huv.trans_lt hv)
  have hcont : ContinuousOn (fun t => phi (u,t)) (Icc u v) :=
    hphi.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsegment
  have hd (t : ℝ) (ht : t ∈ Ioo u v) :
      HasDerivAt (fun t => phi (u,t)) (partialV D phi (u,t)) t := by
    have H := (hphi.differentiableOn (by norm_num) (u,t)
      (hsegment t ⟨ht.1.le,ht.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)).hasDerivWithinAt hsegment
    exact H.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have H := transport_integrablePower_bound huv hv
    (M := B*(-u)^(-(1:ℝ)/2)) (s := (1:ℝ)/2)
    (by positivity) (by norm_num) hcont hd (by
      intro t ht
      simpa only [neg_div,mul_assoc] using hrow t ⟨ht.1.le,ht.2.le⟩)
  have heq : (B*(-u)^(-(1:ℝ)/2)/(1-1/2))*(-u)^(1-(1:ℝ)/2) = 2*B := by
    calc
      _ = (2*B)*((-u)^(-(1:ℝ)/2)*(-u)^(1-(1:ℝ)/2)) := by ring
      _ = _ := by rw [← Real.rpow_add hU]; norm_num
  rwa [heq] at H

/-- Graph node RIE-BCU ( §4, zeroth scalar):
the prescribed logarithmic centre datum and integrable first-v bound
supply the scalar value on the actual epsilon region. No scalar-value
estimate is assumed, and no all-order smoothness is required. -/
theorem scalar_value_onEpsilonRegion
    {uIn uE c Lambda eps d B : ℝ} {O r phi : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Lambda (NCData.regionIEps uIn uE c Lambda eps) O r phi)
    (hd : HasCenterData (NCData.regionIEps uIn uE c Lambda eps) (phiCenterLog d) O r phi)
    (hB : 0 ≤ B) {u v : ℝ}
    (hp : (u,v) ∈ NCData.regionIEps uIn uE c Lambda eps) (hv : v < 0)
    (hrow : ∀ t ∈ Icc u v,
      |partialV (NCData.regionIEps uIn uE c Lambda eps) phi (u,t)| ≤
        B*((-u)^(-(1:ℝ)/2)*(-t)^(-(1:ℝ)/2))) :
    |phi (u,v)| ≤ |d| *|Real.log (-u)|+2*B := by
  have hsegment (t : ℝ) (ht : t ∈ Icc u v) :
      (u,t) ∈ NCData.regionIEps uIn uE c Lambda eps :=
    ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have H := scalar_centreSegment_bound (hs.2.2.2.2.1.of_le (by norm_num))
    hp.2.2.1 hv hB hsegment hrow
  have hc := (hd.2 (u,u) (hsegment u (left_mem_Icc.mpr hp.2.2.1)) rfl).2.1
  rw [hc,phiCenterLog,abs_mul,abs_neg] at H
  exact H

/-- Graph node RIE-BCU ( §4): the logarithmic
scalar value fits the same U^-3 X^(s+3) majorant as all positive-order
frame jets. The coefficient depends only on B, before U, X and d. -/
theorem scalar_value_coarse_majorant (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {U X s d y : ℝ}, 0 < U → U ≤ 1 → 1 ≤ X → 0 ≤ s →
      d^2 ≤ 1 → |y| ≤ |d| *|Real.log U|+2*B →
      |y| ≤ C*U^(-3:ℝ)*X^(s+3) := by
  let C := 1+2*B
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro U X s d y hU hU1 hX hs hd hy
  have hd1 : |d| ≤ 1 := by nlinarith only [sq_abs d,hd,abs_nonneg d]
  have hlog0 : 0 ≤ |Real.log U| := abs_nonneg _
  have hlog : |Real.log U| ≤ U⁻¹ := by
    have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hU)
    rw [Real.log_inv] at H
    rw [abs_of_nonpos (Real.log_nonpos hU.le hU1)]
    linarith only [H]
  have hinv : 1 ≤ U⁻¹ := (one_le_inv₀ hU).2 hU1
  have hpower : U⁻¹ ≤ U^(-3:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num)
  have hXpower : 1 ≤ X^(s+3) := Real.one_le_rpow hX (by linarith only [hs])
  calc
    _ ≤ |d| *|Real.log U|+2*B := hy
    _ ≤ U⁻¹+2*B*U⁻¹ := by
      exact add_le_add ((mul_le_mul_of_nonneg_right hd1 hlog0).trans (by simpa using hlog))
        (le_mul_of_one_le_right (by positivity) hinv)
    _ = C*U⁻¹ := by dsimp only [C]; ring
    _ ≤ C*U^(-3:ℝ) := by gcongr
    _ ≤ _ := le_mul_of_one_le_right (by dsimp only [C]; positivity) hXpower

end CriticalCollapse.RiEps
