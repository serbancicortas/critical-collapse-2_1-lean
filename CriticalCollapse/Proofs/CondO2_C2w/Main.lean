module

public import CriticalCollapse.Proofs.Skel.O2_A3
public import CriticalCollapse.Proofs.Skel.O2_BOOT
public import CriticalCollapse.Proofs.Skel.O2_M2
public import CriticalCollapse.Proofs.Skel.O2_C2w
import CriticalCollapse.Proofs.O2Chain.RadiusPerturbation
import CriticalCollapse.Proofs.O2Chain.StripGeometry
import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData O2Chain

set_option autoImplicit false

private theorem firstStrip_subset_sourceStrip {c Λ uIn ε : ℝ} (hε : 0 < ε) :
    RrChainC.firstStrip c Λ uIn ε ⊆ O2Chain.firstStrip c Λ uIn ε := by
  intro p hp
  exact ⟨hp.1.1, hp.1.2.1.trans_lt (uEps_neg hε),
    by simpa only [Eps290.vCurveEps_eq_vCurve, cEps] using hp.1.2.2.1,
    by simpa only [Rrx294.epsilonSeam, Eps290.vCurveEps_eq_vCurve, cEps] using hp.2⟩

/-- Exponentiate a logarithmic difference using its uniform cap, then absorb the
remaining logarithmic weight into the explicit power loss. -/
private theorem weak_difference_of_log {d de A B H ε θ x W : ℝ}
    (hd : 0 < d) (hde : 0 < de) (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hε : 0 ≤ ε) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hx : 0 < x) (hW : 0 ≤ W)
    (hcap : ε * (1 + Real.log (1 / x)) ≤ H) (hdW : d ≤ B * W)
    (hlog : |Real.log de - Real.log d| ≤ A * ε * (1 + Real.log (1 / x))) :
    |de - d| ≤ (Real.exp (A * H) * B * A) * θ⁻¹ * ε * x ^ (-θ) * W := by
  have hlogcap : |Real.log de - Real.log d| ≤ A * H :=
    hlog.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcap hA)
  calc
    _ ≤ Real.exp (A * H) * d * |Real.log de - Real.log d| :=
      o2C2w_radiusDifference d de (A * H) hd hde (mul_nonneg hA hH) hlogcap
    _ ≤ Real.exp (A * H) * (B * W) * (A * ε * (1 + Real.log (1 / x))) := by
      gcongr
    _ ≤ Real.exp (A * H) * (B * W) * (A * ε * (θ⁻¹ * x ^ (-θ))) := by
      gcongr
      exact o2C2w_logLoss x θ hx hθ hθ₁
    _ = _ := by ring

set_option linter.unusedVariables false in
/-- The weak estimates use the global logarithmic clauses supplied in
`Skel.O2_C2w` itself. The bootstrap interface supplies the admissible cutoffs.
The O2-A3 and O2-M2 parameters preserve the requested predecessor interface. -/
theorem O2_C2w_of_skel (h_O2_A3 : Skel.O2_A3) (h_O2_BOOT : Skel.O2_BOOT)
    (h_O2_M2 : Skel.O2_M2) : Skel.O2_C2w := by
  clear h_O2_A3 h_O2_M2
  intro n hn Λ hΛ c α
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)) := by
    change b0c n ^ 2 = _
    rw [b0c_sq_eq n hn]
    field_simp
  have hc₀ : 0 < c ^ 2 := by linarith [(o2J2_positiveGap n hn c hc).1]
  obtain ⟨η₀, hη₀, hη₀max, hboot⟩ := h_O2_BOOT n hn Λ hΛ
  refine ⟨η₀, hη₀, hη₀max, ?_⟩
  intro η hη θ B hB C₀ hC₀ Cb₁ hb₁ Cb₂ hb₂
  obtain ⟨_, _, _, _, _, _, Ub, hUb, E, hE, hEmax, _⟩ := hboot η hη
  obtain ⟨Ug, hUg, hgeometry⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  have hθ : 0 < θ := div_pos hη.1 (by positivity)
  have hθ₁ : θ ≤ 1 := by
    have hα : 0 ≤ α := by change 0 ≤ c ^ 2 * (c ^ 2 + 1); positivity
    change η / (40 * (n : ℝ)) ≤ 1
    apply (div_le_iff₀ (by positivity : 0 < 40 * (n : ℝ))).mpr
    linarith [hη.2.trans hη₀max]
  let A := 2 * C₀
  let K := A + 4 * (n : ℝ) + 2
  let H := 1 + 5 * (Real.log 4 + |Real.log (|Λ|)|) + 3 * Real.log 2
  let Cγ := Real.exp (A * H) * B * A
  let Cr := Real.exp (K * H) * B * K
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hH : 0 ≤ H := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    dsimp [H]
    positivity
  have hCγ : 0 < Cγ := by dsimp [Cγ]; positivity
  have hCr : 0 < Cr := by dsimp [Cr]; positivity
  refine ⟨Cγ + Cr, add_pos hCγ hCr, min Ub Ug, lt_min hUb hUg, E, hE, hEmax, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hbsol _ ε hε d S D Ω r De Ωe re φe hS hesol
    γ γe dv dve Φ E₁ E₂ ell X Y lapseWeight hbg hbootstrap p hp
  have hε₀ : 0 < ε := hε.1
  have hεhalf : ε ≤ 1 / 2 := by
    have hbound : 1 / (200 * (n : ℝ)^2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    exact (hε.2.trans_le ((min_le_left _ _).trans (hEmax.trans hbound))).le
  have hsource := firstStrip_subset_sourceStrip hε.1 hp
  have huIg : uIn ∈ Ico (-Ug) 0 := ⟨(neg_le_neg (min_le_right Ub Ug)).trans huIn.1, huIn.2⟩
  obtain ⟨_, hv, hvu, hu₁⟩ := hgeometry uIn huIg ε ⟨hε.1, hεhalf⟩ p hsource
  have hu : p.1 < 0 := hsource.2.1
  have hx : 0 < |p.1| := abs_pos.mpr hu.ne
  have hy : 0 < |p.2| := abs_pos.mpr hv.ne
  have hvlog : ε * (1 + Real.log (1 / |p.2|)) ≤ H :=
    o2C2w_stripLogCap n hn c Λ ε p.2 hΛ hc hε.1 hεhalf hv hsource.2.2.2
  have hulog : ε * (1 + Real.log (1 / |p.1|)) ≤ H := by
    have h := Real.log_le_log (one_div_pos.mpr hx) (one_div_le_one_div_of_le hy hvu)
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hε₀.le).trans hvlog
  obtain ⟨hr, hre, hdv, hγinv⟩ := hbg p hp
  obtain ⟨_, _, hγlog, hprimed⟩ := hbootstrap p hp
  have huv : p.1 ≤ p.2 := by
    rwa [abs_of_neg hv, abs_of_neg hu, neg_le_neg_iff] at hvu
  have hVneg := b0Vchart_neg (n := n) hv
  have hpP : toUV n p ∈ b0P n uIn V₀ :=
    ⟨hsource.1, hu, (b0Vchart_le_iff (by omega) hu hv).mpr huv, hVneg.le.trans hV₀.le⟩
  have hΩ : 0 < Ω p := by
    change 0 < paperLapse n Ωb p
    exact div_pos (hbsol.2.2.2.2.2.1 _ hpP)
      (mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hVneg.ne) _))
  have hγ : 0 < γ p := div_pos hΩ hr
  have hγe : 0 < γe p := div_pos (hesol.2.2.2.2.2.1 p (hS hp)) hre
  have hγlog' : |Real.log ((γe p)⁻¹) - Real.log ((γ p)⁻¹)| ≤
      A * ε * (1 + Real.log (1 / |p.1|)) := by
    rw [Real.log_inv, Real.log_inv, neg_sub_neg, abs_sub_comm, ← Real.log_div hγe.ne' hγ.ne']
    exact hγlog
  have hγW : 0 ≤ lapseWeight p := by dsimp only [lapseWeight]; positivity
  have hγweak := weak_difference_of_log (inv_pos.mpr hγ) (inv_pos.mpr hγe)
    hA.le hB.le hH hε.1.le hθ hθ₁ hx hγW hulog hγinv hγlog'
  have hraw := o2Mj_radiusLog_from_charts n hn c ε A hc hε.1.le
    (hεhalf.trans (by norm_num)) hA.le hu hv hu₁ hvu hr hre hprimed
  let m := 2 * (n : ℝ) * |p.2| ^ (c ^ 2)
  have hm : 0 < m := mul_pos (by positivity) (Real.rpow_pos_of_pos hy _)
  let dveCommon := chartVPartial n (c ^ 2) De re p
  have hdr : 0 < dv p := mul_pos hm hr
  have hdre : 0 < dveCommon := mul_pos hm hre
  have hcommon : |Real.log dveCommon - Real.log (dv p)| ≤
      K * ε * (1 + Real.log (1 / |p.2|)) := by
    change |Real.log (m * partialV De re p) - Real.log (m * partialV D r p)| ≤ _
    rw [Real.log_mul hm.ne' hre.ne', Real.log_mul hm.ne' hr.ne', add_sub_add_left_eq_sub]
    exact hraw
  have hrW : 0 ≤ X p.1 + Y p.2 := by dsimp only [X, Y]; positivity
  have hrweak := weak_difference_of_log hdr hdre hK.le hB.le hH hε.1.le hθ hθ₁
    hy hrW hvlog hdv hcommon
  intro uStar
  constructor
  · have hC : Cγ ≤ Cγ + Cr := le_add_of_nonneg_right hCr.le
    exact hγweak.trans (by gcongr)
  · rw [show uStar = min |p.1| (|p.2| ^ (c ^ 2 / (c ^ 2 + 2))) from rfl,
      o2C2w_minimumWeight _ _ _ _ hx hy hc₀ hθ]
    have hC : Cr ≤ Cγ + Cr := le_add_of_nonneg_left hCγ.le
    calc
      _ ≤ Cr * θ⁻¹ * ε * |p.2| ^ (-θ) * (X p.1 + Y p.2) := hrweak
      _ = Cr * θ⁻¹ * ε * (X p.1 + Y p.2) * |p.2| ^ (-θ) := by ring
      _ ≤ _ := by gcongr

end CriticalCollapse.Cond
