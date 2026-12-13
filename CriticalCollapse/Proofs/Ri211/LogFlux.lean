module

public import CriticalCollapse.Proofs.Ri211.WeightedSlicing
public import CriticalCollapse.Proofs.Ri211.EnergyLog

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory CentreExt

/-- Graph node RIA-ES: the outgoing logarithmic
Schwarz factor has precisely the source constant 4*L_K after the energy
weight is restored. This algebraic form avoids any division by the radius. -/
theorem riaEs_log_flux_factor {U V R K d δ M gap : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hK : 0 < K) (hVU : V ≤ U) (hU1 : U ≤ 1)
    (hR : 0 ≤ R) (hRU : R ≤ U) (hM : 0 ≤ M) (hgap : 0 ≤ gap) (hgapR : gap ≤ 4*R)
    (hd : d ≤ 1) (hδ : 7/16 ≤ 1-δ) (hbound : K*U^(d+2) ≤ V) :
    let W := R*U^(2*δ)
    let L := Real.sqrt (max 0 (Real.log (1/K)))+Real.sqrt (16/(7*Real.exp 1))
    Real.sqrt (M*W)*(gap*Real.sqrt (U*Real.log (U/V))) ≤ 4*Real.sqrt M*W*L := by
  intro W L
  have hlog : 0 ≤ Real.log (U/V) := Real.log_nonneg ((one_le_div hV).2 hVU)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hmax := riaEs_log_weight hK hU hV hVU hU1 hd hδ hbound
  have hmax0 : 0 ≤ U^(1-δ)*Real.sqrt (Real.log (U/V)) := by positivity
  have hsq : (U^(1-δ)*Real.sqrt (Real.log (U/V)))^2 ≤ L^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmax) (add_nonneg hmax0 hL)]
  rw [mul_pow,Real.sq_sqrt hlog] at hsq
  have hepow : (U^(1-δ))^2*U^(2*δ) = U^2 := by
    rw [← Real.rpow_two,← Real.rpow_mul hU.le,← Real.rpow_add hU]
    norm_num [show (1-δ)*2+2*δ = (2:ℝ) by ring]
  have hmul := mul_le_mul_of_nonneg_right hsq (show 0 ≤ R*U^(2*δ) by positivity)
  have heMul : (U^(1-δ))^2*Real.log (U/V)*(R*U^(2*δ)) = R*U^2*Real.log (U/V) := by
    calc
      _ = R*((U^(1-δ))^2*U^(2*δ))*Real.log (U/V) := by ring
      _ = _ := by rw [hepow]
  rw [heMul] at hmul
  have hRmul := mul_le_mul_of_nonneg_right hRU (show 0 ≤ R*U*Real.log (U/V) by positivity)
  have hmain : R^2*U*Real.log (U/V) ≤ W*L^2 := by
    change R*U^2*Real.log (U/V) ≤ L^2*W at hmul
    nlinarith only [hmul,hRmul]
  have hgapSq : gap^2 ≤ 16*R^2 := by nlinarith only [hgap,hgapR,hR]
  have h1 := mul_le_mul_of_nonneg_right hgapSq (show 0 ≤ (M*W)*(U*Real.log (U/V)) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hmain (show 0 ≤ 16*M*W by positivity)
  have hsMW := Real.sq_sqrt (mul_nonneg hM hW)
  have hsU := Real.sq_sqrt (mul_nonneg hU.le hlog)
  have hsM := Real.sq_sqrt hM
  have hleft : 0 ≤ Real.sqrt (M*W)*(gap*Real.sqrt (U*Real.log (U/V))) := by positivity
  have hright : 0 ≤ 4*Real.sqrt M*W*L := by positivity
  have hSq : (Real.sqrt (M*W)*(gap*Real.sqrt (U*Real.log (U/V))))^2 ≤ (4*Real.sqrt M*W*L)^2 := by
    simp only [mul_pow,hsMW,hsU,hsM]
    nlinarith only [h1,h2]
  exact (sq_le_sq₀ hleft hright).1 hSq

/-- Graph node RIA-ES: the complete double integral of
the outgoing w2 kernel is controlled by 4*L_K*sqrt(M)*W. Only the actual
outgoing L2 flux is used, and the logarithmic constant is explicit. -/
theorem riaEs_w2_integral {u v K R d δ M : ℝ} (huv : u ≤ v) (hv : v < 0)
    (hK : 0 < K) (hU1 : |u| ≤ 1) (hR : 0 ≤ R) (hRU : R ≤ |u|)
    (hM : 0 ≤ M) (hgap : v-u ≤ 4*R) (hd : d ≤ 1) (hδ : 7/16 ≤ 1-δ)
    (hbound : K*|u|^(d+2) ≤ |v|) {b : ℝ × ℝ → ℝ}
    (hb : ContinuousOn b (centreTriangle u v))
    (hflux : ∀ s ∈ Icc u v, (∫ t in s..v, (b (s,t))^2) ≤ M*(R*|u|^(2*δ))) :
    (∫ s in u..v, ∫ t in s..v, Real.sqrt (|s|/|t|)*|b (s,t)|) ≤
      4*Real.sqrt M*(R*|u|^(2*δ))*
        (Real.sqrt (max 0 (Real.log (1/K)))+Real.sqrt (16/(7*Real.exp 1))) := by
  have hu := huv.trans_lt hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hVU : |v| ≤ |u| := by rw [abs_of_neg hu,abs_of_neg hv]; linarith only [huv]
  have hlog : 0 ≤ Real.log (|u|/|v|) := Real.log_nonneg ((one_le_div hV).2 hVU)
  let w := fun p : ℝ × ℝ => Real.sqrt (|p.1|/|p.2|)
  have hw : ContinuousOn w (centreTriangle u v) := by
    apply ContinuousOn.sqrt
    exact continuous_fst.abs.continuousOn.div continuous_snd.abs.continuousOn
      (fun p hp => (abs_pos.mpr (hp.2.2.trans_lt hv).ne).ne')
  have hk : 0 ≤ Real.sqrt (|u| *Real.log (|u|/|v|)) := Real.sqrt_nonneg _
  have hkernel : ∀ s ∈ Icc u v, (∫ t in s..v, (w (s,t))^2) ≤
      (Real.sqrt (|u| *Real.log (|u|/|v|)))^2 := by
    intro s hs
    have hs0 : s < 0 := hs.2.trans_lt hv
    have hsn : 0 < |s| := abs_pos.mpr hs0.ne
    have he : (∫ t in s..v, (w (s,t))^2) = |s| *Real.log (|s|/|v|) := by
      calc
        _ = ∫ t in s..v, |s| *(|t|)⁻¹ := by
          apply intervalIntegral.integral_congr
          intro t ht
          dsimp only [w]
          rw [Real.sq_sqrt (div_nonneg (abs_nonneg _) (abs_nonneg _)),div_eq_mul_inv]
        _ = _ := by rw [intervalIntegral.integral_const_mul,integral_abs_inv hs.2 hv]
    rw [he,Real.sq_sqrt (mul_nonneg hU.le hlog)]
    have hsu : |s| ≤ |u| := by rw [abs_of_neg hs0,abs_of_neg hu]; linarith only [hs.1]
    have hsv : |v| ≤ |s| := by rw [abs_of_neg hs0,abs_of_neg hv]; linarith only [hs.2]
    have hslog : 0 ≤ Real.log (|s|/|v|) := Real.log_nonneg ((one_le_div hV).2 hsv)
    exact mul_le_mul hsu (Real.log_le_log (div_pos hsn hV) (div_le_div_of_nonneg_right hsu hV.le)) hslog hU.le
  have hh := riaEs_outgoing_schwarz huv (show 0 ≤ M*(R*|u|^(2*δ)) by positivity) hw hb
    (continuousOn_const : ContinuousOn (fun _ : ℝ => Real.sqrt (|u| *Real.log (|u|/|v|))) (Icc u v))
    (fun _ _ => hk) hkernel hflux
  simp only [w,abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  rw [intervalIntegral.integral_const] at hh
  simp only [smul_eq_mul] at hh
  have hfac := riaEs_log_flux_factor hU hV hK hVU hU1 hR hRU hM (sub_nonneg.mpr huv) hgap hd hδ hbound
  exact hh.trans hfac

end CriticalCollapse.Ri211
