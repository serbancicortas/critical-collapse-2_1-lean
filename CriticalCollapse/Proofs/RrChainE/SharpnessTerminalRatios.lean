module

public import CriticalCollapse.Proofs.RrChainE.SharpnessRemainders

@[expose] public section
namespace CriticalCollapse.RrChainE

/-- RR-F1-FA (RR-F1-DOWNSTREAM §3.3): after absorbing the exponential
terms into the printed weight, the same inverse-scale lower bound
holds for the ratios with that weight. -/
private theorem ratioOfMajorizedWeight {U q h eps delta k b C K jet good h1 first w : ℝ}
    (hU : 0 < U) (hd : 0 < delta) (he : 0 < eps) (heδ : eps ≤ delta)
    (hk : 0 < k) (hb : 0 < b) (hC : 0 ≤ C) (hK : 0 < K)
    (hδ : 6*(C*K)*delta ≤ k*b) (hscale : U^q ≤ delta*eps)
    (hw : 0 < w) (hmajor : w ≤ K*(U^(h+q)+eps^2*U^h))
    (hjet : jet = good+h1*first) (hh : k*eps ≤ h1)
    (hfirst : b*U^h ≤ |first|) (hgood : |good| ≤ C*w) :
    k*b/(6*delta*K) ≤ |jet|/w := by
  have hr : |good| ≤ (C*K)*(U^(h+q)+eps^2*U^h+0) := by
    simpa [mul_assoc] using hgood.trans (mul_le_mul_of_nonneg_left hmajor hC)
  obtain ⟨hlo,_⟩ := rrF1FA_ratioWithRemainder hU hd he heδ hk.le hb.le
    (mul_nonneg hC hK.le) le_rfl hδ hscale (by positivity : (0 : ℝ) ≤ eps^2*U^h)
    hjet hh hfirst hr
  apply (le_div_iff₀ hw).mpr
  have hp : 0 < U^h := Real.rpow_pos_of_pos hU _
  have hbulk : U^(h+q) ≤ delta*eps*U^h := by
    rw [Real.rpow_add hU,mul_comm (U^h)]
    exact mul_le_mul_of_nonneg_right hscale hp.le
  have hcut : eps^2*U^h ≤ delta*eps*U^h := by
    have h := mul_le_mul_of_nonneg_right heδ he.le
    exact mul_le_mul_of_nonneg_right (by linarith only [h]) hp.le
  have hsum : U^(h+q)+eps^2*U^h ≤ 2*delta*eps*U^h := by linarith only [hbulk,hcut]
  have hratio : 0 ≤ k*b/(6*delta*K) := by positivity
  calc
    (k*b/(6*delta*K))*w ≤ (k*b/(6*delta*K))*(K*(U^(h+q)+eps^2*U^h)) :=
      mul_le_mul_of_nonneg_left hmajor hratio
    _ ≤ (k*b/(6*delta*K))*(K*(2*delta*eps*U^h)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hK.le) hratio
    _ = (k*b/3)*eps*U^h := by field_simp; ring
    _ ≤ (k*b/2)*eps*U^h := by
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hk.le hb.le) he.le) hp.le]
    _ ≤ |jet| := hlo

/-- RR-F1-FA (RR-F1-DOWNSTREAM §3.3): the terminal radius,
mixed-radius and weighted scalar ratios have one common lower bound.
The inputs here are the numerical bounds at the test point. The
mixed jet supplied to the estimate includes the factor of two from
the differentiated radius wave equation. -/
theorem rrF1FA_terminalRatios {U a eps delta k b C B L R F gr gl gf h1 rv lm sf
    corner radiusWeight scalarWeight : ℝ}
    (hU : 0 < U) (hd : 0 < delta) (he : 0 < eps) (heδ : eps ≤ 2*delta)
    (hk : 0 < k) (hb : 0 < b) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hδ : 12*(C*(1+2*B))*delta ≤ k*b) (hscale : U^(a+1) ≤ 2*delta*eps)
    (hcorner0 : 0 ≤ corner) (hR0 : 0 ≤ radiusWeight) (hF0 : 0 ≤ scalarWeight)
    (hcorner : corner ≤ B*eps^2)
    (hradius : radiusWeight ≤ B*eps^2*U^(a+2))
    (hscalar : scalarWeight ≤ B*eps^2*U^(a+3/2))
    (hh : k*eps ≤ h1)
    (hrv : b*U^(a+2) ≤ |rv|) (hlm : b*U^(a+1) ≤ |lm|)
    (hsf : b*U^(a+3/2) ≤ |sf|)
    (hr : R = gr+h1*rv) (hl : 2*L = gl+h1*lm) (hf : F = gf+h1*sf)
    (hgr : |gr| ≤ C*(U^(2*a+3)+U^(a+2)*corner+radiusWeight))
    (hgl : |gl| ≤ C*(U^(2*a+2)+corner*U^(a+1)))
    (hgf : |gf| ≤ C*(U^(2*a+5/2)+scalarWeight)) :
    let wr := U^(2*a+3)+U^(a+2)*corner+radiusWeight
    let wm := U^(2*a+2)+corner*U^(a+1)
    let wf := U^(2*a+5/2)+scalarWeight
    k*b/(24*delta*(1+2*B)) ≤ |R|/wr ∧
      k*b/(24*delta*(1+2*B)) ≤ |L|/wm ∧
      k*b/(24*delta*(1+2*B)) ≤ |F|/wf := by
  intro wr wm wf
  let K := 1+2*B
  have hK : 0 < K := by dsimp [K]; positivity
  have h2δ : 0 < 2*delta := by positivity
  have hδ' : 6*(C*K)*(2*delta) ≤ k*b := by dsimp [K]; linarith only [hδ]
  have hp (x : ℝ) : 0 < U^x := Real.rpow_pos_of_pos hU _
  have maj {h q w : ℝ}
      (hw : w ≤ U^(h+q)+2*B*(eps^2*U^h)) :
      w ≤ K*(U^(h+q)+eps^2*U^h) := by
    apply hw.trans
    dsimp [K]
    nlinarith only [hp (h+q), sq_nonneg eps, hp h,
      mul_nonneg hB (hp (h+q)).le, mul_nonneg (sq_nonneg eps) (hp h).le]
  have hwr : 0 < wr := by dsimp [wr]; positivity
  have hwm : 0 < wm := by dsimp [wm]; positivity
  have hwf : 0 < wf := by dsimp [wf]; positivity
  have hR' : k*b/(6*(2*delta)*K) ≤ |R|/wr := by
    apply ratioOfMajorizedWeight hU h2δ he heδ hk hb hC hK hδ' hscale hwr
      _ hr hh hrv hgr
    apply maj
    dsimp [wr]
    rw [show a+2+(a+1) = 2*a+3 by ring]
    have H := mul_le_mul_of_nonneg_left hcorner (hp (a+2)).le
    linarith only [H,hradius]
  have hL' : k*b/(6*(2*delta)*K) ≤ |2*L|/wm := by
    apply ratioOfMajorizedWeight hU h2δ he heδ hk hb hC hK hδ' hscale hwm
      _ hl hh hlm hgl
    apply maj
    dsimp [wm]
    rw [show a+1+(a+1) = 2*a+2 by ring]
    have H := mul_le_mul_of_nonneg_right hcorner (hp (a+1)).le
    nlinarith only [H,mul_nonneg hB (mul_nonneg (sq_nonneg eps) (hp (a+1)).le)]
  have hF' : k*b/(6*(2*delta)*K) ≤ |F|/wf := by
    apply ratioOfMajorizedWeight hU h2δ he heδ hk hb hC hK hδ' hscale hwf
      _ hf hh hsf hgf
    apply maj
    dsimp [wf]
    rw [show a+3/2+(a+1) = 2*a+5/2 by ring]
    nlinarith only [hscalar,mul_nonneg hB (mul_nonneg (sq_nonneg eps) (hp (a+3/2)).le)]
  have hhalf : k*b/(24*delta*K) = (k*b/(6*(2*delta)*K))/2 := by ring
  change k*b/(24*delta*K) ≤ |R|/wr ∧ _ ∧ _
  rw [hhalf]
  rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),mul_div_assoc 2 |L| wm] at hL'
  exact ⟨(half_le_self (by positivity)).trans hR', by linarith only [hL'],
    (half_le_self (by positivity)).trans hF'⟩

end CriticalCollapse.RrChainE
