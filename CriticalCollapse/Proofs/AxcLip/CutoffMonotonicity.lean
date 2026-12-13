module

public import CriticalCollapse.Proofs.AxcLip.Constants

@[expose] public section

namespace CriticalCollapse.AxcLip

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 constant order L.286-L.289;
review C-4): eta_L is nonincreasing in E0, Pi and G, with the slopes,
edge interval and |Lambda| fixed. This applies to arbitrary upper bounds,
as required by the uniqueness consumer. -/
theorem etaL_antitone_bounds {ηe a b L E E' P P' G G' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hE : 0 < E)
    (hP : 0 < P) (hG : 0 < G) (hEE : E ≤ E') (hPP : P ≤ P') (hGG : G ≤ G') :
    etaL ηe a b E' L P' G' ≤ etaL ηe a b E L P G := by
  have hE' : 0 < E' := hE.trans_le hEE
  have hP' : 0 < P' := hP.trans_le hPP
  have hG' : 0 < G' := hG.trans_le hGG
  have hγ : 0 ≤ slopeGamma a b := (by norm_num : (0 : ℝ) ≤ 1).trans (slopeGamma_one_le ha hb)
  have hm : 0 < slopeMin a b := lt_min ha hb
  have hq : qBound E (slopeGamma a b) P ≤ qBound E' (slopeGamma a b) P' := by
    unfold qBound
    gcongr
  have hsum : qBound E (slopeGamma a b) P + 2 * slopeGamma a b * P ≤
      qBound E' (slopeGamma a b) P' + 2 * slopeGamma a b * P' := by gcongr
  have hs0 : 0 < qBound E (slopeGamma a b) P + 2 * slopeGamma a b * P := by
    unfold qBound
    positivity
  have hμ : normWeight E' (slopeGamma a b) P' ≤ normWeight E (slopeGamma a b) P := by
    unfold normWeight
    gcongr
  have hC : transportConstant E (slopeGamma a b) P ≤ transportConstant E' (slopeGamma a b) P' := by
    unfold transportConstant
    gcongr
  have hC0 := transportConstant_pos hE hγ hP.le
  have hC0' := transportConstant_pos hE' hγ hP'.le
  have hμ0 := normWeight_pos hE hγ hP.le
  have hμ0' := normWeight_pos hE' hγ hP'.le
  have hexp : expBound E ≤ expBound E' := by
    unfold expBound
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp0 : 0 < expBound E := Real.exp_pos _
  have hexp0' : 0 < expBound E' := Real.exp_pos _
  have hgeo : (1 / 50) * slopeMin a b / (E' + G') ≤ (1 / 50) * slopeMin a b / (E + G) := by
    gcongr
  have hGcut : (Real.sqrt G')⁻¹ ≤ (Real.sqrt G)⁻¹ := by gcongr
  have hCPcut : slopeMin a b * normWeight E' (slopeGamma a b) P' /
      (12 * transportConstant E' (slopeGamma a b) P') ≤
      slopeMin a b * normWeight E (slopeGamma a b) P /
        (12 * transportConstant E (slopeGamma a b) P) := by
    gcongr
  have hPcut : slopeMin a b / (12 * P' * (E' + 6 * slopeGamma a b * P')) ≤
      slopeMin a b / (12 * P * (E + 6 * slopeGamma a b * P)) := by gcongr
  have hecut : (Real.sqrt (6 * L * expBound E'))⁻¹ ≤
      (Real.sqrt (6 * L * expBound E))⁻¹ := by gcongr
  have hrcut : (Real.sqrt (4 * L * expBound E' * (1 + a + b)))⁻¹ ≤
      (Real.sqrt (4 * L * expBound E * (1 + a + b)))⁻¹ := by gcongr
  exact min_le_min le_rfl (min_le_min le_rfl (min_le_min hgeo
    (min_le_min hGcut (min_le_min hCPcut (min_le_min hPcut (min_le_min hecut hrcut))))))

end CriticalCollapse.AxcLip
