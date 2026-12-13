module

public import CriticalCollapse.Proofs.RrChainC.GarfinkleLapseChart
public import CriticalCollapse.Proofs.RrChainC.LeadingCancellation
public import CriticalCollapse.Proofs.RrChainB.CurveGarfinkleChartBounds

@[expose] public section

namespace CriticalCollapse.RrChainC

open Set RrChainB

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM T2, L.1719 and L.1755–1760).
The first and second normalized Garfinkle lapse jets at the curve have
the real-index weights. They may be read on any outgoing sub-fibre
ending at the matching point, including the fibre on a smooth side of
the anomaly chart. -/
theorem rrF1T2_curveGarfinkleLapseWeights {u a b c m N : ℝ}
    (hua : u ≤ a) (hab : a < b) (hb : b < 0)
    (hm : 1 ≤ m) (hmN : m ≤ N) (hc : 2*m*c^2 = 2*m-1) :
    let V := -|b|^(1/(2*m))
    let J := Icc (-|a|^(1/(2*m))) V
    let G := fun w => Real.log (2*m*|w|^(2*m-1)*garfinkleOmega2 c (u,-|w|^(2*m)))
    |derivWithin G J V| ≤ 4*N*|u|^(-1/2:ℝ)*|V|^(m-1) ∧
    |iteratedDerivWithin 2 G J V| ≤ 4*(2*N)^2*|u|^(-1/2:ℝ)*|V|^(m-2) := by
  intro V J G
  have hub := hua.trans_lt hab
  have hu := hub.trans hb
  have ha := hab.trans hb
  have hm0 : 0 < m := by linarith only [hm]
  have hc1 : c^2 ≤ 1 := by
    by_contra! h
    have hpos := mul_pos (show 0 < 2*m by positivity) (sub_pos.mpr h)
    nlinarith only [hpos,hc]
  have hcAbs : |c| ≤ 1 := by
    exact abs_le.mpr ⟨by nlinarith only [hc1, sq_nonneg (c+1)],
      by nlinarith only [hc1, sq_nonneg (c-1)]⟩
  let L := -|u|^(1/(2*m))
  let J₀ := Icc L V
  let f := fun w => GarfExact.phi c (u,outgoingPowerInverse m w)
  have hAb (s : ℝ) (hs : s < b) : -|s|^(1/(2*m)) < V := by
    apply neg_lt_neg
    rw [abs_of_neg (hs.trans hb),abs_of_neg hb]
    exact Real.rpow_lt_rpow (by linarith only [hb]) (by linarith only [hs]) (by positivity)
  have hD := uniqueDiffOn_Icc (hAb a hab)
  have hD₀ := uniqueDiffOn_Icc (hAb u hub)
  have hV0 : V < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _)
  have hL0 : L < 0 := (hAb u hub).trans hV0
  have hJ₀ : J ⊆ J₀ := by
    have hLeft : L ≤ -|a|^(1/(2*m)) := by
      apply neg_le_neg
      rw [abs_of_neg hu,abs_of_neg ha]
      exact Real.rpow_le_rpow (by linarith only [ha]) (by linarith only [hua]) (by positivity)
    exact Icc_subset_Icc_left hLeft
  have hV : V ∈ J := ⟨(hAb a hab).le,le_rfl⟩
  obtain ⟨_,hf,_⟩ := rr64A_physicalChartJets hub hb hm0 GarfExact.garfExact_uniqueDiff
    ((GarfExact.garfExact_smooth c).2.of_le (by norm_num))
    (fun v hv => show (u,v) ∈ GarfExact.D0 from ⟨hv.1,hv.2.trans_lt hb⟩)
  have hj (j : ℕ) (hj3 : j ≤ 3) :
      iteratedDerivWithin j f J V = iteratedDerivWithin j f J₀ V := by
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_subset hJ₀ hD hD₀ (hf.of_le (by exact_mod_cast hj3)) hV]
  have hh (w : ℝ) (hw : w ∈ J) : w < 0 ∧ u ≤ -|w|^(2*m) := by
    have hw₀ := hw.2.trans_lt hV0
    have hv := (rrF1ChDef_powerInverseGeometry hm0).2.monotoneOn hL0 hw₀ (hJ₀ hw).1
    rw [rrF1ChDef_powerInverse_left hm0 hu] at hv
    exact ⟨hw₀,by simpa only [outgoingPowerInverse,abs_of_neg hw₀] using hv⟩
  have heq : EqOn (fun w => garfinklePhi c (u,-|w|^(2*m))) f J := by
    intro w hw
    obtain ⟨hw₀,hwU⟩ := hh w hw
    rw [show f w = GarfExact.phi c (u,-|w|^(2*m)) by
      simp only [f,outgoingPowerInverse,abs_of_neg hw₀]]
    exact GarfProv.phi_eq c ⟨hwU, neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hw₀.ne) _)⟩
  have hG (j : ℕ) (hj0 : 0 < j) :
      iteratedDerivWithin j G J V = -2*c*iteratedDerivWithin j f J V := by
    rw [rrF1T2_garfinkleChartLapseJets hu hm0 hc hh hj0 hV,
      ← iteratedDerivWithin_congr heq hV,
      rrF1T2_garfinkleLeadingJets hu J hj0]
    ring
  obtain ⟨h₁,h₂,_⟩ := rr64A_garfinkleChartScalarBounds hcAbs hm hmN hub hb V (hJ₀ hV)
  have hc₂ : |-2*c| ≤ 2 := by
    rw [abs_mul,abs_of_neg (by norm_num : (-2:ℝ) < 0),neg_neg]
    linarith only [hcAbs]
  rw [← iteratedDerivWithin_one, hG 1 (by decide),hG 2 (by decide), hj 1 (by decide), hj 2 (by decide),
    iteratedDerivWithin_one]
  constructor
  · rw [abs_mul (-2*c),abs_of_neg hV0]
    exact (mul_le_mul hc₂ h₁ (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · rw [abs_mul (-2*c),abs_of_neg hV0]
    exact (mul_le_mul hc₂ h₂ (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end CriticalCollapse.RrChainC
