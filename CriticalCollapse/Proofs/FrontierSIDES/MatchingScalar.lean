module

public import CriticalCollapse.Proofs.FrontierW74.SignedScalarEndpoint
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveSideFibre

@[expose] public section

namespace CriticalCollapse.FrontierSIDES

open Set GarfEight RrChainB FrontierW74

/-- Graph node RR-64-B2-SIDES (C23 §5.3, error (d)). The full-fibre
RR-64-A scalar bounds can be read on the shortened T2 fibre of another
carrier whose radius and scalar agree on the common Region I domain. -/
theorem rr64b2Sides_transferMatchingScalar {G : Set (ℝ × ℝ)}
    {rA φA φ : ℝ × ℝ → ℝ} {b l v m c C K : ℝ}
    (hm : 0 < m) (hb : b < 0) (hbl : b ≤ l) (hlv : l < v) (hv : v < 0)
    (hφ : EqOn φ φA G) (hG : UniqueDiffOn ℝ G) (hSmooth : ContDiffOn ℝ 3 φ G)
    (hFibre : ∀ w ∈ Icc b v, (b,w) ∈ G) :
    let Q := fun w : ℝ => -|w|^(1/(2*m))
    let V := Q v
    let J₀ := Icc (Q b) V
    let J := Icc (Q l) V
    let W := |V|
    let X := |b|
    let P₀ := fun w => φA (b,outgoingPowerInverse m w)
    let P := fun w => φ (b,outgoingPowerInverse m w)
    let Gar := chartPhi c m b
    0 ≤ C → 0 ≤ K → X ≤ 1 → X/4 ≤ rA (b,v) → W^(m-1) ≤ K*X →
    |iteratedDerivWithin 1 P₀ J₀ V| ≤ C*X^(-(1/2):ℝ)*W^(m-1) →
    |iteratedDerivWithin 2 P₀ J₀ V| ≤ C*X^(-(1/2):ℝ)*W^(m-2) →
    Real.sqrt (rA (b,v))*|iteratedDerivWithin 3 (fun w => P₀ w-Gar w) J₀ V| ≤
      C*W^(2*m-3)*X^(-1:ℝ)*X^(1/2:ℝ) →
    |derivWithin P J V| ≤ C*(W^(m-1)*X^(-(1/2):ℝ)) ∧
    |iteratedDerivWithin 2 P J V| ≤ C*(W^(m-2)*X^(-(1/2):ℝ)) ∧
    |iteratedDerivWithin 3 P J V-iteratedDerivWithin 3 Gar (Iio 0) V| ≤
      (2*C*K)*(W^(m-2)*X^(-(1/2):ℝ)) := by
  intro Q V J₀ J W X P₀ P Gar hC hK hX hr hKcurve h₁ h₂ h₃
  have hl := hlv.trans hv
  have hV : V < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  have hMono : StrictMonoOn Q (Iio 0) := by
    intro x hx y hy hxy
    dsimp only [Q]
    rw [abs_of_neg hx,abs_of_neg hy]
    exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg hxy) (by positivity))
  have hFull : Q b < V := hMono hb hv (hbl.trans_lt hlv)
  have hShort : Q l < V := hMono hl hv hlv
  have hV₀ : V ∈ J₀ := ⟨hFull.le,le_rfl⟩
  have hVJ : V ∈ J := ⟨hShort.le,le_rfl⟩
  have hSub : J ⊆ J₀ := Icc_subset_Icc_left (hMono.monotoneOn hb hl hbl)
  have hNeg : J₀ ⊆ Iio 0 := fun _ ht => ht.2.trans_lt hV
  have hInv := (rrF1ChDef_powerInverseGeometry hm).2.monotoneOn
  have hInvB : outgoingPowerInverse m (Q b) = b := rrF1ChDef_powerInverse_left hm hb
  have hInvV : outgoingPowerInverse m V = v := rrF1ChDef_powerInverse_left hm hv
  have hEq : EqOn P P₀ J₀ := by
    intro w hw
    exact hφ (hFibre _ ⟨hInvB ▸ hInv (hFull.trans hV) (hNeg hw) hw.1,
      hInvV ▸ hInv (hNeg hw) hV hw.2⟩)
  have hReg : ContDiffOn ℝ 3 P J₀ :=
    (rr64A_physicalChartJets (hbl.trans_lt hlv) hv hm hG hSmooth hFibre).2.1
  have hJet (j : ℕ) (hj : j ≤ 3) : iteratedDerivWithin j P J V = iteratedDerivWithin j P₀ J₀ V := by
    calc
      _ = iteratedDerivWithin j P J₀ V := by
        simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
        rw [iteratedFDerivWithin_subset hSub (uniqueDiffOn_Icc hShort) (uniqueDiffOn_Icc hFull)
          (hReg.of_le (by exact_mod_cast hj)) hVJ]
      _ = _ := iteratedDerivWithin_congr hEq hV₀
  have hGar : ContDiffOn ℝ 3 Gar (Iio 0) := by
    have hb₀ : 0 < Real.sqrt (-b) := Real.sqrt_pos.2 (neg_pos.mpr hb)
    have hPow : ContDiffOn ℝ 3 (fun w : ℝ => (-w)^m) (Iio 0) := by
      intro w hw
      exact ((Real.contDiffAt_rpow_const_of_ne (p := m) (n := 3)
        (neg_ne_zero.mpr (show w < 0 from hw).ne)).comp w contDiffAt_id.neg).contDiffWithinAt
    have hf : ContDiffOn ℝ 3 (fun w : ℝ => -2*c*Real.log ((Real.sqrt (-b)+(-w)^m)/2)) (Iio 0) :=
      contDiffOn_const.mul (((contDiffOn_const.add hPow).div_const 2).log fun w hw =>
        (show 0 < (Real.sqrt (-b)+(-w)^m)/2 from div_pos
          (add_pos_of_pos_of_nonneg hb₀ (Real.rpow_nonneg (neg_nonneg.mpr (show w < 0 from hw).le) _))
          two_pos).ne')
    apply hf.congr
    intro w hw
    have hw₀ : w < 0 := hw
    have hs : Real.sqrt ((-w)^(2*m)) = (-w)^m := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul (neg_nonneg.mpr hw₀.le), show 2*m*(1/2:ℝ)=m by ring]
    simp only [Gar,chartPhi,chartV,GarfExact.phi,GarfExact.a,GarfExact.b,neg_neg,hs]
  have hGarJet : iteratedDerivWithin 3 Gar J₀ V = iteratedDerivWithin 3 Gar (Iio 0) V := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hNeg (uniqueDiffOn_Icc hFull) isOpen_Iio.uniqueDiffOn hGar hV₀]
  have hErr : iteratedDerivWithin 3 (fun w => P₀ w-Gar w) J₀ V =
      iteratedDerivWithin 3 P J V-iteratedDerivWithin 3 Gar (Iio 0) V := by
    have hReg₀ : ContDiffOn ℝ 3 P₀ J₀ := hReg.congr hEq.symm
    change iteratedDerivWithin 3 (P₀ - Gar) J₀ V = _
    rw [iteratedDerivWithin_sub hV₀ (uniqueDiffOn_Icc hFull) (hReg₀ V hV₀) ((hGar.mono hNeg) V hV₀),
      ← hJet 3 le_rfl,hGarJet]
  have hOne := hJet 1 (by decide)
  rw [iteratedDerivWithin_one] at hOne
  refine ⟨?_,?_,rr64b2Sides_rawScalarRemainder (abs_pos.mpr hb.ne) hX (abs_pos.mpr hV.ne)
    hC hK hr hKcurve (hErr ▸ h₃)⟩
  · rw [hOne]
    simpa only [mul_left_comm, mul_comm, mul_assoc] using h₁
  · rw [hJet 2 (by decide)]
    simpa only [mul_left_comm, mul_comm, mul_assoc] using h₂

end CriticalCollapse.FrontierSIDES
