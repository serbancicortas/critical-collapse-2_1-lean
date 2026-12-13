module

public import CriticalCollapse.Proofs.RrChainB.CurvePowerJets
public import CriticalCollapse.Proofs.RrChainB.CurveCutoff
public import CriticalCollapse.Proofs.P66ExtA.SourceSlices

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- RR-64-A (C1–C4), RR-64A-CLOSE §2.3. A closed negative outgoing
fibre in the physical domain carries the actual power-chart jets
through order three, including at its matching-curve endpoint. -/
theorem rr64A_physicalChartJets {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u a b m : ℝ} (hab : a < b) (hb : b < 0) (hm : 0 < m)
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D)
    (hFibre : ∀ v ∈ Icc a b, (u,v) ∈ D) :
    let A := -|a|^(1/(2*m))
    let B := -|b|^(1/(2*m))
    let J := Icc A B
    let F := fun V => f (u,outgoingPowerInverse m V)
    A < B ∧ ContDiffOn ℝ 3 F J ∧
      ∀ V ∈ J,
        let p := (u,outgoingPowerInverse m V)
        let W := -V
        let j₁ := 2*m*W^(2*m-1)
        let j₂ := -(2*m)*(2*m-1)*W^(2*m-2)
        let j₃ := 2*m*(2*m-1)*(2*m-2)*W^(2*m-3)
        derivWithin F J V = j₁*partialV D f p ∧
        iteratedDerivWithin 2 F J V =
          j₂*partialV D f p+j₁^2*partialV D (partialV D f) p ∧
        iteratedDerivWithin 3 F J V =
          j₃*partialV D f p+3*j₁*j₂*partialV D (partialV D f) p+
            j₁^3*partialV D (partialV D (partialV D f)) p := by
  intro A B J F
  have ha := hab.trans hb
  have hAB : A < B := by
    dsimp only [A,B]
    apply neg_lt_neg
    rw [abs_of_neg ha,abs_of_neg hb]
    exact Real.rpow_lt_rpow (by linarith only [hb]) (by linarith only [hab]) (by positivity)
  have hB : B < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _)
  have hA := hAB.trans hB
  obtain ⟨hInv,hMono⟩ := rrF1ChDef_powerInverseGeometry hm
  have hInvA : outgoingPowerInverse m A = a := rrF1ChDef_powerInverse_left hm ha
  have hInvB : outgoingPowerInverse m B = b := rrF1ChDef_powerInverse_left hm hb
  have hNeg : J ⊆ Iio 0 := fun _ hV => hV.2.trans_lt hB
  have hmap : MapsTo (outgoingPowerInverse m) J (Icc a b) := by
    intro V hV
    exact ⟨hInvA ▸ hMono.monotoneOn hA (hNeg hV) hV.1,
      hInvB ▸ hMono.monotoneOn (hNeg hV) hB hV.2⟩
  let g := fun z => f (u,z)
  have hSlice : MapsTo (fun z : ℝ => (u,z)) (Icc a b) D := fun z hz => hFibre z hz
  have hg : ContDiffOn ℝ 3 g (Icc a b) :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) hSlice
  have hJets := P66ExtA.sourceSlice_partialV_jets hD (uniqueDiffOn_Icc hab) hSlice hf
  refine ⟨hAB,hg.comp (hInv.mono hNeg) hmap,?_⟩
  intro V hV p W j₁ j₂ j₃
  have h1 := hJets 1 (by norm_num) _ (hmap hV)
  have h2 := hJets 2 (by norm_num) _ (hmap hV)
  have h3 := hJets 3 (by norm_num) _ (hmap hV)
  have H := rr64A_curvePowerJets hab hAB hB hmap hg V hV
  rw [show (1:ℕ) = 0+1 by rfl,iteratedDerivWithin_succ,iteratedDerivWithin_zero] at h1
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDerivWithin_succ,
    show (1:ℕ) = 0+1 by rfl,iteratedDerivWithin_succ,iteratedDerivWithin_zero] at h2
  rw [show (3:ℕ) = 2+1 by rfl,iteratedDerivWithin_succ,
    show (2:ℕ) = 1+1 by rfl,iteratedDerivWithin_succ,
    show (1:ℕ) = 0+1 by rfl,iteratedDerivWithin_succ,iteratedDerivWithin_zero] at h3
  simp only [Nat.reduceAdd, Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h1 h2 h3
  exact ⟨H.1.trans (congrArg (j₁ * ·) h1),
    H.2.1.trans (by rw [h1,h2]),
    H.2.2.trans (by rw [h1,h2,h3])⟩


/-- RR-64-A (C1–C4), outgoing derivatives at the actual Region I
matching-curve endpoint, taken on the full closed physical fibre. -/
theorem rr64A_curveEndpointChartJets {n : ℕ} {L c uIn eps u m : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)))
    (huIn : uIn ∈ Ico (-(min 1
      (((2:ℝ)^(33/20:ℝ)*NCData.curveCoeffEps
        (Real.sqrt ((2*(n:ℝ)-1)/(2*(n:ℝ)))) L 0)^(-4/7:ℝ)))) 0)
    (he : eps ∈ Ioc (0:ℝ)
      (min (1/16) (1/(16*(1+|Real.log |L|/Real.log 4|)))))
    (hu : u ∈ Icc uIn (Elem.uEps eps)) (hm : 0 < m)
    {f : ℝ × ℝ → ℝ} :
    let G := NCData.regionIEps uIn (Elem.uEps eps) c L eps
    UniqueDiffOn ℝ G → ContDiffOn ℝ 3 f G →
    let v := NCData.vCurveEps c L eps u
    let p := (u,v)
    let V := -|v|^(1/(2*m))
    let J := Icc (-|u|^(1/(2*m))) V
    let F := fun W => f (u,outgoingPowerInverse m W)
    let W := -V
    let j₁ := 2*m*W^(2*m-1)
    let j₂ := -(2*m)*(2*m-1)*W^(2*m-2)
    let j₃ := 2*m*(2*m-1)*(2*m-2)*W^(2*m-3)
    ContDiffOn ℝ 3 F J ∧
    derivWithin F J V = j₁*partialV G f p ∧
    iteratedDerivWithin 2 F J V = j₂*partialV G f p+j₁^2*partialV G (partialV G f) p ∧
    iteratedDerivWithin 3 F J V =
      j₃*partialV G f p+3*j₁*j₂*partialV G (partialV G f) p+
        j₁^3*partialV G (partialV G (partialV G f)) p := by
  intro G hG hf v p V J F W j₁ j₂ j₃
  have hu0 := hu.2.trans_lt (Elem.uEps_neg he.1)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hPar := Rrx294.rrP_parameterShifts hc0 hc1 he.1.le (he.2.trans (min_le_left _ _))
  have hce : NCData.cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hPar.2.2.2.1])
  have hv0 : v < 0 := NCData.vCurveEps_neg c L eps u hL hce hu0
  have hSize : |v| ≤ |u|/2 := ((rr64A_sourceCurveCutoff hn hL).2 c hc uIn huIn eps he u hu).2
  have huv : u < v := by
    rw [abs_of_neg hv0,abs_of_neg hu0] at hSize
    linarith only [hSize,hu0]
  obtain ⟨hJ,hF,hJets⟩ := rr64A_physicalChartJets huv hv0 hm hG hf
    (fun z hz => ⟨hu.1,hu.2,hz.1,hz.2⟩)
  refine ⟨hF,?_⟩
  have hInv : outgoingPowerInverse m V = v := rrF1ChDef_powerInverse_left hm hv0
  have H := hJets V ⟨hJ.le,le_rfl⟩
  dsimp only at H
  rw [hInv] at H
  exact H

end CriticalCollapse.RrChainB
