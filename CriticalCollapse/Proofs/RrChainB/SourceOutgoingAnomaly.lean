module

public import CriticalCollapse.Proofs.RrChainB.OutgoingPowerWeights
public import CriticalCollapse.Proofs.RrChainB.OutgoingAnomalyMajorant
public import CriticalCollapse.Proofs.RrChainB.OutgoingAnomalyJets
public import CriticalCollapse.Proofs.RrChainB.SourceAnomalyChart

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem GammaCe Rrx294 RrChainC Ri211

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM sections 3.1 and
3.4): on the actual outgoing power image of the prescribed anomaly cone,
the first and second derivatives of H-hat obey both printed weighted
estimates and their uniform epsilon consequences. All anomaly and chart
jets are derived internally from the source radius; the single constant
precedes every source cutoff, cone, epsilon and field. The constant
extension across the earlier seam is handled separately. -/
theorem rrF1ChDef_sourceOutgoingAnomaly {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ C > 0, ∃ U > 0, U ≤ 1 ∧
    ∀ uRR epsRR : ℝ, uRR ≤ U → epsRR ≤ 1/16 →
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-uRR) (0 : ℝ),
    ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
    ∀ S : NonCollapsingSolutionData (uEps eps) (epsilonSeam c L eps) eps L,
    S.domain = regionK (c^2) (curveCoeffEps c L 0) uIn →
    HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
    let m := firstStripIndex c eps
    let a := uEps eps
    let b := epsilonSeam c L eps
    let P := fun v : ℝ => -|v|^(1/(2*m))
    let J := Icc (P a) (P b)
    let H := fun v => eps*(2-eps)*Real.log (2*partialV S.domain S.radius (a,v))
    let Hhat := H ∘ outgoingPowerInverse m
    ContDiffOn ℝ 3 Hhat J ∧ Hhat (P a) = 0 ∧
    derivWithin Hhat J (P a) = 0 ∧
    ∀ V ∈ J,
      |derivWithin Hhat J V| ≤ C*eps*|a|^(c^2+2)/|outgoingPowerInverse m V| ∧
      |derivWithin Hhat J V| ≤ C*eps ∧
      |V| *|iteratedDerivWithin 2 Hhat J V| ≤
        C*eps*|a|^(c^2+2)/|outgoingPowerInverse m V| ∧
      |V| *|iteratedDerivWithin 2 Hhat J V| ≤ C*eps := by
  obtain ⟨CH,hCH,_b0,_hb0,U,hU,hU1,HH⟩ := Prio7.rrF1H_sourceContract hn hL
  obtain ⟨W,hW,HW⟩ := rrF1ChDef_sourcePowerWeights hn hL
  let N := 2*(n : ℝ)
  let K1 := N*CH*W
  let K2 := 2*N^2*CH*W
  let C := 1+K1+K2+(K1+K2)*W
  have hW0 : 0 ≤ W := by linarith only [hW]
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hK1 : 0 ≤ K1 := by dsimp [K1]; positivity
  have hK2 : 0 ≤ K2 := by dsimp [K2]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hsumW : 0 ≤ (K1+K2)*W := mul_nonneg (add_nonneg hK1 hK2) hW0
  have h1C : K1 ≤ C := by dsimp only [C]; linarith only [hK2,hsumW]
  have h2C : K2 ≤ C := by dsimp only [C]; linarith only [hK1,hsumW]
  have h1WC : K1*W ≤ C := by dsimp [C]; nlinarith only [hK1,hK2,mul_nonneg hK2 (by linarith only [hW])]
  have h2WC : K2*W ≤ C := by dsimp [C]; nlinarith only [hK1,hK2,mul_nonneg hK1 (by linarith only [hW])]
  refine ⟨C,hC,U,hU,hU1,?_⟩
  intro uRR epsRR huRR heRR c hc uIn hu eps he S hdom hd m a b P J H Hhat
  have he0 : 0 ≤ eps := he.1.le
  have he16 : eps ≤ 1/16 := (he.2.trans_le (min_le_left _ _)).le.trans heRR
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hparam := rrP_parameterShifts hc0 hc1 he.1.le he16
  let t := (cEps c eps)^2
  have ht1 : t < 1 := hparam.2.2.2.2.1.trans_lt hc1
  have ht0 : 0 ≤ t := sq_nonneg _
  have hm : 0 < m := by dsimp [m,firstStripIndex]; positivity
  have hmrel : (2*m)*(1-t) = 1 := by
    change 2*(1/(2*(1-t)))*(1-t) = 1
    field_simp [(sub_pos.mpr ht1).ne']
  have hq1 : 1 ≤ 2*m := by nlinarith only [hmrel,mul_nonneg hm.le ht0]
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  have hqN : 2*m ≤ N := by
    have hcan : 2*(n : ℝ)*(1-c^2) = 1 := by rw [hc]; field_simp; ring
    have Hmul := mul_le_mul_of_nonneg_left hparam.2.2.2.2.1 (show 0 ≤ 2*(n : ℝ) by positivity)
    have H : (2*(n : ℝ))*(1-t) ≥ 1 := by dsimp [t]; nlinarith only [Hmul,hcan]
    have Heq : 2*m = 1/(1-t) := by dsimp [m,firstStripIndex,t]; field_simp
    rw [Heq]
    exact (div_le_iff₀ (sub_pos.mpr ht1)).2 (by simpa only [N] using H)
  have ha : a < 0 := uEps_neg he.1
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hparam.2.2.2.1])
  have hb : b < 0 := vCurveEps_neg c L eps _ hL hce ha
  have hPa : P a < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _)
  have hPb : P b < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _)
  have hPab : P a < P b := by
    apply neg_lt_neg
    exact Real.rpow_lt_rpow (abs_nonneg b)
      (by rw [abs_of_neg ha,abs_of_neg hb]; exact neg_lt_neg S.hab) (by positivity)
  have hgeom := rrF1ChDef_powerInverseGeometry hm
  have hia : outgoingPowerInverse m (P a) = a := rrF1ChDef_powerInverse_left hm ha
  have hib : outgoingPowerInverse m (P b) = b := rrF1ChDef_powerInverse_left hm hb
  have hmap : MapsTo (outgoingPowerInverse m) J (Icc a b) := by
    intro V hV
    have hV0 : V < 0 := hV.2.trans_lt hPb
    exact ⟨hia ▸ hgeom.2.monotoneOn hPa hV0 hV.1,
      hib ▸ hgeom.2.monotoneOn hV0 hPb hV.2⟩
  have hH3 : ContDiffOn ℝ 3 H (Icc a b) := rrF1ChDef_actualAnomalyC3 S
  have hcomp : ContDiffOn ℝ 3 Hhat J := hH3.comp
    (hgeom.1.mono (fun V hV => hV.2.trans_lt hPb)) hmap
  obtain ⟨Hall,hH0,hh10,_⟩ := HH uRR epsRR huRR heRR c hc uIn hu eps he S hdom hd
  let h1 := fun v => eps*(2-eps)*
    (partialV S.domain (partialV S.domain S.radius) (a,v)/partialV S.domain S.radius (a,v))
  let h2 := fun v => eps*(2-eps)*
    (partialV S.domain (partialV S.domain (partialV S.domain S.radius)) (a,v)/partialV S.domain S.radius (a,v)-
      (partialV S.domain (partialV S.domain S.radius) (a,v)/partialV S.domain S.radius (a,v))^2)
  have hjet := rrF1ChDef_powerAnomalyDerivatives hPab hPb hmap
    (H := H) (h1 := h1) (h2 := h2) (fun v hv => ⟨(Hall v hv).2.1,(Hall v hv).2.2.1⟩)
  have hHatzero : Hhat (P a) = 0 := by
    change H (outgoingPowerInverse m (P a)) = 0
    rw [hia]
    exact hH0
  have hjetzero : derivWithin Hhat J (P a) = 0 := by
    rw [(hjet (P a) ⟨le_rfl,hPab.le⟩).1,hia]
    change h1 a = 0 at hh10
    rw [hh10,mul_zero]
  refine ⟨hcomp,hHatzero,hjetzero,?_⟩
  intro V hV
  let v := outgoingPowerInverse m V
  have hvI := hmap hV
  have hv0 : v < 0 := hvI.2.trans_lt hb
  have hV0 : V < 0 := hV.2.trans_lt hPb
  have hy : |v| = (-V)^(2*m) := by
    change |outgoingPowerInverse m V| = _
    rw [outgoingPowerInverse,abs_neg,abs_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hV0) _)]
  obtain ⟨_,hshift,hnorm⟩ := HW c eps v hc he.1 he16 hvI.2
  have hh1 := (Hall v hvI).2.2.2.2.1
  have hh2 := (Hall v hvI).2.2.2.2.2.1
  change |h1 v| ≤ _ at hh1
  change |h2 v| ≤ _ at hh2
  rw [hy] at hshift hh1 hh2
  have HM := rrF1ChDef_composedAnomalyMajorant (s := c^2) (t := t) (N := N)
    (C := CH) (eps := eps) (A := |a|^(c^2+2)) (W := W)
    (h1 := h1 v) (h2 := h2 v) (neg_pos.mpr hV0) hq1 hqN hmrel hCH.le he.1.le
    (by positivity) (by linarith only [hW]) hshift hh1 hh2
  obtain ⟨e1,e2⟩ := hjet V hV
  change derivWithin Hhat J V = _ at e1
  change iteratedDerivWithin 2 Hhat J V = _ at e2
  have hb1 : |derivWithin Hhat J V| ≤ K1*eps*|a|^(c^2+2)/|v| := by
    rw [e1,hy]
    exact HM.1
  have hb2 : |V| *|iteratedDerivWithin 2 Hhat J V| ≤ K2*eps*|a|^(c^2+2)/|v| := by
    rw [e2,hy,abs_of_neg hV0]
    exact HM.2
  have uni1 : K1*eps*|a|^(c^2+2)/|v| ≤ C*eps := by
    calc
      _ = K1*eps*(|a|^(c^2+2)/|v|) := by ring
      _ ≤ K1*eps*W := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ ≤ C*eps := by nlinarith only [mul_le_mul_of_nonneg_right h1WC he.1.le]
  have uni2 : K2*eps*|a|^(c^2+2)/|v| ≤ C*eps := by
    calc
      _ = K2*eps*(|a|^(c^2+2)/|v|) := by ring
      _ ≤ K2*eps*W := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ ≤ C*eps := by nlinarith only [mul_le_mul_of_nonneg_right h2WC he.1.le]
  exact ⟨hb1.trans (by gcongr),hb1.trans uni1,hb2.trans (by gcongr),hb2.trans uni2⟩

end CriticalCollapse.RrChainB
