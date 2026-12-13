module

public import CriticalCollapse.Proofs.RrChainB.ChartRegionIBounds
public import CriticalCollapse.Proofs.RrChainB.OutgoingPowerWeights
public import CriticalCollapse.Proofs.RrChainB.OutgoingAnomalyMajorant
public import CriticalCollapse.Proofs.RrChainB.OutgoingAnomalyJets
public import CriticalCollapse.Proofs.RrChainB.SourceAnomalyChart
public import CriticalCollapse.Proofs.RrChainB.ChartSubinterval
public import CriticalCollapse.Proofs.RrChainB.StripChartImage
public import CriticalCollapse.Proofs.RrChainA.AnomalyOnCone

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem GammaCe Rrx294 RrChainC Ri211 Riabc272 Ria279 DoubleNull

/-- RR-F1-CH-DEF: the cone chart and its estimates use the Region I
threshold in the inherited source minimum. -/
private theorem rrF1ChDef_regionIPowerAnomaly {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ C > 0, ∀ uOther epsOther : ℝ,
    let uRR := min (rr63RegionICutoff hn hL) uOther
    let epsRR := min (1/16 : ℝ) epsOther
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
      |V| *|iteratedDerivWithin 2 Hhat J V| ≤ C*eps ∧
      |Hhat V| ≤ Real.log 2 := by
  obtain ⟨CH,hCH,HH⟩ := rrF1ChDef_regionIAnomaly hn hL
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
  refine ⟨C,hC,?_⟩
  intro uOther epsOther uRR epsRR c hc uIn hu eps he S hdom hd m a b P J H Hhat
  have he0 : 0 ≤ eps := he.1.le
  have he16 : eps ≤ 1/16 := he.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have hcut : |uIn| ≤ rr63RegionICutoff hn hL := by
    rw [abs_of_neg hu.2]
    have h := min_le_left (rr63RegionICutoff hn hL) uOther
    change uRR ≤ _ at h
    linarith only [hu.1,h]
  have hs := LocRi191.gtContU_solution_two S.solution
  have hsR := hs
  have hdR := hd
  rw [hdom] at hsR hdR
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
  let h1 := fun v => eps*(2-eps)*
    (partialV S.domain (partialV S.domain S.radius) (a,v)/partialV S.domain S.radius (a,v))
  let h2 := fun v => eps*(2-eps)*
    (partialV S.domain (partialV S.domain (partialV S.domain S.radius)) (a,v)/partialV S.domain S.radius (a,v)-
      (partialV S.domain (partialV S.domain S.radius) (a,v)/partialV S.domain S.radius (a,v))^2)
  have Hall (v : ℝ) (hv : v ∈ Icc a b) :=
    HH c uIn hc hu.2 hcut S.OmegaSq S.radius S.phi hsR hdR eps ⟨he0,he1⟩
      (a,v) (hdom ▸ S.cone v hv)
  have hjet := rrF1ChDef_powerAnomalyDerivatives hPab hPb hmap
    (H := H) (h1 := h1) (h2 := h2)
    (fun v hv => ⟨RrChainA.rrF1H_firstDerivative S hv,RrChainA.rrF1H_secondDerivative S hv⟩)
  have hvertex := S.cone a ⟨le_rfl,S.hab.le⟩
  have hzero := (hd.1 _ hvertex).2.mpr rfl
  have hom := (hd.2 _ hvertex rfl).2.2.2.2.1
  have hOmV := (hd.2 _ hvertex rfl).2.2.2.2.2.2
  have hlog : partialV S.domain (fun q => Real.log (S.OmegaSq q)) (a,a) = 0 := by
    rw [GT03.partialV_log (hs.2.1 _ hvertex) (hs.2.2.1.differentiableOn (by norm_num) _ hvertex)
      (hs.2.2.2.2.2.1 _ hvertex).ne',hom,hOmV]
    norm_num
  have hconstraint := (BPIds2.gt04_constraints_of_ray hs.2.1
    (hs.2.2.2.1.of_le (by norm_num)) (hs.2.2.1.of_le (by norm_num)) hvertex
    (hs.2.2.2.2.2.1 _ hvertex) (hs.2.2.2.2.2.2 _ hvertex).2.2.2.1
    (hs.2.2.2.2.2.2 _ hvertex).2.2.2.2).2
  dsimp only [GT03.constraintV] at hconstraint
  rw [hzero,hlog] at hconstraint
  have hrvv : partialV S.domain (partialV S.domain S.radius) (a,a) = 0 := by
    linarith only [hconstraint]
  have hh10 : h1 a = 0 := by simp only [h1,hrvv,zero_div,mul_zero]
  have hHatzero : Hhat (P a) = 0 := by
    change H (outgoingPowerInverse m (P a)) = 0
    rw [hia]
    exact Rrx294.r63b1_anomalyVertex eps S.dRadius_vertex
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
  have hh1 := (Hall v hvI).2.1
  have hh2 := (Hall v hvI).2.2.1
  have hs0 := (Hall v hvI).2.2.2
  rw [← hdom] at hh1 hh2 hs0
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
  exact ⟨hb1.trans (by gcongr),hb1.trans uni1,hb2.trans (by gcongr),hb2.trans uni2,hs0⟩

/-- RR-F1-CH-DEF (RR-F1-DOWNSTREAM §§3.1 and 3.4): the outgoing chart
and both one-sided conversions on the entire source range. The displayed
minima are P63 §2.9: uOther collects the remaining inherited cone
thresholds and epsOther collects the inherited ε terms besides 1/16.
There is no chart-specific cutoff or threshold comparison premise. -/
theorem rrF1ChDef_inheritedRange {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ C > 0, ∀ uOther epsOther : ℝ,
    let uRR := min (rr63RegionICutoff hn hL) uOther
    let epsRR := min (1/16 : ℝ) epsOther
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
    let E := fun V => if P a < V then Hhat V else Hhat (P a)
    let F := renormalizedV E (P b)
    P a < P b ∧ P b < 0 ∧ Hhat (P a) = 0 ∧ derivWithin Hhat J (P a) = 0 ∧
    ContDiffOn ℝ 3 E J ∧
    (∀ V ∈ J,
      |derivWithin E J V| ≤ C*eps*|a|^(c^2+2)/|outgoingPowerInverse m V| ∧
      |derivWithin E J V| ≤ C*eps ∧
      |V| *|iteratedDerivWithin 2 E J V| ≤ C*eps) ∧
    F (P b) = P b ∧
    (∀ O R V : ℝ, 0 < O →
      Real.log (O*Real.exp (-E V)) = Real.log O-E V ∧
      (O*Real.exp (-E V))/(Real.exp (-E V)*R) = O/R) ∧
    (∀ f : ℝ → ℝ, ContDiffOn ℝ 3 f J → ∀ V ∈ J,
      let fi := Function.invFunOn F J
      let K := Icc (F (P a)) (P b)
      iteratedDerivWithin 3 (f ∘ fi) K (F V) =
        Real.exp (-3*E V)*(iteratedDerivWithin 3 f J V-
          3*derivWithin E J V*iteratedDerivWithin 2 f J V+
          (2*(derivWithin E J V)^2-iteratedDerivWithin 2 E J V)*derivWithin f J V)) ∧
    (∀ p ∈ firstStrip c L uIn eps, p.2 < 0 ∧
      ∃ A < P a, P p.2 ∈ Icc A (P b)) ∧
    ∀ A : ℝ, A < P a →
      ContDiffOn ℝ 1 E (Icc A (P b)) ∧
      IsIncrDiffeoOn 2 F (Function.invFunOn F (Icc A (P b)))
        (Icc A (P b)) (Icc (F A) (P b)) ∧
      HasDerivAt F 1 (P a) ∧
      (∀ V ∈ Icc A (P b),
        E V = (if a < outgoingPowerInverse m V then H (outgoingPowerInverse m V) else H a) ∧
        HasDerivWithinAt F (Real.exp (E V)) (Icc A (P b)) V ∧
        (1/2 : ℝ) ≤ Real.exp (E V) ∧ Real.exp (E V) ≤ 2 ∧
        (1/2 : ℝ)*|V| ≤ |F V| ∧ |F V| ≤ 2*|V| ∧
        |derivWithin E (Icc A (P b)) V| ≤ C*eps ∧
        |derivWithin E (Icc A (P b)) V| ≤
          C*eps*|a|^(c^2+2)/|outgoingPowerInverse m V|) ∧
      (∀ V ∈ Icc A (P a), iteratedDerivWithin 2 E (Icc A (P a)) V = 0) ∧
      (∀ d e : ℝ, A ≤ d → d < e → e ≤ P b → (e ≤ P a ∨ P a ≤ d) →
        IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc d e))
          (Icc d e) (Icc (F d) (F e)) ∧
        ∀ f : ℝ → ℝ, ContDiffOn ℝ 3 f (Icc d e) → ∀ V ∈ Icc d e,
          let fi := Function.invFunOn F (Icc d e)
          let K := Icc (F d) (F e)
          ContDiffOn ℝ 3 (f ∘ fi) K ∧
          iteratedDerivWithin 3 (f ∘ fi) K (F V) =
            Real.exp (-3*E V)*(iteratedDerivWithin 3 f (Icc d e) V-
              3*derivWithin E (Icc d e) V*iteratedDerivWithin 2 f (Icc d e) V+
              (2*(derivWithin E (Icc d e) V)^2-iteratedDerivWithin 2 E (Icc d e) V)*
                derivWithin f (Icc d e) V)) := by
  obtain ⟨C,hC,HH⟩ := rrF1ChDef_regionIPowerAnomaly hn hL
  refine ⟨C,hC,?_⟩
  intro uOther epsOther uRR epsRR c hc uIn hu eps he S hdom hd m a b P J H Hhat E F
  obtain ⟨hH3,hHz,hHdz,Hbounds⟩ := HH uOther epsOther c hc uIn hu eps he S hdom hd
  change ContDiffOn ℝ 3 Hhat J at hH3
  change Hhat (P a) = 0 at hHz
  change derivWithin Hhat J (P a) = 0 at hHdz
  have he0 : 0 ≤ eps := he.1.le
  have he16 : eps ≤ 1/16 := he.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hparam := rrP_parameterShifts hc0 hc1 he.1.le he16
  have ht1 : (cEps c eps)^2 < 1 := hparam.2.2.2.2.1.trans_lt hc1
  have hm : 0 < m := by dsimp [m,firstStripIndex]; positivity
  have ha : a < 0 := uEps_neg he.1
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hparam.2.2.2.1])
  have hb : b < 0 := vCurveEps_neg c L eps _ hL hce ha
  have hPa : P a < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _)
  have hPb : P b < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _)
  have hPab : P a < P b := by
    apply neg_lt_neg
    exact Real.rpow_lt_rpow (abs_nonneg b)
      (by rw [abs_of_neg ha,abs_of_neg hb]; exact neg_lt_neg S.hab) (by positivity)
  have hg := (rrF1ChDef_powerInverseGeometry hm).2
  have hia : outgoingPowerInverse m (P a) = a := rrF1ChDef_powerInverse_left hm ha
  have hib : outgoingPowerInverse m (P b) = b := rrF1ChDef_powerInverse_left hm hb
  have hmap : MapsTo (outgoingPowerInverse m) J (Icc a b) := by
    intro V hV
    have hV0 : V < 0 := hV.2.trans_lt hPb
    exact ⟨hia ▸ hg.monotoneOn hPa hV0 hV.1,hib ▸ hg.monotoneOn hV0 hPb hV.2⟩
  have hER : EqOn E Hhat J := by
    intro V hV
    dsimp only [E]
    by_cases hlt : P a < V
    · simp only [ite_eq_left hlt]
    · have heq : V = P a := le_antisymm (not_lt.mp hlt) hV.1
      simp only [heq,lt_self_iff_false,ite_false]
  have hE3 : ContDiffOn ℝ 3 E J := hH3.congr hER
  have hejet (V : ℝ) (hV : V ∈ J) :
      derivWithin E J V = derivWithin Hhat J V ∧
      iteratedDerivWithin 2 E J V = iteratedDerivWithin 2 Hhat J V :=
    ⟨derivWithin_congr hER (hER hV),iteratedDerivWithin_congr hER hV⟩
  refine ⟨hPab,hPb,hHz,hHdz,hE3,?_,rrF1ChDef_normalization E (P b),?_,?_,?_,?_⟩
  · intro V hV
    obtain ⟨e1,e2⟩ := hejet V hV
    rw [e1,e2]
    exact ⟨(Hbounds V hV).1,(Hbounds V hV).2.1,(Hbounds V hV).2.2.2.1⟩
  · intro O R V hO
    exact rrF1ChDef_lapse hO
  · intro f hf V hV fi K
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
      rrF1ChDef_actualThird hPab (hE3.of_le (by norm_num)) hf hV
  · exact rrF1ChDef_actualStripImage hn hL hc he.1 he16
  · intro A hA
    have hseam := rrF1ChDef_seamChart hA hPab (hH3.of_le (by norm_num)) hHdz
    change ContDiffOn ℝ 1 E (Icc A (P b)) ∧
      IsIncrDiffeoOn 2 F (Function.invFunOn F (Icc A (P b)))
        (Icc A (P b)) (Icc (F A) (P b)) ∧
      HasDerivAt F (Real.exp (Hhat (P a))) (P a) at hseam
    have hsize : ∀ V ∈ Icc A (P b), |E V| ≤ Real.log 2 := by
      intro V hV
      by_cases hlt : P a < V
      · have hVR : V ∈ J := ⟨hlt.le,hV.2⟩
        have Hsize := (Hbounds V hVR).2.2.2.2
        change |Hhat V| ≤ Real.log 2 at Hsize
        simpa only [E,ite_eq_left hlt] using Hsize
      · simp only [E,ite_eq_right hlt,hHz,abs_zero]
        exact Real.log_nonneg (by norm_num)
    refine ⟨hseam.1,hseam.2.1,by simpa only [hHz,Real.exp_zero] using hseam.2.2,?_,?_,?_⟩
    · intro V hV
      have hV0 : V < 0 := hV.2.trans_lt hPb
      have hext : E V = (if a < outgoingPowerInverse m V then H (outgoingPowerInverse m V) else H a) := by
        by_cases hlt : P a < V
        · have hvlt : a < outgoingPowerInverse m V := hia ▸ hg hPa hV0 hlt
          simp only [E,ite_eq_left hlt,ite_eq_left hvlt,Hhat,Function.comp_apply]
        · have hvle : outgoingPowerInverse m V ≤ a := hia ▸ hg.monotoneOn hV0 hPa (not_lt.mp hlt)
          have hval : Hhat (P a) = H a := by change H (outgoingPowerInverse m (P a)) = H a; rw [hia]
          simp only [E,ite_eq_right hlt,ite_eq_right (not_lt.mpr hvle),hval]
      have hJac := rrF1ChDef_jacobianBounds (hsize V hV)
      have hcomp := rrF1ChDef_comparability hPb.le hV hseam.1.continuousOn hsize
      have hfirstBound : |derivWithin E (Icc A (P b)) V| ≤ C*eps ∧
          |derivWithin E (Icc A (P b)) V| ≤
            C*eps*|a|^(c^2+2)/|outgoingPowerInverse m V| := by
        by_cases hright : P a ≤ V
        · have hVR : V ∈ J := ⟨hright,hV.2⟩
          have hsub : J ⊆ Icc A (P b) := Icc_subset_Icc hA.le le_rfl
          have heq := derivWithin_subset hsub (uniqueDiffOn_Icc hPab V hVR)
            (hseam.1.differentiableOn (by norm_num) V hV)
          rw [← heq,(hejet V hVR).1]
          exact ⟨(Hbounds V hVR).2.1,(Hbounds V hVR).1⟩
        · have hVL : V ∈ Icc A (P a) := ⟨hV.1,(not_le.mp hright).le⟩
          have hEL : EqOn E (fun _ => Hhat (P a)) (Icc A (P a)) := by
            intro W hW
            simp only [E,ite_eq_right (not_lt.mpr hW.2)]
          have heq := derivWithin_subset (Icc_subset_Icc le_rfl hPab.le)
            (uniqueDiffOn_Icc hA V hVL)
            (hseam.1.differentiableOn (by norm_num) V hV)
          rw [← heq,derivWithin_congr hEL (hEL hVL),derivWithin_fun_const]
          simp only [Pi.zero_apply,abs_zero]
          constructor <;> positivity
      exact ⟨hext,rrF1ChDef_hasDerivWithinAt hseam.1.continuousOn hV,
        hJac.1,hJac.2,hcomp.1,hcomp.2,hfirstBound.1,hfirstBound.2⟩
    · intro V hV
      have hEL : EqOn E (fun _ => Hhat (P a)) (Icc A (P a)) := by
        intro W hW
        simp only [E,ite_eq_right (not_lt.mpr hW.2)]
      rw [iteratedDerivWithin_congr hEL hV]
      simp only [iteratedDerivWithin_const,OfNat.ofNat_ne_zero,ite_false]
    · intro d e hAd hde heB hside
      have hsub : Icc d e ⊆ Icc A (P b) := Icc_subset_Icc hAd heB
      have hEside : ContDiffOn ℝ 3 E (Icc d e) := by
        rcases hside with hleft | hright
        · apply (contDiffOn_const (c := Hhat (P a))).congr
          intro W hW
          simp only [E,ite_eq_right (not_lt.mpr (hW.2.trans hleft))]
        · exact hE3.mono (Icc_subset_Icc hright heB)
      have hFside : ∀ W ∈ Icc d e, HasDerivWithinAt F (Real.exp (E W)) (Icc d e) W :=
        fun W hW => (rrF1ChDef_hasDerivWithinAt hseam.1.continuousOn (hsub hW)).mono hsub
      refine ⟨rrF1ChDef_subintervalDiffeomorphism hde 3 hEside hFside,?_⟩
      intro f hf V hV fi K
      exact rrF1ChDef_subintervalThird hde (hEside.of_le (by norm_num)) hFside hf hV

end CriticalCollapse.RrChainB
