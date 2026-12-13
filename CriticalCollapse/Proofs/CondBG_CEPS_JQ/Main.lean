module

public import CriticalCollapse.Proofs.Skel.BG_CEPS_JQ
public import CriticalCollapse.Proofs.Skel.O2_ID
import CriticalCollapse.Proofs.FrontierGT.BackgroundCurve
import CriticalCollapse.Proofs.CondBG_CEPS_JQ.Bulk
import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 B0x287 Elem Geom NCData Ri211 O2Chain Model2
open MiscBGB

set_option autoImplicit false

private theorem curveSource_integrable {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ d u b v : ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ) (hub : u ≤ b)
    (hLine : ∀ t ∈ Icc u b, (t, v) ∈ D ∧ 0 < partialV D r (t, v))
    (hReciprocal : ContinuousOn (fun t =>
      (renormLapse D Ω r (t, v) / renormLapse D Ω r (t, vCurve d Λ t))⁻¹)
      (Icc u b)) :
    IntervalIntegrable (fun t => |Λ| / 4 * |t| * renormLapse D Ω r (t, vCurve d Λ t))
      volume u b := by
  have hTrace : ContinuousOn (fun t : ℝ => (t, v)) (Icc u b) := by fun_prop
  have hMap : MapsTo (fun t => (t, v)) (Icc u b) D := fun t ht => (hLine t ht).1
  have hRadius := (Calc.contDiffOn_partialV hSol.2.1 (n := 2)
    (hSol.2.2.2.1.of_le (by norm_num))).continuousOn.comp hTrace hMap
  have hLapse : ContinuousOn (fun t => renormLapse D Ω r (t, v)) (Icc u b) :=
    (hSol.2.2.1.continuousOn.comp hTrace hMap).div hRadius (fun t ht => (hLine t ht).2.ne')
  have hCurve : ContinuousOn (fun t => renormLapse D Ω r (t, vCurve d Λ t)) (Icc u b) := by
    apply (hReciprocal.mul hLapse).congr
    intro t ht
    have hPos : 0 < renormLapse D Ω r (t, v) :=
      div_pos (hSol.2.2.2.2.2.1 _ (hLine t ht).1) (hLine t ht).2
    simp only [Pi.mul_apply]
    rw [inv_div, div_mul_cancel₀ _ hPos.ne']
  exact ((continuousOn_id.abs.const_mul (|Λ| / 4)).mul hCurve).intervalIntegrable_of_Icc hub

private theorem backgroundCurveSource_of_O2_ID (h_O2_ID : Skel.O2_ID)
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0,
    ∀ uIn ∈ Ico (-U) 0, -1 < uIn → ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      let c := b0c n
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      HasCenterData D (phiCenterLog c) Ω r (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) e,
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      d ≠ 0 →
      (∀ z ∈ S, z ∈ D ∧ 0 < partialV D r z) →
    ∀ p ∈ S,
      let b := uCurve d Λ p.2
      p.1 ≤ b → b ≤ uEps ε →
      (∀ t ∈ Icc p.1 b, (t, p.2) ∈ D ∧ 0 < partialV D r (t, p.2)) →
      IntervalIntegrable (fun t => |Λ| / 4 * |t| * renormLapse D Ω r (t, vCurve d Λ t))
        volume p.1 b := by
  obtain ⟨η₀, hη₀, _, hAt⟩ := h_O2_ID n hn Λ hΛ
  obtain ⟨U, hU, e, he, _, _, H⟩ := hAt η₀ ⟨hη₀, le_rfl⟩
  refine ⟨U, hU, e, he, ?_⟩
  intro uIn huIn huIn₁ V₀ hV₀ Ωb rb φb hSol c D Ω r hCenter ε hε d S hd hStrip
    p hp b hub hbEnd hLine
  rcases hub.lt_or_eq with hlt | heq
  · have hEnd := uEps_neg hε.1
    have hIn : uIn < uEps ε := hp.1.1.trans_lt (hlt.trans_le hbEnd)
    have hε' : ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)) :=
      ⟨hε.1, lt_min hε.2 ((bn01_between_iff huIn.2 huIn₁ hε.1).mp ⟨hIn, hEnd⟩)⟩
    have hCurve := BgCepsJq.firstStrip_epsilon_curve_eq (Lambda := Λ) hd
    have hNeg (t : ℝ) (ht : t < 0) : vCurve d Λ t < 0 :=
      hCurve t ▸ vCurveEps_neg c Λ ε t hΛ hd ht
    have hMatching : ∀ t ∈ Icc uIn (uEps ε), (t, vCurve d Λ t) ∈ S := by
      intro t ht
      have hTop : vCurve d Λ t ≤ vCurve d Λ (uEps ε) := by
        apply (Riixi300.vCurve_le_iff_le_uCurve hd hΛ (ht.2.trans_lt hEnd) (hNeg _ hEnd)).2
        rw [Riid288.uCurve_vCurve (sq_pos_of_ne_zero hd) hΛ hEnd]
        exact ht.2
      exact ⟨⟨ht.1, ht.2, (hCurve t).le, (hNeg _ (ht.2.trans_lt hEnd)).le⟩,
        hTop.trans (hCurve _).symm.le⟩
    let φ := φb ∘ toUV n
    have hPaper := LocRi191.gtContU_solution_two
      (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV₀ hSol).1
    obtain ⟨_, _, _, _, _, _, _, _, _, hRepresentations⟩ :=
      H uIn huIn V₀ hV₀ Ωb rb φb hSol hCenter ε hε' D Ω r φ
        (fun z hz => (hStrip z hz).1) hPaper S ⟨Subset.rfl, fun _ _ _ hz _ => hz⟩
        hMatching (fun z hz => ⟨(hStrip z hz).2, (hStrip z hz).2⟩) p hp
    have hBg := hRepresentations D Ω r φ c (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)
    exact curveSource_integrable hPaper hub hLine
      (fun t ht => ((hBg.2.2.1 t ht).1).continuousWithinAt)
  · rw [show p.1 = b from heq]

/-- Uniform background source and primitive estimates on the moving first strip.
O2-ID gives continuity of the reciprocal normalized lapse along each characteristic,
which yields integrability of the curve source. -/
theorem BG_CEPS_JQ_of_skel (h_O2_ID : Skel.O2_ID) : Skel.BG_CEPS_JQ := by
  intro n hn Λ hΛ c α Kwide
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : 0 < c := b0Par_c_pos n hn
  have hc1 : c ^ 2 < 1 := (b0Par_c_sq_mem n hn).1.2
  have hmargin : (n : ℝ)⁻¹ ≤ 2 - α := BgCepsJq.bgCepsJq_exponentMargin n hn
  have hgap : 0 < 2 - α := (inv_pos.mpr hn0).trans_le hmargin
  have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hKwide : 0 < Kwide := by dsimp only [Kwide]; positivity
  obtain ⟨eB, heB, UB, hUB, B, hB, _, HB⟩ := FrontierGT.bgCeps hn hΛ
  obtain ⟨U1, E1, C1, hU1, hE1, hC1, H1⟩ := BgCepsJq.firstStrip_backgroundJ1 hn hΛ
  obtain ⟨U3, E3, C3, hU3, hE3, hC3, H3⟩ := BgCepsJq.firstStrip_backgroundJ3 hn hΛ
  obtain ⟨UR, hUR, _, hURS, ER, hER, _, HR⟩ := BgCepsJq.iifBg_firstStrip_radial_positive hn hΛ
  obtain ⟨UI, hUI, EI, hEI, HI⟩ := backgroundCurveSource_of_O2_ID h_O2_ID hn hΛ
  let Emax : ℝ := 1 / (16 * (1 + |Real.log |Λ| / Real.log 4|))
  let Ebase := min (min eB E1) (min E3 (min ER Emax))
  let E := min (EI / 2) Ebase
  let Ubase := min (min UB U1) (min (min U3 UR) (Kwide ^ (-1 / (c ^ 2 + 1))))
  let U := min (min UI (1 / 2)) Ubase
  let CQ := |Λ| / 4 * B / (2 - α)
  let C := B + C1 + C3 + 3 * B / (2 - α) + CQ
  have hCQ : 0 < CQ := by dsimp only [CQ]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hJ2Coeff : 0 ≤ 3 * B / (2 - α) := by positivity
  have hBC : B ≤ C := by dsimp only [C]; linarith only [hC1, hC3, hJ2Coeff, hCQ]
  have hUbase : U ≤ Ubase := min_le_right _ _
  have hUhalf : U ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hUone : U ≤ 1 := hUhalf.trans (by norm_num)
  have hUwide : U ≤ Kwide ^ (-1 / (c ^ 2 + 1)) :=
    hUbase.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hEbase : E ≤ Ebase := min_le_right _ _
  have hEmax : E ≤ Emax := hEbase.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨U, lt_min (lt_min hUI (by norm_num))
    (lt_min (lt_min hUB hU1) (lt_min (lt_min hU3 hUR) (Real.rpow_pos_of_pos hKwide _))),
    hUone, hUwide, E, lt_min (half_pos hEI) (lt_min (lt_min heB hE1)
      (lt_min hE3 (lt_min hER (by dsimp only [Emax]; positivity)))), hEmax,
    C, hC, hmargin, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hSol D Ω r φ wide hCenter _hWide ε hε _hEnd cε γ q _hCurveWide
  have hCut {X : ℝ} (hX : U ≤ X) : uIn ∈ Ico (-X) 0 :=
    ⟨(neg_le_neg hX).trans huIn.1, huIn.2⟩
  have huI := hCut ((min_le_left _ _).trans (min_le_left UI (1 / 2)))
  have huB := hCut (hUbase.trans ((min_le_left _ _).trans (min_le_left UB U1)))
  have hu1 := hCut (hUbase.trans ((min_le_left _ _).trans (min_le_right UB U1)))
  have hu3 := hCut (hUbase.trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left U3 UR))))
  have huR := hCut (hUbase.trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_right U3 UR))))
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg hURS).trans huR.1, huR.2⟩
  have hεE : ε ≤ Ebase := (hε.2.trans (min_le_left _ _)).trans hEbase
  have hεB : ε ∈ Ioc (0 : ℝ) (min eB (1 / 20)) :=
    ⟨hε.1, le_min (hεE.trans ((min_le_left _ _).trans (min_le_left eB E1)))
      (hε.2.trans (min_le_right _ _))⟩
  have hε1 := hεE.trans ((min_le_left _ _).trans (min_le_right eB E1))
  have hε3 := hεE.trans ((min_le_right _ _).trans (min_le_left E3 (min ER Emax)))
  have hεR := hεE.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left ER Emax)))
  have hε20 : ε ≤ 1 / 20 := hεB.2.trans (min_le_right _ _)
  have hcε : cε ≠ 0 := mul_ne_zero (show 1 - ε ≠ 0 by linarith) hc.ne'
  have hcεsq := sq_pos_of_ne_zero hcε
  have hcεle : cε ^ 2 ≤ c ^ 2 := by
    change ((1 - ε) * c) ^ 2 ≤ c ^ 2
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg c) (by nlinarith [hε.1, hε20])
  have hcurve : ∀ t, vCurveEps c Λ ε t = vCurve cε Λ t :=
    BgCepsJq.firstStrip_epsilon_curve_eq hcε
  have huEnd : uEps ε < 0 := uEps_neg hε.1
  have hvcurve (t : ℝ) (ht : t < 0) : vCurve cε Λ t < 0 := by
    rw [← hcurve]
    exact vCurveEps_neg c Λ ε t hΛ hcε ht
  let O₀ := bgSourceLapse hn hΛ uIn
  let r₀ := bgSourceRadius hn hΛ uIn
  let φ₀ := bgSourceScalar hn hΛ uIn
  have hEq := Prio12.rr64A_standingBackgroundNegative hn hΛ huS hV₀ hSol hCenter
  have hO : EqOn Ω O₀ D := fun p hp => (hEq p hp).1
  have hr : EqOn r r₀ D := fun p hp => (hEq p hp).2.1
  have hφ : EqOn φ φ₀ D := fun p hp => (hEq p hp).2.2
  have hγ : EqOn γ (renormLapse D O₀ r₀) D := by
    intro p hp
    change Ω p / partialV D r p = O₀ p / partialV D r₀ p
    rw [hO hp, Calc.partialV_congr hr hp]
  have hPaper := LocRi191.gtContU_solution_two
    (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV₀ hSol).1
  have hBackground := (bgSource_solution hn hΛ uIn huS).1 2 le_rfl
  have hRad (t w : ℝ) (ht : t ∈ Icc uIn (uEps ε))
      (hlo : vCurve cε Λ t ≤ w) (hhi : w ≤ vCurve cε Λ (uEps ε)) :
      (t,w) ∈ D ∧ 0 < partialV D r (t,w) := by
    obtain ⟨hp, hpos⟩ := HR ε uIn hε.1 hεR huR t w ht
      (by rwa [hcurve]) (by rwa [hcurve])
    have hPull := (bgCommon_pullback_partials hn hΛ uIn huS
      (hBackground.2.2.2.1.of_le (by norm_num)) (t,w) hp).2
    change partialV (toUV n '' D) (bgCommonRadius hn hΛ uIn) (toUV n (t,w)) = (2 * (n : ℝ) * |b0Vchart n w| ^ (2 * (n : ℝ) - 1)) *
      partialV D r₀ (t,w) at hPull
    have hcoef : 0 ≤ 2 * (n : ℝ) * |b0Vchart n w| ^ (2 * (n : ℝ) - 1) := by positivity
    change 0 < partialV (toUV n '' D) (bgCommonRadius hn hΛ uIn) (toUV n (t,w)) at hpos
    rw [hPull] at hpos
    refine ⟨hp, ?_⟩
    rw [Calc.partialV_congr hr hp]
    exact pos_of_mul_pos_right hpos hcoef
  have hBcurve (t : ℝ) (ht : t ∈ Icc uIn (uEps ε)) :=
    HB uIn huB V₀ hV₀ Ωb rb φb hSol hCenter ε hεB t ht
  have hB1 (t : ℝ) (ht : t ∈ Icc uIn (uEps ε)) :
      abs (partialV D (fun p => Real.log (γ p)) (t, vCurve cε Λ t) -
        c ^ 2 / |vCurve cε Λ t|) ≤ B * |t| ^ (2 - α) / |vCurve cε Λ t| := by
    rw [← hcurve t]
    exact (hBcurve t ht).1
  have hJ2 (t : ℝ) (ht : t ∈ Icc uIn (uEps ε)) :
      |boundaryJ2 D Ω r c cε Λ t| ≤ 3 * B * |t| ^ (1 - α) := by
    have ht0 := ht.2.trans_lt huEnd
    unfold boundaryJ2
    rw [abs_neg, add_comm (cε ^ 2)]
    exact BgCepsJq.bgCepsJq_J2_pointwise (abs_pos.mpr (hvcurve t ht0).ne)
      (abs_pos.mpr ht0.ne) hB.le (sq_nonneg _) (hcεle.trans hc1.le) (hB1 t ht)
  constructor
  · intro t ht
    exact ⟨(hB1 t ht).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBC (by positivity)) (abs_nonneg _)),
      (hJ2 t ht).trans (by gcongr)⟩
  intro p hp u v b J₁ J₂ J₃ Q
  have hp' : (uIn ≤ u ∧ u ≤ uEps ε ∧ vCurveEps c Λ ε u ≤ v ∧ v ≤ 0) ∧
      v ≤ vCurveEps c Λ ε (uEps ε) := hp
  have hu : u ∈ Icc uIn (uEps ε) := ⟨hp'.1.1, hp'.1.2.1⟩
  have hlo := hp'.1.2.2.1
  have hhi := hp'.2
  have hv : v < 0 := hhi.trans_lt (by rw [hcurve]; exact hvcurve _ huEnd)
  obtain ⟨hb, hb0, _, _, _⟩ := BgCepsJq.firstStrip_vertical_segment (n := n) hΛ hε.1 hcε hu hlo hhi
  have ht (t : ℝ) (ht : t ∈ Icc u b) : t ∈ Icc uIn (uEps ε) :=
    ⟨hu.1.trans ht.1, ht.2.trans hb.2⟩
  have htCurve (t : ℝ) (ht : t ∈ Icc u b) : vCurve cε Λ t ≤ v :=
    (Riixi300.vCurve_le_iff_le_uCurve hcε hΛ (ht.2.trans_lt hb0) hv).2 ht.2
  have hregion (z : ℝ × ℝ) (hz : z ∈ characteristicRegion cε Λ u v) :
      z ∈ D ∧ 0 < partialV D r z :=
    hRad z.1 z.2 (ht z.1 ⟨hz.1, hz.2.1⟩) hz.2.2.1 (hz.2.2.2.trans (hcurve _ ▸ hhi))
  have hSub : characteristicRegion cε Λ u v ⊆ D := fun z hz => (hregion z hz).1
  have hRv : ∀ z ∈ characteristicRegion cε Λ u v, partialV D r z ≠ 0 :=
    fun z hz => (hregion z hz).2.ne'
  have hAtCurve (t : ℝ) (ht' : t ∈ Icc u b) : (t, vCurve cε Λ t) ∈ D :=
    hSub ⟨ht'.1, ht'.2, le_rfl, htCurve t ht'⟩
  let F := fun t w : ℝ => (|Λ| / 2) *
    Gt36.bondiGamma (toUV n '' D) (bgCommonLapse hn hΛ uIn) (bgCommonRadius hn hΛ uIn)
      (t, b0Vchart n w) * (bgCommonRadius hn hΛ uIn (t, b0Vchart n w) - |t| / 2)
  have hF {t w : ℝ} (hpw : (t,w) ∈ D) :
      F t w = (|Λ| / 2) * γ (t,w) * (r (t,w) - |t| / 2) := by
    have h := BgCepsJq.firstStrip_backgroundJ1_changeChart hn hΛ huS hpw
    change _ * _ = renormLapse D O₀ r₀ (t,w) * (r₀ (t,w) - |t| / 2) at h
    rw [← hγ hpw, ← hr hpw] at h
    dsimp only [F]
    rw [mul_assoc]
    exact congrArg (fun x : ℝ => |Λ| / 2 * x) (by
      simpa only [D, toUV, Prod.fst] using h) |>.trans (mul_assoc _ _ _).symm
  have hsummand₁ : EqOn J₁ (fun t => F t v - F t (vCurveEps c Λ ε t)) (Icc u b) := by
    intro t ht'
    have hpv := hSub (show (t,v) ∈ characteristicRegion cε Λ u v from
      ⟨ht'.1, ht'.2, htCurve t ht', le_rfl⟩)
    dsimp only [J₁, printedJ1]
    rw [hcurve, hF hpv, hF (hAtCurve t ht')]
    ring
  have hJ₁estimate := H1 ε uIn hε.1 hε1 hu1 u v hu hlo hhi
  have hIcc {t : ℝ} (ht' : t ∈ uIcc u b) : t ∈ Icc u b := by
    rwa [uIcc_of_le hb.1] at ht'
  have hIoc {t : ℝ} (ht' : t ∈ uIoc u b) : t ∈ Icc u b := by
    rw [uIoc_of_le hb.1] at ht'
    exact ⟨ht'.1.le, ht'.2⟩
  have hJ₁int : IntervalIntegrable J₁ volume u b :=
    hJ₁estimate.1.congr fun _ ht' => (hsummand₁ (hIoc ht')).symm
  have hJ₁bound : (∫ t in u..b, |J₁ t|) ≤ C1 * |u| ^ (2 - α) := by
    calc
      _ = ∫ t in u..b, |F t v - F t (vCurveEps c Λ ε t)| :=
        intervalIntegral.integral_congr fun _ ht' => congrArg abs (hsummand₁ (hIcc ht'))
      _ ≤ _ := hJ₁estimate.2
  let J₃chart := fun t : ℝ => ∫ W in b0Vchart n (vCurveEps c Λ ε t)..b0Vchart n v,
    printedSourceDensity (toUV n '' D) (bgCommonLapse hn hΛ uIn)
      (bgCommonScalar hn hΛ uIn) Λ (t,W)
  have hsummand₃ : EqOn J₃ J₃chart (Icc u b) := by
    intro t ht'
    have htc := htCurve t ht'
    dsimp only [J₃, J₃chart, printedJ3]
    rw [hcurve, BgCepsJq.firstStrip_backgroundJ3_changeChart hn hΛ huS (ht t ht').1
      (hAtCurve t ht').2.1 htc hv]
    apply intervalIntegral.integral_congr
    intro w hw
    rw [uIcc_of_le htc] at hw
    have hpw := hSub (show (t,w) ∈ characteristicRegion cε Λ u v from
      ⟨ht'.1, ht'.2, hw.1, hw.2⟩)
    simp only [printedSourceDensity, hO hpw, Calc.partialU_congr hφ hpw,
      Calc.partialV_congr hφ hpw, D, O₀, φ₀]
  have hJ₃estimate := H3 ε uIn hε.1 hε3 hu3 u v hu hlo hhi
  have hJ₃int : IntervalIntegrable J₃ volume u b :=
    hJ₃estimate.1.congr fun _ ht' => (hsummand₃ (hIoc ht')).symm
  have hJ₃bound : (∫ t in u..b, |J₃ t|) ≤ C3 * |u| ^ (2 - α) := by
    calc
      _ = ∫ t in u..b, |J₃chart t| :=
        intervalIntegral.integral_congr fun _ ht' => congrArg abs (hsummand₃ (hIcc ht'))
      _ ≤ _ := hJ₃estimate.2
  have hJ₂int : IntervalIntegrable J₂ volume u b :=
    (BgCepsJq.boundaryJ2_continuous (cSharp := c) hPaper hΛ hcεsq hb0 hAtCurve
      (fun _ ht' => hRv _ ⟨ht'.1, ht'.2, le_rfl, htCurve _ ht'⟩)).intervalIntegrable_of_Icc hb.1
  have hJ₂bound : (∫ t in u..b, |J₂ t|) ≤ 3 * B * |u| ^ (2 - α) / (2 - α) := by
    have h := BgCepsJq.bgCepsJq_negativePowerIntegral (f := fun t => |J₂ t|)
      hb.1 hb0 hgap (show 0 ≤ 3 * B by positivity) hJ₂int.abs (fun t ht' => by
        rw [abs_abs, show 2 - α - 1 = 1 - α by ring]
        exact hJ2 t (ht t ht'))
    exact (le_abs_self _).trans h
  have hqnonneg (t : ℝ) (ht' : t ∈ Icc u b) : 0 ≤ q t := by
    have hpw := hAtCurve t ht'
    have hrv := (hregion (t, vCurve cε Λ t) ⟨ht'.1, ht'.2, le_rfl, htCurve t ht'⟩).2
    have hγpos : 0 < γ (t, vCurve cε Λ t) :=
      div_pos (hPaper.2.2.2.2.2.1 _ hpw) hrv
    dsimp only [q]
    positivity
  have hqint : IntervalIntegrable q volume u b := by
    have huIn₁ : -1 < uIn := by linarith only [huIn.1, hUhalf]
    have hεI : ε ∈ Ioo (0 : ℝ) EI := ⟨hε.1,
      (hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hEI)⟩
    exact HI uIn huI huIn₁ V₀ hV₀ Ωb rb φb hSol hCenter ε hεI hcε
      (fun z hz => hRad z.1 z.2 ⟨hz.1.1, hz.1.2.1⟩ (hcurve _ ▸ hz.1.2.2.1) (hcurve _ ▸ hz.2))
      p hp hb.1 hb.2 (fun t ht' => hregion (t, v) ⟨ht'.1, ht'.2, htCurve t ht', le_rfl⟩)
  have hQnonneg : 0 ≤ Q := intervalIntegral.integral_nonneg hb.1 hqnonneg
  have hQbound : |Q| ≤ CQ * |u| ^ (2 - α) := by
    have hpoint (t : ℝ) (ht' : t ∈ Icc u b) :
        |q t| ≤ (|Λ| / 4 * B) * |t| ^ (2 - α - 1) := by
      have ht0 := ht'.2.trans_lt hb0
      have htAbs := abs_pos.mpr ht0.ne
      have htOne : |t| ≤ 1 := by
        rw [abs_of_neg ht0]
        linarith only [huIn.1, (ht t ht').1, hUone]
      have hupper : γ (t, vCurve cε Λ t) ≤ B * |t| ^ (-c ^ 2 * (cε ^ 2 + 1)) := by
        rw [← hcurve t]
        exact (hBcurve t (ht t ht')).2.2.1
      have hpow : |t| ^ (-c ^ 2 * (cε ^ 2 + 1)) ≤ |t| ^ (-α) := by
        apply Real.rpow_le_rpow_of_exponent_ge htAbs htOne
        change -(c ^ 2 * (c ^ 2 + 1)) ≤ _
        nlinarith only [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hcεle)]
      rw [abs_of_nonneg (hqnonneg t ht')]
      calc
        q t ≤ (|Λ| / 4) * |t| * (B * |t| ^ (-α)) := by
          apply mul_le_mul_of_nonneg_left (hupper.trans (mul_le_mul_of_nonneg_left hpow hB.le))
          positivity
        _ = (|Λ| / 4 * B) * |t| ^ (2 - α - 1) := by
          rw [show 2 - α - 1 = 1 + (-α) by ring, Real.rpow_add htAbs, Real.rpow_one]
          ring
    have h := BgCepsJq.bgCepsJq_negativePowerIntegral hb.1 hb0 hgap
      (show 0 ≤ |Λ| / 4 * B by positivity) hqint hpoint
    exact h.trans_eq (by dsimp only [CQ]; ring)
  have hDecomp : printedJ D Ω r φ c cε Λ u v =
      (∫ s in u..b, J₁ s) + (∫ s in u..b, J₂ s) + (∫ s in u..b, J₃ s) :=
    by
      change (∫ s in u..b, J₁ s + J₂ s + J₃ s) = _
      rw [intervalIntegral.integral_add (hJ₁int.add hJ₂int) hJ₃int,
        intervalIntegral.integral_add hJ₁int hJ₂int]
  have hJbound : |printedJ D Ω r φ c cε Λ u v| ≤
      C1 * |u| ^ (2 - α) + 3 * B * |u| ^ (2 - α) / (2 - α) + C3 * |u| ^ (2 - α) := by
    rw [hDecomp]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((intervalIntegral.abs_integral_le_integral_abs (f := J₁) hb.1).trans hJ₁bound)
        ((intervalIntegral.abs_integral_le_integral_abs (f := J₂) hb.1).trans hJ₂bound)))
      ((intervalIntegral.abs_integral_le_integral_abs (f := J₃) hb.1).trans hJ₃bound))
  refine ⟨hJ₁bound.trans ?_, hJ₂bound.trans ?_, hJ₃bound.trans ?_, hQnonneg, ?_⟩
  · gcongr
    dsimp only [C]
    linarith only [hB, hC1, hC3, hJ2Coeff, hCQ]
  · gcongr
  · gcongr
    dsimp only [C]
    linarith only [hB, hC1, hC3, hJ2Coeff, hCQ]
  · apply (add_le_add hJbound hQbound).trans
    calc
      _ = (C1 + 3 * B / (2 - α) + C3 + CQ) * |u| ^ (2 - α) := by ring
      _ ≤ _ := by
        gcongr
        dsimp only [C]
        linarith only [hB]

end CriticalCollapse.Cond
