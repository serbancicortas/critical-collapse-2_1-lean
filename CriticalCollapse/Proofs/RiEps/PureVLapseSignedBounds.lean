module

public import CriticalCollapse.Proofs.RiEps.PureVLapseAnomaly
public import CriticalCollapse.Proofs.GarfEight.LapseDerivatives

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData Ri211 Elem RrChainA GammaCe Rrx294 GarfExact Rij276

/-- RIE-HU, pure outgoing completion: turn the signed lapse estimates
and the registered third-anomaly bound into coarse outgoing lapse-error
estimates, with the A3 cutoff fixed before the cone and epsilon. -/
theorem pureVLapseError_onCanonicalRegion {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ C > 0, ∃ U ∈ Ioc (0:ℝ) 1, ∃ e > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn < 0, |uIn| ≤ U →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let G := regionIEps uIn a c L eps
      let ce := cEps c eps
      ∃ T : NonCollapsingSolutionData a (vCurveEps c L eps a) eps L,
        T.domain = regionK (c^2) (curveCoeffEps c L 0) uIn ∧ T.domainEps = G ∧
        HasCenterData T.domain (phiCenterLog c) T.OmegaSq T.radius T.phi ∧
        HasCenterData G (phiCenterLog ce) T.OmegaEpsSq T.radiusEps T.phiEps ∧
        let E := logLapseError T.OmegaEpsSq ce
        ∀ p ∈ G,
          |partialV G E p| ≤ C/|p.2| ∧
          |partialV G (partialV G E) p| ≤ C/|p.2|^2 ∧
          |partialV G (partialV G (partialV G E)) p| ≤ C/|p.2|^3 := by
  obtain ⟨A,hA,UF,hUF,B,hB,HA⟩ := thirdLapseAnomaly_registered hn hL
  obtain ⟨M,hM,V0,hV0,F,hF,_,HS,_⟩ := rrF1L1_source hn hL
  have hcap : 0 < (1/(1+Real.logb 2 (1/UF))) := by
    have h := Real.logb_nonneg (show 1 < (2:ℝ) by norm_num) ((one_le_div hUF.1).2 hUF.2.le)
    positivity
  let U := min V0 (1/2)
  let e := min F (min (1/16) (min A (1/(1+Real.logb 2 (1/UF)))))
  let C := 2*M+B+|L/2|
  refine ⟨C,by dsimp [C]; positivity,U,⟨lt_min hV0 (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩,e,lt_min hF (lt_min (by norm_num) (lt_min hA hcap)),?_⟩
  intro c hc uIn hu hU eps he a G ce
  have hu1 : -1 < uIn := by rw [abs_of_neg hu] at hU; linarith only [hU,min_le_right V0 (1/2)]
  have he' := he.2.trans_le (min_le_left _ _)
  have heF : eps < F := he'.trans_le (by simp [e,min_le_iff])
  have he16 : eps ≤ 1/16 := (he'.trans_le (by simp [e,min_le_iff])).le
  have heA : eps ∈ Ioc (0:ℝ) (min A (1/(1+Real.logb 2 (1/UF)))) :=
    ⟨he.1,he'.le.trans (by simp [e,min_le_iff])⟩
  have ha := (bn01_between_iff hu hu1 he.1).2 (he.2.trans_le (min_le_right _ _))
  obtain ⟨T,hTB,hTE,hdB,hdE,_,_,HT⟩ :=
    HS c hc uIn hu (hU.trans (min_le_left _ _)) eps he.1 heF ha.1
  refine ⟨T,hTB,hTE,hdB,hdE,?_⟩
  intro E p hp
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  obtain ⟨_,_,_,hshift0,hshift,_⟩ := rrP_parameterShifts hc0 hc1 he.1.le he16
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hshift0])
  have hce1 : ce^2 ≤ 1 := hshift.trans hc1.le
  have huP := hp.2.1.trans_lt ha.2
  have hvP := hp.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce huP)
  let x := |p.1|
  let v := |p.2|
  let X := x/v
  have hx : 0 < x := abs_pos.mpr huP.ne
  have hv : 0 < v := abs_pos.mpr hvP.ne
  have hx1 : x ≤ 1 := by dsimp [x]; rw [abs_of_neg huP]; linarith only [hp.1,hu1]
  have hvx : v ≤ x := by dsimp [v,x]; rw [abs_of_neg hvP,abs_of_neg huP]; exact neg_le_neg hp.2.2.1
  have hv1 := hvx.trans hx1
  have hX : 1 ≤ X := (one_le_div hv).2 hvx
  have hXv : X ≤ 1/v := div_le_div_of_nonneg_right hx1 hv.le
  have hX2 : X^(ce^2+1) ≤ 1/v^2 := by
    calc
      _ ≤ X^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hce1])
      _ ≤ (1/v)^2 := by rw [Real.rpow_two]; gcongr
      _ = _ := by ring
  have hX3 : x^(ce^2+1)*v^(-ce^2-2) ≤ 1/v^3 := by
    have hid : x^(ce^2+1)*v^(-ce^2-2) = X^(ce^2+1)/v := by
      rw [show -ce^2-2 = -(ce^2+1)+(-1) by ring,Real.rpow_add hv,Real.rpow_neg_one,
        Real.rpow_neg hv.le,show X = x/v from rfl,Real.div_rpow hx.le hv.le]
      ring
    rw [hid]
    calc
      _ ≤ (1/v^2)/v := div_le_div_of_nonneg_right hX2 hv.le
      _ = _ := by ring
  have hX1 : x^((1-ce^2)*(3+2*ce^2)/2)*Real.sqrt X ≤ 1/v := by
    have heδ : 0 ≤ (1-ce^2)*(3+2*ce^2)/2 := by positivity [sub_nonneg.mpr hce1]
    have hxs := Real.rpow_le_one hx.le hx1 heδ
    have hs : Real.sqrt X ≤ X := by
      rw [Real.sqrt_eq_rpow]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1/2:ℝ) ≤ 1)
    calc
      _ ≤ 1*X := mul_le_mul hxs hs (Real.sqrt_nonneg _) zero_le_one
      _ ≤ _ := by rwa [one_mul]
  have ha1 : |a| ≤ 1 := by
    rw [abs_of_neg ha.2]; linarith only [hu1,ha.1]
  have hexp : 0 ≤ 2-c^2*(c^2+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)]
  have hAnom : M*eps*|a|^(2-c^2*(c^2+1)) ≤ M := by
    calc
      _ ≤ M*1*1 := mul_le_mul (mul_le_mul_of_nonneg_left (he16.trans (by norm_num)) hM.le)
        (Real.rpow_le_one (abs_nonneg _) ha1 hexp) (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
      _ = _ := by ring
  obtain ⟨_,_,_,_,h1,_,h2,h3,_,_,h1a,h2a⟩ := HT p hp
  have h1a' := (le_div_iff₀ hv).2 (h1a.trans hAnom)
  have h2a' := (le_div_iff₀ (pow_pos hv 2)).2 (h2a.trans hAnom)
  have h3a' : (if a < p.2 then
      |derivWithin (fun w => eps*(2-eps)*
        (partialV T.domain (partialV T.domain (partialV T.domain T.radius)) (a,w)/
            partialV T.domain T.radius (a,w)-
          (partialV T.domain (partialV T.domain T.radius) (a,w)/
            partialV T.domain T.radius (a,w))^2)) (Icc a (vCurveEps c L eps a)) p.2|
      else 0) ≤ B/v^3 := by
    by_cases hAbove : a < p.2
    · rw [ite_eq_left hAbove]
      have hsv := (rrP_outgoingTransportSegment hL hce ha.2 hp hAbove.le).1
      calc
        _ ≤ B*eps*v^(-3:ℝ) := HA c hc uIn hu eps heA T hTB hdB ha.1.le p.2 hsv
        _ ≤ B/v^3 := by
          rw [Real.rpow_neg hv.le,Real.rpow_ofNat,← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hB.le (he16.trans (by norm_num))) (by positivity)
    · rw [ite_eq_right hAbove]
      positivity
  have hC1 : 2*M ≤ C := by dsimp [C]; linarith only [hB,abs_nonneg (L/2)]
  have hC2 : 2*M+|L/2| ≤ C := by dsimp [C]; linarith only [hB]
  have hC3 : M+B ≤ C := by dsimp [C]; linarith only [hM,abs_nonneg (L/2)]
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ M*(1/v)+M/v := h1.trans (add_le_add (mul_le_mul_of_nonneg_left hX1 hM.le) h1a')
      _ = 2*M/v := by ring
      _ ≤ C/v := by gcongr
  · have hL2 : |L/2| ≤ |L/2|/v^2 :=
      (le_div_iff₀ (pow_pos hv 2)).2 (mul_le_of_le_one_right (abs_nonneg _) (by nlinarith only [hv.le,hv1]))
    calc
      _ ≤ |partialV G (partialV G E) p+L/2|+|L/2| := by
        simpa only [add_sub_cancel_right] using abs_sub (partialV G (partialV G E) p+L/2) (L/2)
      _ ≤ (M*(1/v^2)+M/v^2)+|L/2|/v^2 :=
        add_le_add (h2.trans (add_le_add (mul_le_mul_of_nonneg_left hX2 hM.le) h2a')) hL2
      _ = (2*M+|L/2|)/v^2 := by ring
      _ ≤ C/v^2 := by gcongr
  · calc
      _ ≤ M*(1/v^3)+B/v^3 := h3.trans (add_le_add (mul_le_mul_of_nonneg_left hX3 hM.le) h3a')
      _ = (M+B)/v^3 := by ring
      _ ≤ C/v^3 := by gcongr

end CriticalCollapse.RiEps
