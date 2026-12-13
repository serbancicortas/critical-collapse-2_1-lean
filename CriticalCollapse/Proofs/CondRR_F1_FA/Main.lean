module

public import CriticalCollapse.Proofs.CondRR_F1_FA.Anomaly
public import CriticalCollapse.Proofs.CondRR_F1_FA.Chart
public import CriticalCollapse.Proofs.CondRR_F1_FA.Jets
public import CriticalCollapse.Proofs.CondRR_F1_FA.InitialCone
public import CriticalCollapse.Proofs.CondRR_F1_FA.Obstruction
public import CriticalCollapse.Proofs.CondRR_F1_FA.SuppliedBounds
public import CriticalCollapse.Proofs.CondRR_F1_FA.Terminal
public import CriticalCollapse.Proofs.RrChainE.SharpnessTerminalScale
public import CriticalCollapse.Proofs.Skel.RR_64_B
public import CriticalCollapse.Proofs.Skel.RR_F1_CH
public import CriticalCollapse.Proofs.Skel.RR_F1_FA

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Elem NCData Rrx294 RrChainA RrChainB RrChainC EpsChainB Ri211
  DoubleNull GammaCe B0 B0x287
open scoped Topology

set_option autoImplicit false

/-- Terminal sharpness for sufficiently small ε at each fixed incoming
coordinate and positive δ. The cutoff is chosen before the background and
strip fields. The corrected jet constant may be enlarged to include `C23`. -/
theorem rrF1FA_terminal_of_skel (h_RR_64_B : Skel.RR_64_B)
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) (C23 : ℝ := 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1 / (200 * (n : ℝ)^2) ∧ ∃ k > 0, ∃ δ₀ > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
    ∃ eF > 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min (min e eF) (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let I := regionIEps uIn t c Λ eps
      let S := firstStrip c Λ uIn eps
      let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
      let seam := firstStripPowerV c eps t
      let F := fun q : ℝ × ℝ => (q.1, negativePowerChart b q.2)
      let T := F '' S
      let w := fun q : ℝ × ℝ => (q.1, negativePowerChart b⁻¹ q.2)
      ∀ (Ω r φ : ℝ × ℝ → ℝ)
        (source : NonCollapsingSolutionData t (epsilonSeam c Λ eps) eps Λ),
        source.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
        source.domainEps = I →
        EqOn Ω source.OmegaEpsSq I → EqOn r source.radiusEps I → EqOn φ source.phiEps I →
        IsDoubleNullSolution 2 Λ (I ∪ S) Ω r φ →
        IsDoubleNullSolution 3 Λ S Ω r φ →
        HasCenterData I (phiCenterLog d) Ω r φ →
        (∀ v, (t,v) ∈ I → r (t,v) = rb (toUV n (t,v)) ∧
          φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        let R := r ∘ w
        let P := φ ∘ w
        let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
        let H := fun W => if seam < W then H₀ (outgoingPowerInverse m W)
          else H₀ (outgoingPowerInverse m seam)
        let χ := renormalizedV H Vend
        let That := (fun q : ℝ × ℝ => (q.1,χ q.2)) '' T
        ∀ z < seam,
          let J := Icc z Vend
          ContDiffOn ℝ 1 H J → MapsTo Prod.snd T J →
          let inv := Function.invFunOn χ J
          let φHat := fun q : ℝ × ℝ => P (q.1, inv q.2)
          let u := -min |uIn| ((δ*eps)^(1/(c^2+1)))
          let p := (u, Vend)
          let X := |u|
          let W := |Vend|
          let UC := |t|
          let rTarget := X^(2*a+3) + X^(a+2)*W^(m-1)*UC^(-(1/2):ℝ) + W^(2*m-2)
          let mixedTarget := X^(2*a+2) + X^(a+1)*W^(m-1)*UC^(-(1/2):ℝ)
          let phiTarget := X^(2*a+5/2) + W^(m-2)
          p ∈ T ∧ uIn < u ∧ u < t ∧ W > 0 ∧
          X^(c^2+1) ≤ δ*eps ∧
          k*X^(c^2+3/2) ≤ Real.sqrt (R p)*|partialV T P p| ∧
          k*eps*X^(c^2+3/2) ≤
            |derivWithin H J Vend * (Real.sqrt (R p)*partialV T P p)| ∧
          Real.sqrt (R p)*partialV T (partialV T P) p =
            Real.exp (2*H Vend)*Real.sqrt (R p)*
              partialV That (partialV That φHat) (u, χ Vend) +
            derivWithin H J Vend * (Real.sqrt (R p)*partialV T P p) ∧
          let failureRatio := k*eps / X^(c^2+1)
          k/δ ≤ failureRatio ∧
          failureRatio*rTarget ≤ partialV T (partialV T R) p ∧
          failureRatio*mixedTarget ≤ |partialU T (partialV T (partialV T R)) p| ∧
          failureRatio*phiTarget ≤ |Real.sqrt (R p)*partialV T (partialV T P) p| := by
  obtain ⟨UB,hUB,hUB₁,eB,heB,heBN,lo,hlo,_,_,C,hC,_,_,C₂B,hC₂B,hBounds⟩ :=
    rrF1FA_supplied_bounds h_RR_64_B hn hΛ
  let C₂ := max C₂B C23
  have hC₂ : 0 < C₂ := hC₂B.trans_le (le_max_left ..)
  obtain ⟨UA,hUA,eA,heA,kH,hkH,hAnomaly⟩ := rrF1FA_terminal_anomaly hn hΛ
  obtain ⟨US,hUS,kφ,hkφ,hScalar⟩ :=
    rrF1FA_terminal_scalar_of_firstOrder hn hΛ (D := 1) one_pos hlo hC
  obtain ⟨M,hM,hScale⟩ := RrChainE.rrF1FA_terminalScale hn hΛ
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  let U := min UB (min UA US)
  let e := min eB eA
  have hU : 0 < U := lt_min hUB (lt_min hUA hUS)
  have he : 0 < e := lt_min heB heA
  let l := min lo (min (|Λ| * lo/8) kφ)
  have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hl : 0 < l := by dsimp [l]; positivity
  let kR := kH*l/(8*(1+2*M))
  have hkR : 0 < kR := by dsimp [kR]; positivity
  let k := min kR (min kφ (kH*kφ))
  have hk : 0 < k := by dsimp [k]; positivity
  let δ₀ := kH*l/(8*C₂*(1+2*M))
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  refine ⟨U,hU,e,he,(min_le_left ..).trans heBN,k,hk,δ₀,hδ₀,?_⟩
  intro uIn hu δ hδ
  have hU₀ (X : ℝ) (hX : U ≤ X) : uIn ∈ Ico (-X) 0 :=
    ⟨(neg_le_neg hX).trans hu.1,hu.2⟩
  have huB := hU₀ UB (min_le_left ..)
  have huA := hU₀ UA ((min_le_right ..).trans (min_le_left ..))
  have huS := hU₀ US ((min_le_right ..).trans (min_le_right ..))
  have hu₁ : -1 < uIn := by linarith only [huB.1,hUB₁]
  have hc := b0c_sq_eq n hn
  obtain ⟨eS,heS,hS⟩ := hScalar (b0c n) hc uIn huS δ hδ.1
  obtain ⟨eT,heT,hT⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hScale (b0c n) uIn δ hc hu₁ hu.2 hδ.1)
  let eF := min eS eT
  refine ⟨eF,lt_min heS heT,?_⟩
  intro V₀ hV₀ Ωb rb φb hsB hCB eps heps c t d a b m I S Vend seam F T w Ω r φ s
    _hdom hs hΩ hr hφ hSol hStrip hCenter hData R P H₀ H χ That z hz J hH hMap
    inv φHat u p X W UC rTarget mixedTarget phiTarget
  have heps₀ := heps.1
  have hepsB : eps ∈ Ioo 0 (min eB (eps1 uIn)) :=
    ⟨heps₀,lt_min (heps.2.trans_le ((min_le_left ..).trans
      ((min_le_left ..).trans (min_le_left ..)))) (heps.2.trans_le (min_le_right ..))⟩
  have hepsA : eps ∈ Ioo 0 (min eA (eps1 uIn)) :=
    ⟨heps₀,lt_min (heps.2.trans_le ((min_le_left ..).trans
      ((min_le_left ..).trans (min_le_right ..)))) (heps.2.trans_le (min_le_right ..))⟩
  have hepsS : eps ∈ Ioo 0 (min eS (eps1 uIn)) :=
    ⟨heps₀,lt_min (heps.2.trans_le ((min_le_left ..).trans
      ((min_le_right ..).trans (min_le_left ..)))) (heps.2.trans_le (min_le_right ..))⟩
  have hepsT : eps ∈ Ioo 0 eT :=
    ⟨heps₀,heps.2.trans_le ((min_le_left ..).trans
      ((min_le_right ..).trans (min_le_right ..)))⟩
  have hAct (W : ℝ) :
      H W = (let v := outgoingPowerInverse m (max seam W)
        eps*(2-eps)*Real.log (2*partialV s.domain s.radius (t,v))) := by
    by_cases h : seam < W
    · simp [H,H₀,h,max_eq_right h.le]
    · simp [H,H₀,h,max_eq_left (le_of_not_gt h)]
  have hHC : H = fun W => let v := outgoingPowerInverse m (max seam W)
      eps*(2-eps)*Real.log (2*partialV s.domain s.radius (t,v)) := funext hAct
  have hHCraw : H = fun W =>
      let v := outgoingPowerInverse (firstStripIndex (b0c n) eps)
        (max (firstStripPowerV (b0c n) eps (uEps eps)) W)
      eps*(2-eps)*Real.log (2*partialV s.domain s.radius (uEps eps,v)) := hHC
  have hHC' : ContDiffOn ℝ 1
      (fun W => let v := outgoingPowerInverse m (max seam W)
        eps*(2-eps)*Real.log (2*partialV s.domain s.radius (t,v))) J := hHC ▸ hH
  let L := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
  let K := (curveCoeffEps c Λ eps)^b
  let β := 2-alphaEps c eps
  have hxB := hBounds uIn huB V₀ hV₀ Ωb rb φb hsB hCB eps hepsB Ω r φ s
    hs hΩ hr hφ hSol hStrip hCenter hData z hz hHC' hMap
  rw [← hHCraw] at hxB
  obtain ⟨hPower,hCl,hVend,hzVend,hm,hRows⟩ := hxB
  have hIn := hS eps hepsS
  obtain ⟨hp,huLess,huEnd,hW,hPoly,hLine,hFlux⟩ := hIn
  have ht := uEps_neg heps₀
  have hX₀ : 0 < X := abs_pos.mpr (huEnd.trans ht).ne
  have hXmin : X = min |uIn| ((δ*eps)^(1/(c^2+1))) := by
    rw [show X = |u| from rfl,abs_of_neg (huEnd.trans ht)]
    simp only [neg_neg,show c = b0c n from rfl]
  have hScale' := hT hepsT (heps.2.trans_le (min_le_right ..))
  have hXinv : X = min |uIn| ((δ*eps)^(c^2+1)⁻¹) := by simpa only [one_div] using hXmin
  rw [← hXinv] at hScale'
  obtain ⟨_,heδ,_,_,_,_,hExact,hPert,_,_,_,hCorner,hRcorner,_,hPcorner⟩ := hScale'
  have hepsN : eps ≤ 1/(200*(n:ℝ)^2) := hepsB.2.le.trans ((min_le_left ..).trans heBN)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have heps16 : eps ≤ 1/16 := hepsN.trans
    (one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  have hPar := rrP_sourceParameterBounds hn hc
  have hSh := rrP_parameterShifts hPar.1 hPar.2 heps₀.le heps16
  have haL : 3/4 ≤ a := hSh.2.2.2.1.le
  have ha₁ : a < 1 := hSh.2.2.2.2.1.trans_lt hPar.2
  have hMatch : (W/K)^(1/β) = UC := rrF1FA_terminal_matching_radius hΛ heps₀ haL ha₁
  have hInvCurve : inverseEpsilonCurve c Λ eps (epsilonSeam c Λ eps) = t := by
    have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le haL)
    have hv := vCurveEps_neg c Λ eps t hΛ hd ht
    obtain ⟨hInv,hEq⟩ := rr64bW_inverseCurve hΛ hd hv
    exact (rr64bW_curveStrictMono hΛ hd).injOn hInv.le ht.le hEq
  rw [hInvCurve] at hCorner
  change W^(m-1)*UC^(-(1/2):ℝ) ≤ M*eps^2 at hCorner
  change W^(2*m-2) ≤ M*eps^2*X^(a+2) at hRcorner
  change W^(m-2) ≤ M*eps^2*X^(a+3/2) at hPcorner
  let j := derivWithin H J Vend
  have hj : kH*eps ≤ j := by
    have g := hAnomaly uIn huA V₀ hV₀ Ωb rb φb hsB hCB eps hepsA s
      (fun v hv => (hr (show (t,v) ∈ I from ⟨huLess.le.trans huEnd.le,le_rfl,hv.1,hv.2⟩)).symm.trans
        (hData v ⟨huLess.le.trans huEnd.le,le_rfl,hv.1,hv.2⟩).1)
      z hz hHC'
    rwa [← hHCraw] at g
  have htP : (t,Vend) ∈ T := hLine t ⟨huEnd.le,le_rfl⟩
  have hFluxBoth : kφ*X^(c^2+3/2) ≤ Real.sqrt (R p)*|partialV T P p| ∧
      kφ*X^(a+3/2) ≤ Real.sqrt (R p)*|partialV T P p| := by
    rw [hXmin]
    apply hFlux L R P hPower
    · intro x hx
      obtain ⟨hxNeg,hx1,hv0,hv1,_,_,hrLo,hrHi,hDv,_,_,_,hPu,_⟩ :=
        hRows (x,Vend) (hLine x hx)
      exact ⟨(div_pos (abs_pos.mpr hxNeg.ne) (by norm_num)).trans_le hrLo,
        by simpa only [one_mul] using hrHi,
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
          hlo.le).trans hDv,hPu⟩
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hout,_⟩ := hRows (t,Vend) htP
      exact hout
  have hFlux' := hFluxBoth.1
  have hAnomFlux : kH*kφ*eps*X^(c^2+3/2) ≤
      |j*(Real.sqrt (R p)*partialV T P p)| := by
    have hJpos : 0 ≤ j := (mul_nonneg hkH.le heps₀.le).trans hj
    rw [abs_mul,abs_of_nonneg hJpos,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith only [mul_le_mul hj hFlux' (by positivity : 0 ≤ kφ*X^(c^2+3/2)) hJpos]
  refine ⟨hp,huLess,huEnd,hW,?_,?_,?_,?_,?_⟩
  · rwa [hXmin]
  · exact (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_left ..)) (by positivity)).trans hFlux'
  · apply le_trans _ hAnomFlux
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((min_le_right ..).trans (min_le_right ..)) heps₀.le) (by positivity)
  · have h := rrF1FA_second_chart hzVend hPower.2.1
      (hPower.2.2.2.2.1.of_le (by norm_num)) hH hMap p hp
    linear_combination Real.sqrt (R p)*h

  · intro ratio
    have ratioEq : ratio = k/δ := by
      change k*eps/X^(c^2+1) = _
      rw [hExact]
      field_simp [heps₀.ne',hδ.1.ne']
    have hδSmall : 8*C₂*(1+2*M)*δ ≤ kH*l := by
      have h := (le_div_iff₀ (show 0 < 8*C₂*(1+2*M) by positivity)).mp hδ.2.le
      simpa only [mul_comm] using h
    have hRat {w value : ℝ} (hw : 0 ≤ w)
        (hwitness : (kR*eps/X^(c^2+1))*w ≤ value) : ratio*w ≤ value := by
      apply le_trans _ hwitness
      apply mul_le_mul_of_nonneg_right _ hw
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left ..) heps₀.le) (by positivity)
    let Q := fun f => Real.exp (-H Vend)^2*(partialV T (partialV T f) p-j*partialV T f p)
    let gR := Real.exp (2*H Vend)*Q R
    let gM := Real.exp (2*H Vend)*Q (partialU T R)
    let gP := Real.exp (2*H Vend)*(Real.sqrt (R p)*Q P)
    let fR := partialV T R p
    let fM := Λ*L p*R p/2
    let fP := Real.sqrt (R p)*partialV T P p
    obtain ⟨_,_,_,_,_,_,hRlo,_,hRvlo,_,hLlo,_,_,_,hPreR,hPreM,hPreP⟩ := hRows p hp
    have hPwr (y : ℝ) : 0 ≤ X^y := Real.rpow_nonneg hX₀.le _
    have hLoRad : lo*X^(a+2) ≤ fR :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (Real.rpow_nonneg (abs_nonneg Vend) (2*m-1))) hlo.le).trans hRvlo
    have hfR : 0 ≤ fR := (mul_nonneg hlo.le (hPwr _)).trans hLoRad
    have hfM : l*X^(a+1) ≤ |fM| := by
      have hr₀ : 0 ≤ R p := (div_nonneg hX₀.le (by norm_num)).trans hRlo
      have hl₀ : 0 ≤ L p := (mul_nonneg hlo.le (hPwr _)).trans hLlo
      rw [show fM = Λ*L p*R p/2 from rfl, abs_div, abs_mul, abs_mul, abs_of_nonneg hr₀,
        abs_of_nonneg hl₀,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have hPow : X^(a+1) = X^a*X := by rw [Real.rpow_add hX₀,Real.rpow_one]
      have hBase := mul_le_mul
        (mul_le_mul_of_nonneg_left hLlo hΛabs.le) hRlo
        (div_nonneg hX₀.le (by norm_num)) (mul_nonneg hΛabs.le hl₀)
      exact (mul_le_mul_of_nonneg_right
        ((min_le_right ..).trans (min_le_left ..)) (hPwr _)).trans
        (by rw [hPow]; linarith only [hBase])
    have hfP : l*X^(a+3/2) ≤ |fP| := by
      -- A bound with the perturbed exponent is supplied by the same flux
      -- calculation before its final comparison with the background power.
      have hloP := hFluxBoth.2
      rw [show fP = Real.sqrt (R p)*partialV T P p from rfl,abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_right ..))
        (hPwr _)).trans (show kφ*X^(a+3/2) ≤ _ from hloP)
    have hWR : 0 ≤ rTarget := by dsimp [rTarget]; positivity
    have hWM : 0 ≤ mixedTarget := by dsimp [mixedTarget]; positivity
    have hWP : 0 ≤ phiTarget := by dsimp [phiTarget]; positivity
    have hMajor {p₀ w : ℝ} (h : w ≤ X^(p₀+(a+1))+2*M*(eps^2*X^p₀)) :
        w ≤ (1+2*M)*(X^(p₀+(a+1))+eps^2*X^p₀) := by
      apply h.trans
      nlinarith only [hPwr (p₀+(a+1)),sq_nonneg eps,hPwr p₀,
        mul_nonneg hM₀ (hPwr (p₀+(a+1))),
        mul_nonneg (sq_nonneg eps) (hPwr p₀)]
    have hMajorR : rTarget ≤ (1+2*M)*(X^(a+2+(a+1))+eps^2*X^(a+2)) := by
      apply hMajor
      dsimp only [rTarget]
      rw [show a+2+(a+1)=2*a+3 by ring]
      have h := mul_le_mul_of_nonneg_left hCorner (hPwr (a+2))
      have h' : X^(a+2)*W^(m-1)*UC^(-(1/2):ℝ) ≤ M*(eps^2*X^(a+2)) := by
        convert h using 1 <;> ring
      have h'' : W^(2*m-2) ≤ M*(eps^2*X^(a+2)) := by
        simpa only [mul_assoc] using hRcorner
      linarith only [h', h'']
    have hMajorM : mixedTarget ≤ (1+2*M)*(X^(a+1+(a+1))+eps^2*X^(a+1)) := by
      apply hMajor
      dsimp only [mixedTarget]
      rw [show a+1+(a+1)=2*a+2 by ring]
      have h := mul_le_mul_of_nonneg_left hCorner (hPwr (a+1))
      nlinarith only [h,mul_nonneg hM₀ (mul_nonneg (sq_nonneg eps) (hPwr (a+1)))]
    have hMajorP : phiTarget ≤ (1+2*M)*(X^(a+3/2+(a+1))+eps^2*X^(a+3/2)) := by
      apply hMajor
      dsimp only [phiTarget]
      rw [show a+3/2+(a+1)=2*a+5/2 by ring]
      nlinarith only [hPcorner,mul_nonneg hM₀ (mul_nonneg (sq_nonneg eps) (hPwr (a+3/2)))]
    obtain ⟨hJR,hJM,hJP⟩ := rrF1FA_restore_jets hPower hCl hp (H Vend) j
    have hGoodR : |gR| ≤ C₂*rTarget := by
      rw [hMatch] at hPreR
      exact hPreR.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hWR)
    have hGoodM : |gM| ≤ C₂*mixedTarget := by
      rw [hMatch] at hPreM
      exact hPreM.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hWM)
    have hGoodP : |gP| ≤ C₂*phiTarget :=
      hPreP.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hWP)
    have hRatioR := rrF1FA_terminal_ratio hX₀ hδ.1 heps₀ heδ hkH hl hC₂.le
      (mul_nonneg (by norm_num) hM₀) hExact hPert hδSmall hWR hMajorR hJR hj
      ((mul_le_mul_of_nonneg_right (min_le_left ..) (hPwr _)).trans
        (hLoRad.trans (le_abs_self _))) hGoodR
    have hRatioM := rrF1FA_terminal_ratio hX₀ hδ.1 heps₀ heδ hkH hl hC₂.le
      (mul_nonneg (by norm_num) hM₀) hExact hPert hδSmall hWM hMajorM hJM hj hfM hGoodM
    have hRatioP := rrF1FA_terminal_ratio hX₀ hδ.1 heps₀ heδ hkH hl hC₂.le
      (mul_nonneg (by norm_num) hM₀) hExact hPert hδSmall hWP hMajorP hJP hj hfP hGoodP
    exact ⟨ratioEq.symm.le,hRat hWR (hRatioR.2 hfR),hRat hWM hRatioM.1,hRat hWP hRatioP.1⟩

/-- The initial-cone estimates hold on the uniform admissible range, and
terminal sharpness holds after the incoming coordinate and δ fix the cutoff. -/
theorem RR_F1_FA_of_skel (h_RR_64_B : Skel.RR_64_B) (h_RR_F1_CH : Skel.RR_F1_CH) :
    Skel.RR_F1_FA := by
  intro n hn Λ hΛ
  let C23 := (h_RR_F1_CH n Λ hn hΛ).choose
  obtain ⟨UT,hUT,eT,heT,heTN,k,hk,δ₀,hδ₀,hTerminal⟩ :=
    rrF1FA_terminal_of_skel h_RR_64_B hn hΛ C23
  obtain ⟨UI,hUI,eI,heI,_,C,hC,hInitial⟩ := rrF1FA_initialCone_of_skel h_RR_64_B hn hΛ
  let U := min UT UI
  let e := min eT eI
  refine ⟨U,lt_min hUT hUI,e,lt_min heT heI,(min_le_left ..).trans heTN,k,hk,δ₀,hδ₀,C,hC,?_⟩
  intro uIn hu δ hδ V₀ hV₀ Ωb rb φb hBack hBackCenter
  have huT : uIn ∈ Ico (-UT) 0 := ⟨(neg_le_neg (min_le_left ..)).trans hu.1,hu.2⟩
  have huI : uIn ∈ Ico (-UI) 0 := ⟨(neg_le_neg (min_le_right ..)).trans hu.1,hu.2⟩
  refine ⟨?_,?_⟩
  · intro eps heps c t d a b m I S Vend seam F T w Ω r φ source
      _hDomain hDomainEps hΩ hr hφ hSol hStrip hCenter hData R P H₀ H z hz J hH hMap
    have hepsI : eps ∈ Ioo 0 (min eI (eps1 uIn)) :=
      ⟨heps.1,heps.2.trans_le (min_le_min_right _ (min_le_right eT eI))⟩
    have hHmax : H = fun W => eps*(2-eps)*Real.log
        (2*partialV source.domain source.radius (t,outgoingPowerInverse m (max seam W))) := by
      funext W
      by_cases h : seam < W
      · simp [H,H₀,h,max_eq_right h.le]
      · simp [H,H₀,h,max_eq_left (le_of_not_gt h)]
    exact hInitial uIn huI V₀ hV₀ Ωb rb φb hBack hBackCenter eps hepsI Ω r φ source
      hDomainEps hΩ hr hφ hSol hStrip hCenter hData z hz (hHmax ▸ hH) hMap
  · obtain ⟨eF,heF,hF⟩ := hTerminal uIn huT δ hδ
    refine ⟨eF,heF,?_⟩
    intro eps heps
    have hepsT : eps ∈ Ioo 0 (min (min eT eF) (eps1 uIn)) :=
      ⟨heps.1,heps.2.trans_le (min_le_min_right _ (min_le_min_right _ (min_le_left eT eI)))⟩
    exact hF V₀ hV₀ Ωb rb φb hBack hBackCenter eps hepsT

end CriticalCollapse.Cond
