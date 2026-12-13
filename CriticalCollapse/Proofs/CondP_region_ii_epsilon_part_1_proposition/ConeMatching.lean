module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.CorrectedStatement
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps
import CriticalCollapse.Proofs.RrChainB.OutgoingPowerCalculus
import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem GammaCe NCData Ri211 RrChainB RrChainC Rrx294 FirstStripCorrected
open scoped Topology

set_option autoImplicit false

/-- The source radius trace agrees with the prescribed background trace
via the same perturbed development supplied by `RIIE1_E`. -/
theorem firstStrip_terminalSourceRadius_eq {t X ε Λ : ℝ} {I : Set (ℝ × ℝ)}
    {r rb : ℝ × ℝ → ℝ} (source : NonCollapsingSolutionData t X ε Λ)
    (hI : source.domainEps = I) (hMatch : EqOn r source.radiusEps I)
    (hTrace : ∀ v, (t,v) ∈ I → r (t,v) = rb (t,v)) :
    ∀ v ∈ Icc t X, source.radius (t,v) = rb (t,v) := by
  intro v hv
  have hvI := hI ▸ source.coneEps v hv
  exact (source.radius_data v hv).symm.trans ((hMatch hvI).symm.trans (hTrace v hvI))

/-- The outgoing slope used by the existence interface to build the anomaly
agrees on the terminal cone with the slope of the prescribed background. -/
theorem firstStrip_terminalBackgroundSlope {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V₀ eps : ℝ} (hΛ : Λ < 0) (hV₀ : 0 < V₀)
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hBackground : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb)
    (source : NonCollapsingSolutionData (uEps eps) (epsilonSeam (b0c n) Λ eps) eps Λ)
    (hDomain : source.domain = regionK ((b0c n)^2) (curveCoeffEps (b0c n) Λ 0) uIn)
    (hRadius : ∀ v ∈ Icc (uEps eps) (epsilonSeam (b0c n) Λ eps),
      source.radius (uEps eps,v) = (rb ∘ toUV n) (uEps eps,v))
    {v : ℝ} (hv : v ∈ Icc (uEps eps) (epsilonSeam (b0c n) Λ eps)) :
    partialV source.domain source.radius (uEps eps, v) =
      partialV (b0D uIn) (rb ∘ toUV n) (uEps eps, v) := by
  have hK : 0 < curveCoeffEps (b0c n) Λ 0 := by
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hSub : source.domain ⊆ b0D uIn := by
    rw [hDomain]
    intro p hp
    have hUpper := hp.2.2.2
    exact ⟨hp.1, hp.2.2.1, hUpper.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have hMap : MapsTo (toUV n) (b0D uIn) (b0P n uIn V₀) := by
    intro p hp
    have hu : p.1 < 0 := hp.2.1.trans_lt hp.2.2
    exact ⟨hp.1, hu, (b0Vchart_le_iff (by omega) hu hp.2.2).2 hp.2.1,
      ((b0Vchart_neg (n := n) hp.2.2).trans hV₀).le⟩
  have hCone : ∀ w ∈ Icc (uEps eps) (epsilonSeam (b0c n) Λ eps),
      (uEps eps, w) ∈ b0D uIn := fun w hw => hSub (source.cone w hw)
  have hPoint := hCone v hv
  have hChart : DifferentiableAt ℝ (toUV n) (uEps eps, v) := by
    have hV : DifferentiableAt ℝ (b0Vchart n) v :=
      (((hasDerivAt_abs_neg hPoint.2.2).rpow_const (p := 1 / (2 * (n : ℝ)))
        (Or.inl (abs_pos.mpr hPoint.2.2.ne).ne')).neg).differentiableAt
    have hSnd : DifferentiableAt ℝ (Prod.snd : ℝ × ℝ → ℝ) (uEps eps, v) :=
      differentiableAt_snd
    have hOutgoing := DifferentiableAt.comp (uEps eps, v) hV hSnd
    exact differentiableAt_fst.prodMk hOutgoing
  have hBgDiff := (hBackground.2.2.2.1.differentiableOn (by norm_num) _ (hMap hPoint)).comp
    (uEps eps, v) hChart.differentiableWithinAt hMap
  have hSourceDiff := source.solution.2.2.2.1.differentiableOn (by norm_num) _ (source.cone v hv)
  have hSrc := trace_hasDerivWithinAt source.cone hSourceDiff
  have hBg := trace_hasDerivWithinAt hCone hBgDiff
  exact (uniqueDiffOn_Icc source.hab v hv).eq_deriv _ hSrc
    (hBg.congr_of_mem hRadius hv)

/-- The corrected outgoing anomaly can be computed from the background fields
on the whole range up to the right endpoint, including the constant extension
to the left of the seam. -/
theorem firstStrip_outgoingAnomaly_eq {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V₀ eps : ℝ} (hΛ : Λ < 0) (hV₀ : 0 < V₀) (heps : eps ∈ Ioo (0 : ℝ) 1)
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hBackground : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb)
    (source : NonCollapsingSolutionData (uEps eps) (epsilonSeam (b0c n) Λ eps) eps Λ)
    (hDomain : source.domain = regionK ((b0c n)^2) (curveCoeffEps (b0c n) Λ 0) uIn)
    (hRadius : ∀ v ∈ Icc (uEps eps) (epsilonSeam (b0c n) Λ eps),
      source.radius (uEps eps,v) = (rb ∘ toUV n) (uEps eps,v)) :
    let power := firstStripPowerV (b0c n) eps
    let inv := outgoingPowerInverse (firstStripIndex (b0c n) eps)
    let t := uEps eps
    let seam := power t
    ∀ W ≤ power (epsilonSeam (b0c n) Λ eps),
      let v := inv (if seam < W then W else seam)
      eps * (2 - eps) * Real.log (2 * partialV source.domain source.radius (t, v)) =
        eps * (2 - eps) * Real.log (2 * partialV (b0D uIn) (rb ∘ toUV n) (t, v)) := by
  intro power inv t seam W hW v
  have htNeg : t < 0 := uEps_neg heps.1
  have hEndNeg : epsilonSeam (b0c n) Λ eps < 0 := by
    unfold epsilonSeam vCurveEps
    have h₁ := Real.rpow_pos_of_pos (show 0 < (4 : ℝ) by norm_num) (zEps (b0c n) eps)
    have h₂ := Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) (1 / (cEps (b0c n) eps)^2)
    have h₃ := Real.rpow_pos_of_pos (abs_pos.mpr htNeg.ne)
      (1 + alphaEps (b0c n) eps / (cEps (b0c n) eps)^2)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos h₁) h₂) h₃
  have ha : (cEps (b0c n) eps)^2 < 1 := by
    rw [cEps, mul_pow]
    have hεsq : (1 - eps)^2 ≤ 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr heps.2.le) (le_of_lt heps.1), heps.1]
    calc
      (1 - eps)^2 * b0c n^2 ≤ 1 * b0c n^2 := mul_le_mul_of_nonneg_right hεsq (sq_nonneg _)
      _ < 1 := by simpa only [one_mul] using (b0Par_c_sq_mem n hn).1.2
  have hm : 0 < firstStripIndex (b0c n) eps := by
    unfold firstStripIndex
    exact one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr ha))
  have hPowerNeg {x : ℝ} (hx : x < 0) : power x < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) _)
  have hInv {x : ℝ} (hx : x < 0) : inv (power x) = x :=
    rrF1ChDef_powerInverse_left hm hx
  have hMono := (rrF1ChDef_powerInverseGeometry hm).2
  have hv : v ∈ Icc t (epsilonSeam (b0c n) Λ eps) := by
    by_cases h : seam < W
    · have hWneg := hW.trans_lt (hPowerNeg hEndNeg)
      change inv (if seam < W then W else seam) ∈ _
      rw [ite_eq_left h]
      exact ⟨(hInv htNeg).symm.trans_le (hMono (hPowerNeg htNeg) hWneg h).le,
        (hMono.monotoneOn hWneg (hPowerNeg hEndNeg) hW).trans_eq (hInv hEndNeg)⟩
    · change inv (if seam < W then W else seam) ∈ _
      rw [ite_eq_right h, hInv htNeg]
      exact ⟨le_rfl, source.hab.le⟩
  rw [firstStrip_terminalBackgroundSlope hn hΛ hV₀ hBackground source hDomain hRadius hv]

/-- The exact frozen coefficient equals the anomaly of the audited
corrected chart throughout the range used by its derivative bounds. -/
theorem firstStrip_frozenAnomaly_eq {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V₀ eps : ℝ} (hΛ : Λ < 0) (hV₀ : 0 < V₀) (heps : eps ∈ Ioo (0 : ℝ) 1)
    (hTime : uIn ≤ uEps eps)
    {Ωb rb φb r : ℝ × ℝ → ℝ}
    (hBackground : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb)
    (hCenter : HasCenterData (b0D uIn) (phiCenterLog (b0c n))
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n))
    (hFull : regionI (b0c n) Λ uIn ∪ regionII (b0c n) Λ uIn = b0D uIn)
    (hPull : EqOn r (rb ∘ toUV n) (b0D uIn))
    (source : NonCollapsingSolutionData (uEps eps) (epsilonSeam (b0c n) Λ eps) eps Λ)
    (hDomain : source.domain = regionK ((b0c n)^2) (curveCoeffEps (b0c n) Λ 0) uIn)
    (hRadius : ∀ v ∈ Icc (uEps eps) (epsilonSeam (b0c n) Λ eps),
      source.radius (uEps eps,v) = (rb ∘ toUV n) (uEps eps,v)) :
    let c := b0c n
    let power := firstStripPowerV c eps
    let inv := outgoingPowerInverse (firstStripIndex c eps)
    let t := uEps eps
    let seam := power t
    ∀ W ≤ power (epsilonSeam c Λ eps),
      hHatFn c Λ uIn eps r W =
        eps * (2 - eps) * Real.log
          (2 * partialV source.domain source.radius (t, inv (if seam < W then W else seam))) := by
  intro c power inv t seam W hW
  have ht : t < 0 := uEps_neg heps.1
  have hcε : 0 < cEps c eps := mul_pos (sub_pos.mpr heps.2) (b0Par_c_pos n hn)
  have hd : (cEps c eps) ^ 2 < 1 :=
    (pow_le_pow_left₀ hcε.le
      (mul_le_of_le_one_left (b0Par_c_pos n hn).le (by linarith only [heps.1])) 2).trans_lt
      (b0Par_c_sq_mem n hn).1.2
  have hm : 0 < firstStripIndex c eps :=
    one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr hd))
  have hVN : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps t hΛ hcε.ne' ht
  have hNeg {v : ℝ} (hv : v < 0) : power v < 0 :=
    neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  have hWneg := hW.trans_lt (hNeg hVN)
  have hInv {v : ℝ} (hv : v < 0) : inv (power v) = v :=
    rrF1ChDef_powerInverse_left hm hv
  have hMono := (rrF1ChDef_powerInverseGeometry hm).2
  have htInv : t < inv W ↔ seam < W := by
    have hh := hMono.lt_iff_lt (hNeg ht) hWneg
    change inv (power t) < inv W ↔ seam < W at hh
    rwa [hInv ht] at hh
  have hInvAbs : inv W = -|W| ^ (2 * firstStripIndex c eps) := by
    dsimp only [inv, outgoingPowerInverse]
    rw [abs_of_neg hWneg]
  have hA := firstStrip_outgoingAnomaly_eq hn hΛ hV₀ heps hBackground source hDomain hRadius W hW
  change _ = eps * (2 - eps) * Real.log
    (2 * partialV (b0D uIn) (rb ∘ toUV n) (t, inv (if seam < W then W else seam))) at hA
  rw [hA]
  unfold hHatFn
  change (if t < -|W| ^ (2 * firstStripIndex c eps) then
      eps * (2 - eps) * Real.log (2 * partialV
        (regionI c Λ uIn ∪ regionII c Λ uIn) r (t,-|W| ^ (2 * firstStripIndex c eps)))
      else 0) = _
  rw [← hInvAbs, hFull]
  by_cases h : seam < W
  · rw [ite_eq_left h, ite_eq_left (htInv.mpr h)]
    have hv : inv W ≤ epsilonSeam c Λ eps :=
      (hMono.monotoneOn hWneg (hNeg hVN) hW).trans_eq (hInv hVN)
    rw [Calc.partialV_congr hPull ⟨hTime,(htInv.mpr h).le,hv.trans_lt hVN⟩]
  · rw [ite_eq_right h, ite_eq_right (mt htInv.mp h), hInv ht]
    have hRv := (hCenter.2 (t,t) ⟨hTime,le_rfl,ht⟩ rfl).1
    rw [hRv]
    norm_num

/-- The frozen anomaly has ordinary derivatives off the seam, even at the
upper edge of the perturbed strip. The relevant negative background fibre
extends past that edge. -/
theorem firstStrip_frozenAnomaly_smooth_off_seam {c Λ uIn ε : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hFull : regionI c Λ uIn ∪ regionII c Λ uIn = b0D uIn)
    (hBackground : IsDoubleNullSolution 3 Λ (b0D uIn) Ω r φ)
    (hSlope : ∀ p ∈ b0D uIn, 0 < partialV (b0D uIn) r p)
    (hTime : uIn ≤ uEpsVal ε)
    (hm : 0 < 1 / (2 * (1 - ((1 - ε) * c) ^ 2)))
    {W : ℝ} (hW : W < 0) (hSeam : W ≠ coordVEpsMap c ε (uEpsVal ε)) :
    ContDiffAt ℝ 3 (hHatFn c Λ uIn ε r) W := by
  let t := uEpsVal ε
  let m := 1 / (2 * (1 - ((1 - ε) * c) ^ 2))
  let v := outgoingPowerInverse m
  have hInv := (rrF1ChDef_powerInverseGeometry hm).1
  have hv : ContDiffAt ℝ 3 v W := hInv.contDiffAt (Iio_mem_nhds hW)
  have hRepr : ∀ Z < 0, hHatFn c Λ uIn ε r Z =
      if t < v Z then ε * (2 - ε) * Real.log (2 * partialV (b0D uIn) r (t, v Z)) else 0 := by
    intro Z hZ
    unfold hHatFn
    rw [hFull, abs_of_neg hZ]
    rfl
  have hvW : v W < 0 :=
    neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hW) _)
  have ht : t < 0 := by
    unfold t uEpsVal
    exact neg_lt_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hEq : v (coordVEpsMap c ε t) = t := rrF1ChDef_powerInverse_left hm ht
  have hNeg : coordVEpsMap c ε t < 0 :=
    neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _)
  have hvNe : v W ≠ t := by
    intro he
    apply hSeam
    exact (rrF1ChDef_powerInverseGeometry hm).2.injOn hW hNeg (he.trans hEq.symm)
  rcases lt_or_gt_of_ne hvNe with hlt | hgt
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hW, hv.continuousAt.eventually_lt continuousAt_const hlt] with Z hZ hltZ
    exact (hRepr Z hZ).trans (ite_eq_right (not_lt_of_gt hltZ))
  · have hVreg : ContDiffOn ℝ 3 (partialV (b0D uIn) r) (b0D uIn) :=
      DoubleNull.contDiffOn_partialV (n := 3) hBackground.2.2.2.1 hBackground.2.1
    have hFibre : MapsTo (fun x : ℝ => (t,x)) (Ioo t 0) (b0D uIn) :=
      fun x hx => ⟨hTime,hx.1.le,hx.2⟩
    have hLog : ContDiffOn ℝ 3 (fun x => Real.log (2 * partialV (b0D uIn) r (t,x)))
        (Ioo t 0) := by
      have hRead := hVreg.comp (show ContDiffOn ℝ 3 (fun x : ℝ => (t,x)) (Ioo t 0) by fun_prop) hFibre
      exact (contDiffOn_const.mul hRead).log (fun x hx => mul_ne_zero (by norm_num)
        (hSlope _ (hFibre hx)).ne')
    have hReg := ((contDiffAt_const (c := ε * (2 - ε))).mul
      ((hLog.contDiffAt (Ioo_mem_nhds hgt hvW)).comp W hv))
    apply hReg.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hW, continuousAt_const.eventually_lt hv.continuousAt hgt] with Z hZ hgtZ
    exact (hRepr Z hZ).trans (ite_eq_left hgtZ)

end CriticalCollapse.Cond
