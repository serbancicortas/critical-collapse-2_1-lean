module

public import CriticalCollapse.Proofs.RrChainA.FirstLapseTransport
public import CriticalCollapse.Proofs.Rij276.LapseKernels
public import CriticalCollapse.Proofs.Ri211.SourceForcing
public import CriticalCollapse.Proofs.GarfProv.Solves
public import CriticalCollapse.Proofs.Rij276.CentreWeighted

@[expose] public section
namespace CriticalCollapse.Prio7
open Set MeasureTheory DoubleNull NCData Elem Rrx294 GammaCe GarfExact RrChainA Rij276 Ri211

/-- Graph nodes R63B-4 K2a and RR-F1-L1 (RR-63B-STEPS §5.2).
On the above-seam branch the true first lapse jet minus its signed
anomaly is controlled by the prescribed cone term and the integrated
three scalar and lapse kernels. The physical signed transport is
derived from the exact solution and cone data. -/
theorem r63b4_clippedLapseFirstAboveSeam
    {eps c L uIn A B C δ : ℝ} (hL : L < 0) (hce : cEps c eps ≠ 0)
    (heps : 0 < eps) (hδ : 0 < δ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (S : NonCollapsingSolutionData (uEps eps) (epsilonSeam c L eps) eps L)
    (hdom : S.domainEps = regionIEps uIn (uEps eps) c L eps)
    {p : ℝ × ℝ} (hp : p ∈ S.domainEps) (hAbove : uEps eps < p.2) :
    let a := uEps eps
    let D := regionIEps uIn a c L eps
    let d := (cEps c eps)^2
    let ell := fun q => Real.log (S.OmegaEpsSq q)-Real.log (lapse (cEps c eps) q)
    let bg := fun v => derivWithin (fun t => Real.log (S.OmegaSq (a,t))-
      Real.log (garfinkleGamma c (a,t)/2)) (Icc a (epsilonSeam c L eps)) v
    let h₁ := fun v => eps*(2-eps)*
      (partialV S.domain (partialV S.domain S.radius) (a,v)/partialV S.domain S.radius (a,v))
    let Q := fun q => -(partialU D S.phiEps q*partialV D S.phiEps q-
      partialU D (phi (cEps c eps)) q*partialV D (phi (cEps c eps)) q)+(L/2)*S.OmegaEpsSq q
    (∀ t ∈ Icc p.1 a,
      |Q (t,p.2)| ≤ A*(|t|/|p.2|)^d+B*|t|^(δ-1)+C*(|t|^δ*|t*p.2|^(-(1:ℝ)/2))) →
    let M := |(1-eps)^2*bg p.2|+A*|p.1| *(|p.1|/|p.2|)^d+
      (B/δ)*|p.1|^δ+2*C*|p.1|^δ*Real.sqrt (|p.1|/|p.2|)
    |partialV D ell p-h₁ p.2| ≤ M ∧ |partialV D ell p| ≤ M+|h₁ p.2| := by
  intro a D d ell bg h₁ Q hQ M
  have hpR : p ∈ D := by
    change p ∈ regionIEps uIn (uEps eps) c L eps
    exact hdom ▸ hp
  have ha : a < 0 := uEps_neg heps
  obtain ⟨_,hseg⟩ := rrP_outgoingTransportSegment hL hce ha hpR hAbove.le
  have hv : p.2 < 0 := hpR.2.2.2.trans_lt
    (vCurveEps_neg c L eps p.1 hL hce (hpR.2.1.trans_lt ha))
  have hle : p.1 ≤ a := hpR.2.1
  have huv : p.1 ≤ p.2 := hpR.2.2.1
  let kernel := fun t : ℝ =>
    A*(|t|/|p.2|)^d+B*|t|^(δ-1)+C*(|t|^δ*|t*p.2|^(-(1:ℝ)/2))
  have hKr : ContinuousOn kernel (Icc p.1 p.2) := by
    have hn (t : ℝ) (ht : t ∈ Icc p.1 p.2) : 0 < |t| := abs_pos.mpr (ht.2.trans_lt hv).ne
    have hr : ContinuousOn (fun t : ℝ => (|t|/|p.2|)^d) (Icc p.1 p.2) :=
      (continuous_abs.continuousOn.div_const _).rpow_const
        (fun t ht => Or.inl (div_pos (hn t ht) (abs_pos.mpr hv.ne)).ne')
    have hm : ContinuousOn (fun t : ℝ => |t*p.2|^(-(1:ℝ)/2)) (Icc p.1 p.2) :=
      ((continuous_abs.comp (continuous_id.mul continuous_const)).continuousOn).rpow_const (fun t ht =>
        Or.inl (abs_ne_zero.mpr (mul_ne_zero (ht.2.trans_lt hv).ne hv.ne)))
    exact ((hr.const_mul A).add ((negative_segment_power_continuous hv).const_mul B)).add
      (((negative_segment_power_continuous hv).mul hm).const_mul C)
  have hI := hKr.intervalIntegrable_of_Icc (μ := volume) huv
  have hI' : IntervalIntegrable kernel volume p.1 a := hI.mono_set
    (by rw [uIcc_of_le hle,uIcc_of_le huv]; exact Icc_subset_Icc_right hAbove.le)
  have hDE : D ⊆ GarfExact.D0 := by
    intro q hq
    exact ⟨hq.2.2.1,hq.2.2.2.trans_lt
      (vCurveEps_neg c L eps q.1 hL hce (hq.2.1.trans_lt ha))⟩
  have hSol : IsDoubleNullSolution 3 L D S.OmegaEpsSq S.radiusEps S.phiEps := by
    change IsDoubleNullSolution 3 L (regionIEps uIn (uEps eps) c L eps)
      S.OmegaEpsSq S.radiusEps S.phiEps
    exact hdom ▸ S.solutionEps
  have hG := Model2.isDoubleNullSolution_mono (garfExact_solution (cEps c eps) 2 le_rfl) hDE hSol.2.1
  have hfU := (contDiffOn_partialU (n := 1) (hSol.2.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn
  have hfV := (contDiffOn_partialV (n := 1) (hSol.2.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn
  have hgU := (contDiffOn_partialU (n := 1) hG.2.2.2.2.1 hG.2.1).continuousOn
  have hgV := (contDiffOn_partialV (n := 1) hG.2.2.2.2.1 hG.2.1).continuousOn
  have hQc : ContinuousOn Q D := ((hfU.mul hfV).sub (hgU.mul hgV)).neg.add
    (hSol.2.2.1.continuousOn.const_mul (L/2))
  have hIQ : IntervalIntegrable (fun t => |Q (t,p.2)|) volume p.1 a :=
    (hQc.abs.comp (by fun_prop) hseg).intervalIntegrable_of_Icc hle
  have hBnd := intervalIntegral.integral_mono_on hle hIQ hI' hQ
  have hFull := intervalIntegral.integral_mono_interval
    (a := p.1) (b := a) (c := p.1) (d := p.2) le_rfl hle hAbove.le
    (ae_of_all _ fun _ => by dsimp [kernel]; positivity) hI
  have hK := incoming_lapse_kernel_integral (d := d) huv hv (sq_nonneg _) hδ hA hB hC
  have hactual := rrF1L1_actualFirstTransport hL hce heps S hdom p hpR hAbove
  change partialV D ell p-h₁ p.2 = (1-eps)^2*bg p.2-∫ t in p.1..a, Q (t,p.2) at hactual
  have hM : |partialV D ell p-h₁ p.2| ≤ M := by
    rw [hactual]
    have hAbs := intervalIntegral.abs_integral_le_integral_abs
      (f := fun t => Q (t,p.2)) (μ := volume) hle
    have hIneq := hAbs.trans (hBnd.trans (hFull.trans hK))
    exact (abs_sub _ _).trans ((add_le_add_right hIneq _).trans_eq (by dsimp [M]; ring))
  refine ⟨hM,?_⟩
  have hh := abs_add_le (partialV D ell p-h₁ p.2) (h₁ p.2)
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add_left hM _)

/-- Graph node R63B-4, K2a–b (RR-63B-STEPS §5.2).
The three lapse transport kernels follow from the first scalar
error estimates and the zeroth-order lapse comparison. -/
theorem r63b4_firstLapseForcing {D : Set (ℝ × ℝ)} {O r f : ℝ × ℝ → ℝ}
    {L c δ A B C G : ℝ} (hs : IsDoubleNullSolution 2 L D O r f)
    (hD0 : D ⊆ D0) (hc : |c| ≤ 1) (hδ : 0 ≤ δ)
    (hA : 0 ≤ A)
    {p : ℝ × ℝ} (hp : p ∈ D) (hU1 : |p.1| ≤ 1) :
    let df := fun q => f q-phi c q
    let X := |p.1| / |p.2|
    |partialU D df p| ≤ A*|p.1|^δ →
    |partialV D df p| ≤ B*|p.1| *X^(c^2)+C*|p.1|^δ →
    O p ≤ G*X^(c^2) →
    |partialU D (partialV D (fun q => Real.log (O q)-Real.log (lapse c q))) p| ≤
      ((1+A)*B+|L| /2*G)*X^(c^2)+(1+A)*C*|p.1|^(δ-1)+
        A*(|p.1|^δ*|p.1*p.2|^(-(1:ℝ)/2)) := by
  intro df X hu' hv' hO
  have hbase := riaEs_background_weights hc (hD0 hp)
  have hbg := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hD0 hs.2.1
  have hGf : ContDiffOn ℝ 1 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hdiffU := Model2.partialU_subset hD0 hs.2.1 hp
    (hGf.differentiableOn one_ne_zero p (hD0 hp))
  have hdiffV := Model2.partialV_subset hD0 hs.2.1 hp
    (hGf.differentiableOn one_ne_zero p (hD0 hp))
  have hU : 0 < |p.1| := abs_pos.mpr (((hD0 hp).1.trans_lt (hD0 hp).2).ne)
  have hGu : |partialU D (phi c) p| ≤ |p.1|⁻¹ := by rw [hdiffU]; exact hbase.1
  have hGv : |partialV D (phi c) p| ≤ |p.1*p.2|^(-(1:ℝ)/2) := by
    rw [hdiffV]
    exact hbase.2.1
  have hfu := hs.2.2.2.2.1.differentiableOn (by norm_num) p hp
  have hgu := hbg.2.2.2.2.1.differentiableOn (by norm_num) p hp
  have hdu : partialU D df p = partialU D f p-partialU D (phi c) p :=
    partialU_sub (hs.2.1 p hp) hfu hgu
  have hdv : partialV D df p = partialV D f p-partialV D (phi c) p :=
    partialV_sub (hs.2.1 p hp) hfu hgu
  have hUδ : |p.1|^δ ≤ |p.1|⁻¹ :=
    (Real.rpow_le_one (abs_nonneg _) hU1 hδ).trans ((one_le_inv₀ hU).2 hU1)
  have hfu' : |partialU D f p| ≤ (1+A)/|p.1| := by
    have hh := abs_add_le (partialU D df p) (partialU D (phi c) p)
    have heq : partialU D df p+partialU D (phi c) p = partialU D f p := by rw [hdu]; ring
    rw [heq] at hh
    exact (hh.trans (add_le_add (hu'.trans (mul_le_mul_of_nonneg_left hUδ hA)) hGu)).trans_eq (by ring)
  have hP₁ := mul_le_mul hfu' hv' (abs_nonneg _) (show 0 ≤ (1+A)/|p.1| by positivity)
  have hP₂ := mul_le_mul hu' hGv (abs_nonneg _) (show 0 ≤ A*|p.1|^δ by positivity)
  have hP₃ := mul_le_mul_of_nonneg_left hO (show 0 ≤ |L| /2 by positivity)
  rw [rrF1L1_firstJetForcing hs hbg hp]
  have hId : partialU D f p*partialV D f p-partialU D (phi c) p*partialV D (phi c) p =
      partialU D f p*partialV D df p+partialU D df p*partialV D (phi c) p := by
    rw [hdu,hdv]
    ring
  rw [hId]
  have hAbs := abs_add_le
    (-(partialU D f p*partialV D df p+partialU D df p*partialV D (phi c) p)) ((L/2)*O p)
  rw [abs_neg,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (hs.2.2.2.2.2.1 p hp)] at hAbs
  have hSum := abs_add_le (partialU D f p*partialV D df p) (partialU D df p*partialV D (phi c) p)
  rw [abs_mul,abs_mul] at hSum
  exact (hAbs.trans ((add_le_add_left hSum _).trans
    (add_le_add (add_le_add hP₁ hP₂) hP₃))).trans_eq (by
      rw [Real.rpow_sub_one hU.ne']
      field_simp
      ring)

/-- Graph node R63B-4 (RR-63B-STEPS §5.2).
The first scalar and lapse errors vanish at the regular centre on the
actual closed domain. The first weighted scalar jets vanish there
using the derivative of the full product at zero radius. -/
theorem r63b4_centerScalarAndLapseFirst {D : Set (ℝ × ℝ)} {O r f : ℝ × ℝ → ℝ}
    {L c u : ℝ} (hs : IsDoubleNullSolution 2 L D O r f)
    (hd : HasCenterData D (phiCenterLog c) O r f) (hD : D ⊆ D0) (hp : (u,u) ∈ D) :
    let df := fun q => f q-phi c q
    let ell := fun q => Real.log (O q)-Real.log (lapse c q)
    df (u,u) = 0 ∧
    partialU D df (u,u) = 0 ∧ partialV D df (u,u) = 0 ∧
    partialU D (weightedScalar r f c) (u,u) = 0 ∧ partialV D (weightedScalar r f c) (u,u) = 0 ∧
    partialU D ell (u,u) = 0 ∧ partialV D ell (u,u) = 0 := by
  intro df ell
  have hp0 := hD hp
  have hu := hp0.2
  obtain ⟨_,hf,hfU,hfV,hO,hOU,hOV⟩ := hd.2 _ hp rfl
  obtain ⟨_,_,_,hgf,hgfU,hgfV,hgO,_,hgOU,hgOV⟩ := garfExact_centre c u hu
  have hr := (hd.1 _ hp).2.mpr rfl
  have hDiffO := hs.2.2.1.differentiableOn (by norm_num) (u,u) hp
  have hDifff := hs.2.2.2.2.1.differentiableOn (by norm_num) (u,u) hp
  have hG := garfExact_solution c 2 le_rfl
  have hDifffG := hG.2.2.2.2.1.differentiableOn (by norm_num) (u,u) hp0
  have hDiffOG := hG.2.2.1.differentiableOn (by norm_num) (u,u) hp0
  have hPosO : O (u,u) ≠ 0 := by rw [hO]; norm_num
  have hPosG : lapse c (u,u) ≠ 0 := by rw [hgO]; norm_num
  have hφ₀ : df (u,u) = 0 := by change f (u,u)-phi c (u,u) = 0; rw [hf,hgf]; simp [phiCenterLog]
  have hφU : partialU D df (u,u) = 0 := by
    rw [show partialU D df (u,u) = _ from partialU_sub (hs.2.1 _ hp) hDifff (hDifffG.mono hD),
      Model2.partialU_subset hD hs.2.1 hp hDifffG,hfU,hgfU,GarfProv.phiCenterLog_deriv c hu]
    ring
  have hφV : partialV D df (u,u) = 0 := by
    rw [show partialV D df (u,u) = _ from partialV_sub (hs.2.1 _ hp) hDifff (hDifffG.mono hD),
      Model2.partialV_subset hD hs.2.1 hp hDifffG,hfV,hgfV,GarfProv.phiCenterLog_deriv c hu]
    ring
  have hw := sqrtProduct_hasFDerivWithinAt_zero
    (hs.2.2.2.1.continuousOn _ hp) (hDifff.sub (hDifffG.mono hD)) hr hφ₀
  refine ⟨hφ₀,hφU,hφV,?_,?_,?_,?_⟩
  · rw [show partialU D (weightedScalar r f c) (u,u) = _ from
      partialU_eq_of_hasFDerivWithinAt hw (hs.2.1 _ hp)]
    simp
  · rw [show partialV D (weightedScalar r f c) (u,u) = _ from
      partialV_eq_of_hasFDerivWithinAt hw (hs.2.1 _ hp)]
    simp
  · rw [show partialU D ell (u,u) = _ from
      partialU_sub (hs.2.1 _ hp) (hDiffO.log hPosO) ((hDiffOG.mono hD).log hPosG),
      GT03.partialU_log (hs.2.1 _ hp) hDiffO hPosO,
      GT03.partialU_log (hs.2.1 _ hp) (hDiffOG.mono hD) hPosG,
      Model2.partialU_subset hD hs.2.1 hp hDiffOG,hOU,hgOU]
    simp
  · rw [show partialV D ell (u,u) = _ from
      partialV_sub (hs.2.1 _ hp) (hDiffO.log hPosO) ((hDiffOG.mono hD).log hPosG),
      GT03.partialV_log (hs.2.1 _ hp) hDiffO hPosO,
      GT03.partialV_log (hs.2.1 _ hp) (hDiffOG.mono hD) hPosG,
      Model2.partialV_subset hD hs.2.1 hp hDiffOG,hOV,hgOV]
    simp

/-- R63B-4 K2a below and on the seam. The incoming segment ends at the
regular centre, where the lapse error has zero outgoing derivative. -/
theorem r63b4_clippedLapseFirstAtOrBelowSeam
    {uIn a c L eps A B C δ : ℝ} {O r f : ℝ × ℝ → ℝ}
    (hL : L < 0) (ha : a < 0) (hc : cEps c eps ≠ 0)
    (hδ : 0 < δ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    let D := regionIEps uIn a c L eps
    let ce := cEps c eps
    let ell := fun q => Real.log (O q)-Real.log (lapse ce q)
    IsDoubleNullSolution 2 L D O r f → HasCenterData D (phiCenterLog ce) O r f →
    ∀ p ∈ D, p.2 ≤ a →
      (∀ s ∈ Ioo p.1 p.2, |partialU D (partialV D ell) (s,p.2)| ≤
        A*(|s|/|p.2|)^(ce^2)+B*|s|^(δ-1)+C*(|s|^δ*|s*p.2|^(-(1:ℝ)/2))) →
      |partialV D ell p| ≤
        A*|p.1| *(|p.1|/|p.2|)^(ce^2)+(B/δ)*|p.1|^δ+2*C*|p.1|^δ*Real.sqrt (|p.1|/|p.2|) := by
  intro D ce ell hs hd p hp hBelow hForcing
  have huv := hp.2.2.1
  have hv := hBelow.trans_lt ha
  have hK := rrP_curveCoefficient_pos (c := c) (eps := eps) hL
  have hSeg (s : ℝ) (hst : s ∈ Icc p.1 p.2) : (s,p.2) ∈ D := by
    have habs : |s| ≤ |p.1| := by
      rw [abs_of_neg (hst.2.trans_lt hv),abs_of_neg (huv.trans_lt hv)]
      exact neg_le_neg hst.1
    have hpow := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg s) habs (by positivity : 0 ≤ ce^2+2)) hK.le
    refine ⟨hp.1.trans hst.1,hst.2.trans hBelow,hst.2,?_⟩
    have hCurve := hp.2.2.2
    change p.2 ≤ vCurveEps c L eps s
    rw [rrP_curveFormula hc] at hCurve ⊢
    linarith only [hCurve,hpow]
  have hD0 : D ⊆ D0 := fun q hq =>
    ⟨hq.2.2.1,hq.2.2.2.trans_lt
      (vCurveEps_neg c L eps q.1 hL hc (hq.2.1.trans_lt ha))⟩
  have hBG := Model2.isDoubleNullSolution_mono (garfExact_solution ce 2 le_rfl) hD0 hs.2.1
  have hJet : ContDiffOn ℝ 1 (partialV D ell) D := contDiffOn_partialV
    ((hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub
      (hBG.2.2.1.log (fun q hq => (hBG.2.2.2.2.2.1 q hq).ne'))) hs.2.1
  have hZero := (r63b4_centerScalarAndLapseFirst hs hd hD0 (hSeg p.2 ⟨huv,le_rfl⟩)).2.2.2.2.2.2
  let kernel := fun s : ℝ =>
    A*(|s|/|p.2|)^(ce^2)+B*|s|^(δ-1)+C*(|s|^δ*|s*p.2|^(-(1:ℝ)/2))
  have hKc : ContinuousOn kernel (Icc p.1 p.2) := by
    have hpos (s : ℝ) (hst : s ∈ Icc p.1 p.2) : 0 < |s| :=
      abs_pos.mpr (hst.2.trans_lt hv).ne
    have hratio : ContinuousOn (fun s => (|s|/|p.2|)^(ce^2)) (Icc p.1 p.2) :=
      (continuous_abs.continuousOn.div_const _).rpow_const
        (fun s hst => Or.inl (div_pos (hpos s hst) (abs_pos.mpr hv.ne)).ne')
    have hprod : ContinuousOn (fun s : ℝ => |s*p.2|^(-(1:ℝ)/2)) (Icc p.1 p.2) :=
      ((continuous_abs.comp (continuous_id.mul continuous_const)).continuousOn).rpow_const
        (fun s hst => Or.inl (abs_ne_zero.mpr (mul_ne_zero (hst.2.trans_lt hv).ne hv.ne)))
    exact ((hratio.const_mul A).add ((negative_segment_power_continuous hv).const_mul B)).add
      (((negative_segment_power_continuous hv).mul hprod).const_mul C)
  have hTrans := incoming_null_majorant huv (hJet.continuousOn.comp (by fun_prop) hSeg) hSeg
    (fun s hst => hJet.differentiableOn one_ne_zero _ (hSeg s ⟨hst.1.le,hst.2.le⟩))
    hForcing (hKc.intervalIntegrable_of_Icc (μ := volume) huv)
  rw [hZero,sub_zero,Prod.mk.eta] at hTrans
  exact hTrans.trans (incoming_lapse_kernel_integral huv hv (sq_nonneg ce) hδ hA hB hC)

end CriticalCollapse.Prio7
