module

public import CriticalCollapse.Proofs.RrChainA.SignedTransport
public import CriticalCollapse.Proofs.RrChainA.AnomalyBoundarySharpness
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull NCData Elem Rrx294 GammaCe GarfExact

/-- Graph nodes RR-P/RR-F1-L1 (P63-65-RERUNS L114–126;
RR-F1-DOWNSTREAM L50–58): the actual outgoing boundary evaluation and
the whole u-integration segment belong to their literal source regions. -/
theorem rrP_outgoingTransportSegment {c Λ eps uIn a : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (ha : a < 0)
    {p : ℝ × ℝ} (hp : p ∈ regionIEps uIn a c Λ eps) (hav : a ≤ p.2) :
    p.2 ∈ Icc a (vCurveEps c Λ eps a) ∧
    ∀ t ∈ Icc p.1 a, (t,p.2) ∈ regionIEps uIn a c Λ eps := by
  have hK := rrP_curveCoefficient_pos (c := c) (eps := eps) hΛ
  have hu : p.1 < 0 := hp.2.1.trans_lt ha
  have hcurve (t : ℝ) (ht : t ∈ Icc p.1 a) : p.2 ≤ vCurveEps c Λ eps t := by
    have ht0 : t < 0 := ht.2.trans_lt ha
    have habs : |t| ≤ |p.1| := by rw [abs_of_neg ht0,abs_of_neg hu]; linarith [ht.1]
    have hm := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg t) habs (by positivity : 0 ≤ (cEps c eps)^2+2)) hK.le
    have hbound := hp.2.2.2
    rw [rrP_curveFormula hc] at hbound ⊢
    linarith only [hbound,hm]
  exact ⟨⟨hav,hcurve a ⟨hp.2.1,le_rfl⟩⟩,
    fun t ht => ⟨hp.1.trans ht.1,ht.2,ht.2.trans hav,hcurve t ht⟩⟩

/-- Graph node RR-F1-L1 (RR-F1-DOWNSTREAM L54–58): subtracting
an actual zero-Lambda reference from the actual lapse wave equation gives
the precise first-jet forcing, with frozen derivatives within one domain. -/
theorem rrF1L1_firstJetForcing {S : Set (ℝ × ℝ)} {Λ : ℝ}
    {O r phi OG rG phiG : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ S O r phi)
    (hsG : IsDoubleNullSolution 2 0 S OG rG phiG)
    {p : ℝ × ℝ} (hp : p ∈ S) :
    partialU S (partialV S (fun q => Real.log (O q)-Real.log (OG q))) p =
      -(partialU S phi p*partialV S phi p-partialU S phiG p*partialV S phiG p)+
        (Λ/2)*O p := by
  have hO : ContDiffOn ℝ 2 (fun q => Real.log (O q)) S :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hOG : ContDiffOn ℝ 2 (fun q => Real.log (OG q)) S :=
    hsG.2.2.1.log (fun q hq => (hsG.2.2.2.2.2.1 q hq).ne')
  have heq : EqOn (partialV S (fun q => Real.log (O q)-Real.log (OG q)))
      (fun q => partialV S (fun q => Real.log (O q)) q-
        partialV S (fun q => Real.log (OG q)) q) S := by
    intro q hq
    exact partialV_sub (hs.2.1 q hq)
      (hO.differentiableOn (by norm_num) q hq) (hOG.differentiableOn (by norm_num) q hq)
  rw [partialU_congr heq hp,partialU_sub (hs.2.1 p hp)
    (differentiableWithinAt_partialV hO hs.2.1 hp)
    (differentiableWithinAt_partialV hOG hs.2.1 hp)]
  have hw := (hs.2.2.2.2.2.2 p hp).2.2.1
  have hwG := (hsG.2.2.2.2.2.2 p hp).2.2.1
  simp only [zero_mul,add_zero] at hwG
  linarith only [hw,hwG]

/-- Graph node RR-F1-L1 (RR-F1-DOWNSTREAM L50–58): the actual
first lapse jet transports the source anomaly exactly, signed, over the
literal u-segment in Region I-epsilon. Its forcing and integrability are
derived from the source fields and equations, with no independent transport
or forcing premise. Uniform majorant estimates and higher jets remain
separate obligations. -/
theorem rrF1L1_actualFirstTransport {eps c Λ uIn : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (heps : 0 < eps)
    (D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (hdom : D.domainEps = regionIEps uIn (uEps eps) c Λ eps) :
    let a := uEps eps
    let R := regionIEps uIn a c Λ eps
    let L := fun q => Real.log (D.OmegaEpsSq q)-Real.log (lapse (cEps c eps) q)
    let bg := fun v => derivWithin (fun w => Real.log (D.OmegaSq (a,w))-
      Real.log (garfinkleGamma c (a,w)/2)) (Icc a (epsilonSeam c Λ eps)) v
    let h1 := fun v => eps*(2-eps)*
      (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
    let forcing := fun q =>
      -(partialU R D.phiEps q*partialV R D.phiEps q-
        partialU R (phi (cEps c eps)) q*partialV R (phi (cEps c eps)) q)+
          (Λ/2)*D.OmegaEpsSq q
    ∀ p ∈ R, a < p.2 →
      partialV R L p-h1 p.2 = (1-eps)^2*bg p.2-
        ∫ t in p.1..a, forcing (t,p.2) := by
  intro a R L bg h1 forcing
  have hdomR : D.domainEps = R := hdom
  have ha : a < 0 := uEps_neg heps
  have hs : IsDoubleNullSolution 2 Λ R D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hdomR]
    exact ⟨le_rfl,D.solutionEps.2.1,D.solutionEps.2.2.1.of_le (by norm_num),
      D.solutionEps.2.2.2.1.of_le (by norm_num),D.solutionEps.2.2.2.2.1.of_le (by norm_num),
      D.solutionEps.2.2.2.2.2⟩
  have hsub : R ⊆ GarfExact.D0 := by
    intro q hq
    exact ⟨hq.2.2.1,hq.2.2.2.trans_lt (vCurveEps_neg c Λ eps q.1 hΛ hc (hq.2.1.trans_lt ha))⟩
  have hsG := Model2.isDoubleNullSolution_mono
    (garfExact_solution (cEps c eps) 2 le_rfl) hsub hs.2.1
  have hlog : ContDiffOn ℝ 2 L R :=
    (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub
      (hsG.2.2.1.log (fun q hq => (hsG.2.2.2.2.2.1 q hq).ne'))
  have hjet : ContDiffOn ℝ 1 (partialV R L) R := contDiffOn_partialV hlog hs.2.1
  have hpu := contDiffOn_partialU (hs.2.2.2.2.1.of_le (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)) hs.2.1
  have hpv := contDiffOn_partialV (hs.2.2.2.2.1.of_le (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)) hs.2.1
  have hpuG := contDiffOn_partialU (hsG.2.2.2.2.1.of_le (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)) hs.2.1
  have hpvG := contDiffOn_partialV (hsG.2.2.2.2.1.of_le (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)) hs.2.1
  have hforce : ContinuousOn forcing R :=
    ((hpu.continuousOn.mul hpv.continuousOn).sub
      (hpuG.continuousOn.mul hpvG.continuousOn)).neg.add
        (hs.2.2.1.continuousOn.const_mul (Λ/2))
  intro p hp hav
  obtain ⟨hv,hsegment⟩ := rrP_outgoingTransportSegment hΛ hc ha hp hav.le
  have hb : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps a hΛ hc ha
  have hboundary : partialV R L (a,p.2) = (1-eps)^2*bg p.2+h1 p.2 := by
    have htrace := trace_hasDerivWithinAt (D := R) (a := a) (b := epsilonSeam c Λ eps)
      (fun w hw => by rw [← hdomR]; exact D.coneEps w hw)
      (hlog.differentiableOn (by norm_num) (a,p.2) (by rw [← hdomR]; exact D.coneEps _ hv))
    have heq : EqOn (fun w => Real.log (D.OmegaEpsSq (a,w))-
        Real.log (garfinkleGamma (cEps c eps) (a,w)/2)) (fun w => L (a,w))
        (Icc a (epsilonSeam c Λ eps)) := by
      intro w hw
      dsimp only
      rw [LocexRi184.garfinkleGamma_eq _ (show (a,w) ∈ garfinkleDomain from ⟨hw.1,hw.2.trans_lt hb⟩)]
      simp [L,GarfExact.gamma]
    have hid := rrF1L1_firstBoundaryJet D hb c hv
    change derivWithin (fun w => Real.log (D.OmegaEpsSq (a,w))-
      Real.log (garfinkleGamma (cEps c eps) (a,w)/2)) (Icc a (epsilonSeam c Λ eps)) p.2 =
        (1-eps)^2*bg p.2+h1 p.2 at hid
    rw [(htrace.congr_of_mem heq hv).derivWithin (uniqueDiffOn_Icc D.hab _ hv)] at hid
    exact hid
  have hd : ∀ t ∈ Icc p.1 a,
      HasDerivWithinAt (fun t => partialV R L (t,p.2)) (forcing (t,p.2)) (Icc p.1 a) t := by
    intro t ht
    have hpath : HasDerivWithinAt (fun s : ℝ => ((s,p.2) : ℝ × ℝ)) (1,0) (Icc p.1 a) t := by
      simpa using (hasDerivWithinAt_id t (Icc p.1 a)).prodMk (hasDerivWithinAt_const t (Icc p.1 a) p.2)
    have hh := (hjet.differentiableOn (by norm_num) (t,p.2) (hsegment t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt
      t hpath hsegment
    change HasDerivWithinAt _ (partialU R (partialV R L) (t,p.2)) _ _ at hh
    rw [rrF1L1_firstJetForcing hs hsG (hsegment t ht)] at hh
    exact hh
  have hi : IntervalIntegrable (fun t => forcing (t,p.2)) volume p.1 a := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp.2.1]
    exact hforce.comp (by fun_prop) hsegment
  exact rrF1L1_signedTransport hp.2.1 hd hi hboundary

end CriticalCollapse.RrChainA
