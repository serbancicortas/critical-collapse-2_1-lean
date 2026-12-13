module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripEpsilonChart
public import CriticalCollapse.Proofs.MiscBGB.FirstStripMultiplier

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 NCData Gt36 DoubleNull

/-- O2-BOOT (RR-O2 §6.3), continuity of the difference fields in
(B1)--(B4) for two classical solutions on the actual common-chart strip.
The scalar differences use the defined outgoing multiplier. The two
logarithmic differences are continuous up to the matching curve because
each radial derivative and both lapses are positive there. -/
theorem firstStrip_bootstrap_fields_continuous {n : ℕ} (hn : 1 ≤ n)
    {c Lambda eps uIn : ℝ} (hLambda : Lambda < 0) (he : 0 < eps) (he1 : eps ≤ 1)
    (hce : cEps c eps ≠ 0) {O r phi OE rE phiE : ℝ × ℝ → ℝ} :
    let S := firstStripCommonDomain n c Lambda eps uIn
    let scaledPhi := fun p => (1-eps)*phi p
    let g := bondiGamma S O r
    let ge := bondiGamma S OE rE
    IsDoubleNullSolution 2 Lambda S O r phi →
    IsDoubleNullSolution 2 Lambda S OE rE phiE →
    (∀ p ∈ S, 0 < partialV S r p ∧ 0 < partialV S rE p) →
    ContinuousOn (differenceV S n eps phiE scaledPhi) S ∧
    ContinuousOn (differenceU S phiE scaledPhi) S ∧
    ContinuousOn (fun p => Real.log (ge p/g p)) S ∧
    ContinuousOn (fun p => Real.log (vEpsFactor n eps p.2 * partialV S rE p) -
      Real.log (partialV S r p)) S := by
  intro S scaledPhi g ge hsol hsolE hrv
  have hVneg (p : ℝ × ℝ) (hp : p ∈ S) : p.2 < 0 :=
    ((firstStripCommonDomain_iff hn hLambda he hce p).1 hp).2.2.trans_lt
      (b0Vchart_neg (vCurveEps_neg c Lambda eps _ hLambda hce (Elem.uEps_neg he)))
  have hvneg (p : ℝ × ℝ) (hp : p ∈ S) : b0vOfV n p.2 < 0 :=
    b0vOfV_neg (hVneg p hp)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hv : Continuous (b0vOfV n) :=
    (continuous_abs.rpow_const (fun _ => Or.inr (by positivity : 0 ≤ 2*(n:ℝ)))).neg
  have hvabs : ContinuousOn (fun p : ℝ × ℝ => |b0vOfV n p.2|) S :=
    (hv.comp continuous_snd).continuousOn.abs
  have hfactor : ContinuousOn (fun p : ℝ × ℝ => vEpsFactor n eps p.2) S := by
    unfold vEpsFactor
    exact continuousOn_const.mul (hvabs.rpow_const
      (fun p hp => Or.inl (abs_pos.mpr (hvneg p hp).ne).ne'))
  have hfactorPos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < vEpsFactor n eps p.2 :=
    mul_pos (iifR_nEps_ratio_log hn he.le he1).1
      (Real.rpow_pos_of_pos (abs_pos.mpr (hvneg p hp).ne) _)
  have hscaled : ContDiffOn ℝ 2 scaledPhi S :=
    contDiffOn_const.mul hsol.2.2.2.2.1
  have hP : ContinuousOn (differenceV S n eps phiE scaledPhi) S :=
    (hfactor.mul (contDiffOn_partialV (n := 1) hsolE.2.2.2.2.1 hsolE.2.1).continuousOn).sub
      (contDiffOn_partialV (n := 1) hscaled hsol.2.1).continuousOn
  have hQ : ContinuousOn (differenceU S phiE scaledPhi) S :=
    (contDiffOn_partialU (n := 1) hsolE.2.2.2.2.1 hsolE.2.1).continuousOn.sub
      (contDiffOn_partialU (n := 1) hscaled hsol.2.1).continuousOn
  have hR := (contDiffOn_partialV (n := 2) hsol.2.2.2.1 hsol.2.1).continuousOn
  have hRE := (contDiffOn_partialV (n := 2) hsolE.2.2.2.1 hsolE.2.1).continuousOn
  have hg : ContinuousOn g S := hsol.2.2.1.continuousOn.div hR
    (fun p hp => (hrv p hp).1.ne')
  have hge : ContinuousOn ge S := hsolE.2.2.1.continuousOn.div hRE
    (fun p hp => (hrv p hp).2.ne')
  have hgPos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < g p :=
    div_pos (hsol.2.2.2.2.2.1 p hp) (hrv p hp).1
  have hgePos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < ge p :=
    div_pos (hsolE.2.2.2.2.2.1 p hp) (hrv p hp).2
  refine ⟨hP,hQ,?_,?_⟩
  · exact (hge.div hg (fun p hp => (hgPos p hp).ne')).log
      (fun p hp => (div_pos (hgePos p hp) (hgPos p hp)).ne')
  · exact ((hfactor.mul hRE).log
      (fun p hp => (mul_pos (hfactorPos p hp) (hrv p hp).2).ne')).sub
      (hR.log (fun p hp => (hrv p hp).1.ne'))

end CriticalCollapse.MiscBGB
