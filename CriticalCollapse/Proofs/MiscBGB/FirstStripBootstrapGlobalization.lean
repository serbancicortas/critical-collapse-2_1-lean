module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripBootstrapTopology
public import CriticalCollapse.Proofs.MiscBGB.FirstStripBootstrapEnergies
public import CriticalCollapse.Proofs.MiscBGB.FirstStripBootstrapFields

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set MeasureTheory B0 NCData Gt36

/-- O2-BOOT (RR-O2 §6.3), propagation of the four estimates over the
whole closed first strip of an existing solution. The two energies
vanish at the matching boundary. Joint continuity of their integrands
suffices, and only the two logarithmic rows need strict boundary data.
The analytic improvement is applied on the closed past of each point. -/
theorem firstStrip_globalize_bootstrap {n : ℕ} (hn : 4 ≤ n)
    {c Lambda eps uIn a d1 d2 M1 M2 C0 : ℝ} (hLambda : Lambda < 0)
    (he : 0 < eps) (hce : cEps c eps ≠ 0) (huIn : -1 ≤ uIn)
    (hM1 : 0 < M1) (hM2 : 0 < M2) (hC0 : 0 < C0)
    {P Q logGamma logRadius : ℝ × ℝ → ℝ} :
    let S := firstStripCommonDomain n c Lambda eps uIn
    let VC := fun u => b0Vchart n (vCurveEps c Lambda eps u)
    let UC := fun V => uCurve (cEps c eps) Lambda (b0vOfV n V)
    let B1 := fun p : ℝ × ℝ =>
      (∫ V in VC p.1..p.2, (P (p.1,V))^2) +
        (∫ u in p.1..UC p.2, ∫ V in VC u..p.2, |u|⁻¹*(P (u,V))^2)
    let B2 := fun p : ℝ × ℝ => ∫ u in p.1..UC p.2, |u|^a*(Q (u,p.2))^2
    let K1 := fun p : ℝ × ℝ => M1*eps^2*|p.1|^d1
    let K2 := fun p : ℝ × ℝ => M2*eps^2*|p.1|^d2
    let Klog := fun p : ℝ × ℝ => 2*C0*eps*(1+Real.log (1/|p.1|))
    ContinuousOn P S → ContinuousOn Q S →
    ContinuousOn logGamma S → ContinuousOn logRadius S →
    (∀ p ∈ S, p.2 = VC p.1 → |logGamma p| < Klog p ∧ |logRadius p| < Klog p) →
    (∀ p ∈ S,
      (∀ q ∈ S, p.1 ≤ q.1 → q.2 ≤ p.2 →
        B1 q ≤ K1 q ∧ B2 q ≤ K2 q ∧ |logGamma q| ≤ Klog q ∧ |logRadius q| ≤ Klog q) →
      B1 p < K1 p ∧ B2 p < K2 p ∧ |logGamma p| < Klog p ∧ |logRadius p| < Klog p) →
    ∀ p ∈ S,
      B1 p ≤ K1 p ∧ B2 p ≤ K2 p ∧ |logGamma p| ≤ Klog p ∧ |logRadius p| ≤ Klog p := by
  intro S VC UC B1 B2 K1 K2 Klog hP hQ hgamma hradius hinit himprove
  have hn1 : 1 ≤ n := by omega
  have hmem (p : ℝ × ℝ) := firstStripCommonDomain_iff hn1 (uIn := uIn) hLambda he hce p
  have hnegative (p : ℝ × ℝ) (hp : p ∈ S) : p.1 < 0 :=
    ((hmem p).1 hp).1.2.trans_lt (Elem.uEps_neg he)
  have habs (p : ℝ × ℝ) (hp : p ∈ S) : 0 < |p.1| :=
    abs_pos.mpr (hnegative p hp).ne
  have hpow (b : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1|^b) S :=
    continuousOn_fst.abs.rpow_const (fun p hp => Or.inl (habs p hp).ne')
  have hinv : ContinuousOn (fun p : ℝ × ℝ => |p.1|⁻¹) S :=
    continuousOn_fst.abs.inv₀ (fun p hp => (habs p hp).ne')
  have hB1 : ContinuousOn B1 S :=
    (firstStrip_bootstrap_integrals_continuous hn hLambda he hce (hP.pow 2)).1.add
      (firstStrip_bootstrap_integrals_continuous hn hLambda he hce (hinv.mul (hP.pow 2))).2.2
  have hB2 : ContinuousOn B2 S :=
    (firstStrip_bootstrap_integrals_continuous hn hLambda he hce ((hpow a).mul (hQ.pow 2))).2.1
  have hK1 : ContinuousOn K1 S := continuousOn_const.mul (hpow d1)
  have hK2 : ContinuousOn K2 S := continuousOn_const.mul (hpow d2)
  have hratio : ContinuousOn (fun p : ℝ × ℝ => 1/|p.1|) S := by simpa only [one_div] using hinv
  have hKlog : ContinuousOn Klog S :=
    continuousOn_const.mul (continuousOn_const.add
      (hratio.log (fun p hp => (one_div_pos.mpr (habs p hp)).ne')))
  have hp1 (p : ℝ × ℝ) (hp : p ∈ S) : 0 < K1 p :=
    mul_pos (mul_pos hM1 (sq_pos_of_pos he)) (Real.rpow_pos_of_pos (habs p hp) _)
  have hp2 (p : ℝ × ℝ) (hp : p ∈ S) : 0 < K2 p :=
    mul_pos (mul_pos hM2 (sq_pos_of_pos he)) (Real.rpow_pos_of_pos (habs p hp) _)
  have hplog (p : ℝ × ℝ) (hp : p ∈ S) : 0 < Klog p := by
    have hsmall : |p.1| ≤ 1 := by
      rw [abs_of_neg (hnegative p hp)]
      linarith only [huIn,((hmem p).1 hp).1.1]
    have hl := Real.log_nonneg ((one_le_div (habs p hp)).2 hsmall)
    exact mul_pos (mul_pos (mul_pos (by norm_num) hC0) he) (by linarith)
  let F : ℝ × ℝ → ℝ := fun p =>
    max (max (B1 p/K1 p) (B2 p/K2 p)) (max (|logGamma p|/Klog p) (|logRadius p|/Klog p))
  have hF : ContinuousOn F S :=
    ((hB1.div hK1 (fun p hp => (hp1 p hp).ne')).sup
      (hB2.div hK2 (fun p hp => (hp2 p hp).ne'))).sup
      ((hgamma.abs.div hKlog (fun p hp => (hplog p hp).ne')).sup
        (hradius.abs.div hKlog (fun p hp => (hplog p hp).ne')))
  have hweak (p : ℝ × ℝ) (hp : p ∈ S) :
      F p ≤ 1 ↔ B1 p ≤ K1 p ∧ B2 p ≤ K2 p ∧ |logGamma p| ≤ Klog p ∧ |logRadius p| ≤ Klog p := by
    simp only [F,max_le_iff,div_le_iff₀ (hp1 p hp),div_le_iff₀ (hp2 p hp),
      div_le_iff₀ (hplog p hp),one_mul,and_assoc]
  have hstrict (p : ℝ × ℝ) (hp : p ∈ S) :
      F p < 1 ↔ B1 p < K1 p ∧ B2 p < K2 p ∧ |logGamma p| < Klog p ∧ |logRadius p| < Klog p := by
    simp only [F,max_lt_iff,div_lt_iff₀ (hp1 p hp),div_lt_iff₀ (hp2 p hp),
      div_lt_iff₀ (hplog p hp),one_mul,and_assoc]
  have hcurve (p : ℝ × ℝ) (hp : p ∈ S) (hpC : p.2 = VC p.1) : UC p.2 = p.1 := by
    have hneg := vCurveEps_neg c Lambda eps p.1 hLambda hce (hnegative p hp)
    change uCurve (cEps c eps) Lambda (b0vOfV n p.2) = p.1
    rw [hpC,show VC p.1 = b0Vchart n (vCurveEps c Lambda eps p.1) from rfl,
      (background_power_chart 1 hn).leftInvOn hneg,firstStrip_epsilon_curve_eq hce]
    exact Riid288.uCurve_vCurve (sq_pos_of_ne_zero hce) hLambda (hnegative p hp)
  have hinitial (p : ℝ × ℝ) (hp : p ∈ S) (hpC : p.2 = VC p.1) : F p < 1 := by
    have hUC := hcurve p hp hpC
    have hzero1 : B1 p = 0 := by simp only [B1,← hpC,hUC,intervalIntegral.integral_same,add_zero]
    have hzero2 : B2 p = 0 := by simp only [B2,hUC,intervalIntegral.integral_same]
    refine (hstrict p hp).2 ⟨?_,?_,hinit p hp hpC⟩
    · rw [hzero1]; exact hp1 p hp
    · rw [hzero2]; exact hp2 p hp
  have h := firstStrip_source_bootstrap_first_contact hn1 hLambda he hce hF hinitial
    (fun p hp H => (hstrict p hp).2 (himprove p hp
      (fun q hq hu hV => (hweak q hq).1 (H q hq hu hV))))
  exact fun p hp => (hweak p hp).1 (h p hp).le

/-- O2-BOOT (RR-O2 §6.3), globalization of the actual common-chart
bootstrap rows on two existing source solutions. The transport
improvements on their past domains and the two matching logarithmic
estimates are the remaining analytic inputs to this step. -/
theorem firstStrip_globalize_source_bootstrap {n : ℕ} (hn : 4 ≤ n)
    {c Lambda eps uIn eta M1 M2 C0 : ℝ} (hLambda : Lambda < 0) (he : 0 < eps)
    (he1 : eps ≤ 1) (hce : cEps c eps ≠ 0) (huIn : -1 ≤ uIn)
    (hM1 : 0 < M1) (hM2 : 0 < M2) (hC0 : 0 < C0)
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} :
    let S := firstStripCommonDomain n c Lambda eps uIn
    let a := c^2
    let alpha := a*(a+1)
    let VC := fun u => b0Vchart n (vCurveEps c Lambda eps u)
    let UC := fun V => uCurve (cEps c eps) Lambda (b0vOfV n V)
    let scaled := fun p => (1-eps)*phi p
    let P := differenceV S n eps phiE scaled
    let Q := differenceU S phiE scaled
    let B1 := fun p : ℝ × ℝ =>
      (∫ V in VC p.1..p.2, (P (p.1,V))^2) +
        (∫ u in p.1..UC p.2, ∫ V in VC u..p.2, |u|⁻¹*(P (u,V))^2)
    let B2 := fun p : ℝ × ℝ => ∫ u in p.1..UC p.2, |u|^a*(Q (u,p.2))^2
    let L3 := fun p => Real.log (bondiGamma S OE rE p/bondiGamma S O r p)
    let L4 := fun p => Real.log (vEpsFactor n eps p.2*partialV S rE p) -
      Real.log (partialV S r p)
    let K1 := fun p : ℝ × ℝ => M1*eps^2*|p.1|^(alpha+a-1-2*eta)
    let K2 := fun p : ℝ × ℝ => M2*eps^2*|p.1|^((5*(n:ℝ)-1)/(4*(n:ℝ)^2)-2*eta)
    let Klog := fun p : ℝ × ℝ => 2*C0*eps*(1+Real.log (1/|p.1|))
    IsDoubleNullSolution 2 Lambda S O r phi →
    IsDoubleNullSolution 2 Lambda S OE rE phiE →
    (∀ p ∈ S, 0 < partialV S r p ∧ 0 < partialV S rE p) →
    (∀ p ∈ S, p.2 = VC p.1 → |L3 p| < Klog p ∧ |L4 p| < Klog p) →
    (∀ p ∈ S,
      (∀ q ∈ S, p.1 ≤ q.1 → q.2 ≤ p.2 →
        B1 q ≤ K1 q ∧ B2 q ≤ K2 q ∧ |L3 q| ≤ Klog q ∧ |L4 q| ≤ Klog q) →
      B1 p < K1 p ∧ B2 p < K2 p ∧ |L3 p| < Klog p ∧ |L4 p| < Klog p) →
    ∀ p ∈ S, B1 p ≤ K1 p ∧ B2 p ≤ K2 p ∧ |L3 p| ≤ Klog p ∧ |L4 p| ≤ Klog p := by
  intro S a alpha VC UC scaled P Q B1 B2 L3 L4 K1 K2 Klog hsol hsolE hrv hinit hstep
  obtain ⟨hP,hQ,hL3,hL4⟩ := firstStrip_bootstrap_fields_continuous (by omega : 1 ≤ n)
    hLambda he he1 hce hsol hsolE hrv
  exact firstStrip_globalize_bootstrap hn hLambda he hce huIn hM1 hM2 hC0
    hP hQ hL3 hL4 hinit hstep

end CriticalCollapse.MiscBGB
