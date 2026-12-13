module

public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
public import CriticalCollapse.Proofs.Geom.BPast
public import CriticalCollapse.Proofs.RiiEps.FirstStripDomain
public import CriticalCollapse.Proofs.RrChainE.FirstStripBulkMeasure
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 Elem Geom NCData RiiEps EpsChainB

set_option autoImplicit false

/-- The covered energy theorem and the fixed difference interfaces
use the same closed strip in the background chart. -/
theorem firstStrip_sourceDomain_eq {n : ℕ} (hn : 4 ≤ n) {Λ uIn eps : ℝ}
    (hΛ : Λ < 0) :
    firstStripSourceDomain n Λ uIn eps = firstStripV n (b0c n) Λ uIn eps :=
  first_strip_source_eq_image (by omega : 1 ≤ n) hΛ

/-- A relative bootstrap past in the physical strip is a relative bootstrap
past in the chart used by the energy theorem. -/
theorem firstStrip_bootstrapPast_toUV {n : ℕ} (hn : 4 ≤ n) {Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (he₁ : eps < 1) {S' : Set (ℝ × ℝ)}
    (hPast : IsBPast (RrChainC.firstStrip (b0c n) Λ uIn eps) S') :
    IsBPast (firstStripSourceDomain n Λ uIn eps) (toUV n '' S') := by
  let S := RrChainC.firstStrip (b0c n) Λ uIn eps
  have hD : firstStripSourceDomain n Λ uIn eps = toUV n '' S :=
    firstStrip_sourceDomain_eq hn hΛ
  have hEnd : Rrx294.epsilonSeam (b0c n) Λ eps < 0 :=
    vCurveEps_neg (b0c n) Λ eps (uEps eps) hΛ
      (mul_pos (sub_pos.mpr he₁) (b0Par_c_pos n hn)).ne' (uEps_neg he)
  rw [hD]
  refine ⟨image_mono hPast.1, ?_⟩
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hOrder
  have hqNeg := hq.2.trans_lt hEnd
  have hpNeg := (hPast.1 hp).2.trans_lt hEnd
  have hBack : bLe q p :=
    ⟨hOrder.1, (b0Vchart_le_iff (by omega : 1 ≤ n) hqNeg hpNeg).mp hOrder.2⟩
  exact mem_image_of_mem _ (hPast.2 _ hp _ hq hBack)

/-- The real-power coefficient in the covered energy theorem equals
the fixed (D_V) multiplier. -/
theorem firstStrip_differenceMultiplier_eq {n : ℕ} (hn : 4 ≤ n) (eps y : ℝ) :
    let a := (b0c n)^2
    let ae := (cEps (b0c n) eps)^2
    vEpsFactor n eps y = ((1-a)/(1-ae))*|y|^(2*(n : ℝ)*(ae-a)) := by
  intro a ae
  have ha : a = 1 - 1 / (2 * (n : ℝ)) := b0Par_c_sq n hn
  have hE : ae-a = a*eps*(eps-2) := by dsimp only [a, ae, cEps]; ring
  have hCoeff : nEps n eps / (n : ℝ) = (1-a)/(1-ae) := by
    unfold nEps
    have hAe : (1-eps)^2*a = ae := by dsimp only [a, ae, cEps]; ring
    rw [← ha, hAe, show 1-a = (2 * (n : ℝ))⁻¹ by rw [ha, sub_sub_cancel, one_div]]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [vEpsFactor, hCoeff, ← ha, ← hE]
  unfold b0vOfV
  rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _), Real.rpow_eq_pow,
    ← Real.rpow_mul (abs_nonneg y)]

/-- The set integral in the covered outgoing energy is the iterated
integral in the fixed interface, and the horizontal endpoint is the
same inverse matching-curve value in both formulations. -/
theorem firstStrip_energyIntegrals_eq {n : ℕ} (hn : 4 ≤ n) {Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (he₁ : eps < 1)
    {P : ℝ × ℝ → ℝ} (hP : ContinuousOn P (firstStripSourceDomain n Λ uIn eps))
    {p : ℝ × ℝ} (hp : p ∈ firstStripSourceDomain n Λ uIn eps) :
    let c := b0c n
    let t := fun u => coordV n (vCurveEps c Λ eps u)
    let b := Function.invFunOn t (Icc uIn (uEps eps)) p.2
    let W := (Icc p.1 b ×ˢ Icc (t p.1) (t b)) ∩ {q : ℝ × ℝ | t q.1 ≤ q.2}
    t b = p.2 ∧ b = uCurve (cEps c eps) Λ (b0vOfV n p.2) ∧
    MeasurableSet W ∧ W ⊆ firstStripSourceDomain n Λ uIn eps ∧
    t p.1 ≤ p.2 ∧ p.1 ≤ b ∧ (∀ x ∈ Icc p.1 b, t x ≤ p.2) ∧
    (∫ q in W, (P q)^2/|q.1|) =
      ∫ x in p.1..b, ∫ y in t x..p.2, |x|⁻¹*(P (x,y))^2 := by
  intro c t b W
  let d := cEps c eps
  have hd : 0 < d := mul_pos (sub_pos.mpr he₁) (b0Par_c_pos n hn)
  have htEq (x : ℝ) : t x = b0Vchart n (vCurve d Λ x) := by
    dsimp only [t, d]
    rw [Eps290.vCurveEps_eq_vCurve]
    rfl
  have hCurve : Continuous (vCurve d Λ) := by
    rw [show vCurve d Λ = _ from funext (Riid288.vCurve_eq (sq_pos_of_pos hd))]
    exact (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by positivity)))).neg
  have ht : Continuous t := by
    rw [show t = _ from funext htEq]
    have hChart : Continuous (b0Vchart n) :=
      (continuous_abs.rpow_const (fun _ => Or.inr (chartExp_pos (by omega : 1 ≤ n)).le)).neg
    exact hChart.comp hCurve
  have hCut : uEps eps < 0 := uEps_neg he
  have hNeg (x : ℝ) (hx : x < 0) : vCurve d Λ x < 0 := by
    rw [Riid288.vCurve_eq (sq_pos_of_pos hd)]
    exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos d hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) _))
  let I := Icc uIn (uEps eps)
  have hMono : StrictMonoOn t I := by
    intro x hx y hy hxy
    have hx' := hx.2.trans_lt hCut
    have hy' := hy.2.trans_lt hCut
    rw [htEq, htEq, b0Vchart_lt_iff (by omega : 1 ≤ n) (hNeg x hx') (hNeg y hy')]
    exact source_curve_strictMono hd hΛ hx' hy' hxy
  have hp' : p.1 ∈ I ∧ p.2 ∈ Icc (t p.1) (t (uEps eps)) := by
    refine ⟨⟨hp.1,hp.2.1⟩, ?_⟩
    rw [htEq,htEq]
    exact ⟨hp.2.2.1,hp.2.2.2⟩
  obtain ⟨s, hs, hsEq⟩ := intermediate_value_Icc hp'.1.2 ht.continuousOn hp'.2
  have hsI : s ∈ I := ⟨hp'.1.1.trans hs.1,hs.2⟩
  have hb : b = s := by
    dsimp only [b]
    rw [← hsEq]
    exact hMono.injOn.leftInvOn_invFunOn hsI
  have hbI : b ∈ Icc p.1 (uEps eps) := hb ▸ hs
  have hbEq : t b = p.2 := hb ▸ hsEq
  have hbNeg := hbI.2.trans_lt hCut
  have hY : p.2 < 0 := by rw [← hbEq, htEq]; exact b0Vchart_neg (hNeg b hbNeg)
  have hv : b0vOfV n p.2 = vCurve d Λ b := by
    have hEq : b0Vchart n (b0vOfV n p.2) = b0Vchart n (vCurve d Λ b) := by
      rw [b0Vchart_b0vOfV (by omega) hY, ← htEq, hbEq]
    exact le_antisymm
      ((b0Vchart_le_iff (by omega : 1 ≤ n) (b0vOfV_neg hY) (hNeg b hbNeg)).mp hEq.le)
      ((b0Vchart_le_iff (by omega : 1 ≤ n) (hNeg b hbNeg) (b0vOfV_neg hY)).mp hEq.ge)
  have hOn : ∀ x ∈ Icc p.1 b, x ∈ I := fun _ hx =>
    ⟨hp'.1.1.trans hx.1, hx.2.trans hbI.2⟩
  have hVS (x : ℝ) (hx : x ∈ Icc p.1 b) : t x ∈ Icc (t p.1) p.2 :=
    ⟨hMono.monotoneOn hp'.1 (hOn x hx) hx.1,
      (hMono.monotoneOn (hOn x hx) (hOn b ⟨hbI.1,le_rfl⟩) hx.2).trans_eq hbEq⟩
  have hPreimage (y : ℝ) (hy : y ∈ Icc (t p.1) p.2) :
      ∃ x ∈ Icc p.1 b, t x = y := by
    rw [← hbEq] at hy
    exact intermediate_value_Icc hbI.1 ht.continuousOn hy
  have hW : W ⊆ firstStripSourceDomain n Λ uIn eps := by
    intro q hq
    have hX := hOn q.1 hq.1.1
    refine ⟨hX.1,hX.2,?_,?_⟩
    · change b0Vchart n (vCurve d Λ q.1) ≤ q.2
      rw [← htEq]
      exact hq.2
    · exact (hq.1.2.2.trans_eq hbEq).trans hp.2.2.2
  have hMeas : MeasurableSet W := (measurableSet_Icc.prod measurableSet_Icc).inter
    (isClosed_le (ht.comp continuous_fst) continuous_snd).measurableSet
  have hF : ContinuousOn (fun q : ℝ × ℝ => (P q)^2 / |q.1|) W :=
    ((hP.mono hW).pow 2).div continuous_fst.abs.continuousOn
      (fun q hq => abs_ne_zero.mpr ((hOn q.1 hq.1.1).2.trans_lt hCut).ne)
  have hMap := RrChainE.rr64c1_matchingTriangleMeasure (uCurve := Function.invFunOn t I)
    (f := fun q => (P q)^2 / |q.1|)
    hbI.1 hp'.2.1
    (fun y hy => by
      obtain ⟨x,hx,rfl⟩ := hPreimage y hy
      rwa [hMono.injOn.leftInvOn_invFunOn (hOn x hx)])
    hVS
    (fun x hx y hy => by
      obtain ⟨z,hz,rfl⟩ := hPreimage y hy
      rw [hMono.injOn.leftInvOn_invFunOn (hOn z hz)]
      exact hMono.le_iff_le (hOn x hx) (hOn z hz))
    ht (by simpa only [W, hbEq] using hF)
  refine ⟨hbEq, by rw [hv, Riid288.uCurve_vCurve (sq_pos_of_pos hd) hΛ hbNeg], hMeas, hW,
    hp'.2.1, hbI.1, (fun x hx => (hVS x hx).2), ?_⟩
  simpa only [W, hbEq, div_eq_mul_inv, mul_comm] using hMap.1

/-- The two energies bounded by the landed physical energy theorem are
exactly the energies in the fixed bootstrap interface for the same fields
and the same within-domain derivatives. -/
theorem firstStrip_differenceEnergies_of_backgroundEq {n : ℕ} (hn : 4 ≤ n) {Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (he₁ : eps < 1)
    {φe φb φsource : ℝ × ℝ → ℝ} :
    let D := firstStripSourceDomain n Λ uIn eps
    UniqueDiffOn ℝ D → ContDiffOn ℝ 1 φe D → ContDiffOn ℝ 1 φb D → EqOn φb φsource D →
    ∀ p ∈ D,
    let c := b0c n
    let a := c^2
    let ae := (cEps c eps)^2
    let t := fun u => coordV n (vCurveEps c Λ eps u)
    let b := Function.invFunOn t (Icc uIn (uEps eps)) p.2
    let W := (Icc p.1 b ×ˢ Icc (t p.1) (t b)) ∩ {q : ℝ × ℝ | t q.1 ≤ q.2}
    let μ := fun y : ℝ => ((1-a)/(1-ae))*|y|^(2*(n : ℝ)*(ae-a))
    let P := fun q : ℝ × ℝ => μ q.2 * partialV D φe q - (1-eps) * partialV D φsource q
    let Q := fun q : ℝ × ℝ => partialU D φe q - (1-eps) * partialU D φsource q
    differenceEnergyV n c Λ uIn eps φe φb p =
      (∫ y in t p.1..t b, (P (p.1,y))^2) + (∫ q in W, (P q)^2/|q.1|) ∧
    differenceEnergyU n c Λ uIn eps φe φb p = ∫ x in p.1..b, |x|^a*(Q (x,p.2))^2 := by
  intro D hUnique hφe hφb hSource p hp c a ae t b W μ P Q
  have hD := firstStrip_sourceDomain_eq (uIn := uIn) (eps := eps) hn hΛ
  have hv (q : ℝ × ℝ) (hq : q ∈ D) : q.2 < 0 := by
    have ht : uEps eps < 0 := uEps_neg he
    have hc : cEps c eps ≠ 0 := (mul_pos (sub_pos.mpr he₁) (b0Par_c_pos n hn)).ne'
    apply hq.2.2.2.trans_lt
    apply b0Vchart_neg
    simpa only [Eps290.vCurveEps_eq_vCurve, c, cEps, uEps, sourceConeCutoff] using
      vCurveEps_neg c Λ eps (uEps eps) hΛ hc ht
  have hf := hφb.congr hSource.symm
  have hP : ContinuousOn P D := by
    have hμ : ContinuousOn (fun q : ℝ × ℝ => μ q.2) D :=
      continuousOn_const.mul
        (continuous_snd.abs.continuousOn.rpow_const
          (fun q hq => Or.inl (abs_pos.mpr (hv q hq).ne).ne'))
    exact (hμ.mul (Calc.contDiffOn_partialV (n := 0) hUnique hφe).continuousOn).sub
      (continuousOn_const.mul (Calc.contDiffOn_partialV (n := 0) hUnique hf).continuousOn)
  let P₀ := differenceV D n eps φe (fun q => (1-eps) * φb q)
  let Q₀ := differenceU D φe (fun q => (1-eps) * φb q)
  have hPS : EqOn P₀ P D := by
    intro q hq
    dsimp only [P₀]
    rw [differenceV, GT03.partialV_const_mul _ (hUnique q hq)
      (hφb.differentiableOn (by norm_num) q hq), firstStrip_differenceMultiplier_eq hn, Calc.partialV_congr hSource hq]
  have hQS : EqOn Q₀ Q D := by
    intro q hq
    dsimp only [Q₀]
    rw [differenceU, GT03.partialU_const_mul _ (hUnique q hq)
      (hφb.differentiableOn (by norm_num) q hq), Calc.partialU_congr hSource hq]
  obtain ⟨hbEq, hbCurve, hMeas, hW, hLeft, hRight, hEdge, hBulk⟩ :=
    firstStrip_energyIntegrals_eq hn hΛ he he₁ (hP.congr hPS) hp
  have hBulkEq : (∫ x in p.1..b, ∫ y in t x..p.2, |x|⁻¹*|P₀ (x,y)|^2) =
      ∫ q in W, (P q)^2/|q.1| := by
    simp only [sq_abs]
    rw [← hBulk]
    apply setIntegral_congr_fun hMeas
    intro q hq
    change (P₀ q)^2 / |q.1| = (P q)^2 / |q.1|
    rw [hPS (hW hq)]
  constructor
  · unfold differenceEnergyV
    rw [← hD, ← hbCurve]
    change (∫ y in t p.1..p.2, |P₀ (p.1,y)|^2) +
      (∫ x in p.1..b, ∫ y in t x..p.2, |x|⁻¹*|P₀ (x,y)|^2) = _
    rw [hBulkEq]
    congr 1
    rw [← hbEq]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (hLeft.trans_eq hbEq.symm)] at hy
    have hyD : (p.1,y) ∈ D := hW ⟨⟨⟨le_rfl,hRight⟩,hy⟩,hy.1⟩
    change |P₀ (p.1,y)|^2 = (P (p.1,y))^2
    rw [hPS hyD, sq_abs]
  · unfold differenceEnergyU
    rw [← hD, ← hbCurve]
    change (∫ x in p.1..b, |x|^a*|Q₀ (x,p.2)|^2) = _
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hRight] at hx
    have hxD : (x,p.2) ∈ D := by
      exact hW ⟨⟨hx,⟨hLeft,hbEq.ge⟩⟩, hEdge x hx⟩
    change |x|^a * |Q₀ (x,p.2)|^2 = |x|^a * (Q (x,p.2))^2
    rw [hQS hxD, sq_abs]

/-- Specialization of the common-chart energy identities to the given background representative. -/
theorem firstStrip_differenceEnergies_eq {n : ℕ} (hn : 4 ≤ n) {Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (he₁ : eps < 1)
    {φe φb : ℝ × ℝ → ℝ} :
    let D := firstStripSourceDomain n Λ uIn eps
    UniqueDiffOn ℝ D → ContDiffOn ℝ 1 φe D → ContDiffOn ℝ 1 φb D →
    ∀ p ∈ D,
    let c := b0c n
    let a := c^2
    let ae := (cEps c eps)^2
    let t := fun u => coordV n (vCurveEps c Λ eps u)
    let b := Function.invFunOn t (Icc uIn (uEps eps)) p.2
    let W := (Icc p.1 b ×ˢ Icc (t p.1) (t b)) ∩ {q : ℝ × ℝ | t q.1 ≤ q.2}
    let μ := fun y : ℝ => ((1-a)/(1-ae))*|y|^(2*(n : ℝ)*(ae-a))
    let P := fun q : ℝ × ℝ => μ q.2 * partialV D φe q - (1-eps) * partialV D φb q
    let Q := fun q : ℝ × ℝ => partialU D φe q - (1-eps) * partialU D φb q
    differenceEnergyV n c Λ uIn eps φe φb p =
      (∫ y in t p.1..t b, (P (p.1,y))^2) + (∫ q in W, (P q)^2/|q.1|) ∧
    differenceEnergyU n c Λ uIn eps φe φb p = ∫ x in p.1..b, |x|^a*(Q (x,p.2))^2 := by
  intro D hU hφe hφb
  exact firstStrip_differenceEnergies_of_backgroundEq hn hΛ he he₁ hU hφe hφb (fun _ _ => rfl)

end CriticalCollapse.Cond
