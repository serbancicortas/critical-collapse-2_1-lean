module

public import CriticalCollapse.Proofs.Geom.BPast
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve
public import CriticalCollapse.Proofs.RrChainC.FirstStripUniformCoefficients
public import CriticalCollapse.Proofs.RrChainC.FirstStripRadiusImprovement
public import CriticalCollapse.Proofs.RiiOwnerA.RadiusProduct
public import CriticalCollapse.Proofs.EpsChainB.RealApproximateGamma
public import CriticalCollapse.Proofs.Riia291.Smallness

@[expose] public section
namespace CriticalCollapse.Prio12
open Set MeasureTheory Geom NCData Elem Riixi300 RrChainA RrChainC Rii283 Rrx294 DoubleNull RiiOwnerA

private theorem radius_of_curve_value {c Λ uIn u v A H : ℝ}
    (hΛ : Λ < 0) (hc : c ≠ 0) (hc1 : c ^ 2 < 1)
    (_hcorner : (u, v) ∈ regionII c Λ uIn) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (D : Set (ℝ × ℝ)) (hsub : regionIIUVRect c Λ uIn u v ⊆ D)
    (Ω2 r φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hbound : ∀ p ∈ regionIIUVRect c Λ uIn u v,
      |partialV D r p| ≤
        H * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)))
    {p : ℝ × ℝ} (hp : p ∈ regionIIUVRect c Λ uIn u v) (hX1 : |p.1| ≤ 1)
    (hC : |r (p.1,vCurve c Λ p.1) - (vCurve c Λ p.1-p.1)/2| ≤ A*|p.1|^3) :
    |r p + p.1 / 2| ≤
      (A + Riid288.curveK c Λ / 2 + H * (Riid288.curveK c Λ +
        (Riid288.curveK c Λ) ^ (1 - c ^ 2) / (1 - c ^ 2))) * |p.1| ^ (c ^ 2 + 2) := by
  let a := vCurve c Λ p.1
  let b := p.2
  have hab : a ≤ b := hp.2.2.2.1
  have hb : b < 0 := hp.1.2.2.2
  have hu : p.1 < 0 := hp.1.2.1
  have hX : 0 < |p.1| := abs_pos.mpr hu.ne
  have hK := Riid288.curveK_pos c hΛ
  have ha : |a| = Riid288.curveK c Λ * |p.1| ^ (c ^ 2 + 2) := by
    dsimp [a]
    rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hc), abs_neg,
      abs_of_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (abs_nonneg p.1) _))]
  have ha0 : a < 0 := by
    dsimp [a]
    rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hc)]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos hX _))
  have hmap : MapsTo (fun t => (p.1, t)) (Icc a b) D :=
    fun t ht => hsub (vertical_mem_regionIIUVRect hp ht)
  have hr3 : ContDiffOn ℝ 3 r D := hsol.2.2.2.1
  have hr1 : ContDiffOn ℝ 1 r D := hr3.of_le (by norm_num)
  have hv2 : ContDiffOn ℝ 2 (partialV D r) D := DoubleNull.contDiffOn_partialV hr3 hsol.2.1
  have hpair : ContinuousOn (fun t : ℝ => (p.1, t)) (Icc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hi := radius_slice_integral_bound hc1 hab hb hX.le hH
    (hr1.continuousOn.comp hpair hmap)
    (hv2.continuousOn.comp hpair hmap)
    (fun t ht => vertical_slice_hasDerivWithinAt
      (hr1.differentiableOn one_ne_zero) hmap ht)
    (fun t ht => hbound _ (vertical_mem_regionIIUVRect hp ht))
  have hC' : |r (p.1, a) - (a + |p.1|) / 2| ≤ A * |p.1| ^ 3 := by
    simpa only [abs_of_neg hu, sub_eq_add_neg] using hC
  have hh := radius_remainder_from_slice_bound (sq_nonneg c) hc1 hK hA hH hX hX1 hb ha ha0 hC' hi
  simpa only [Function.comp_def, b, Prod.eta, abs_of_neg hu, neg_div, sub_neg_eq_add] using hh

private theorem incoming_radius_of_curve_value {c Λ uIn u v A G Cr : ℝ}
    (hΛ : Λ < 0) (hc : c ≠ 0) (hc1 : c ^ 2 < 1)
    (hcorner : (u, v) ∈ regionII c Λ uIn)
    (_hA : 0 ≤ A) (hG : 0 ≤ G) (hCr : 0 ≤ Cr) (D : Set (ℝ × ℝ)) (hsub : regionIIUVRect c Λ uIn u v ⊆ D)
    (Ω2 r φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hΩ : ∀ p ∈ regionIIUVRect c Λ uIn u v,
      Ω2 p ≤ G * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2))
    (hr : ∀ p ∈ regionIIUVRect c Λ uIn u v,
      |r p + p.1 / 2| ≤ Cr * |p.1| ^ (c ^ 2 + 2))
    {p : ℝ × ℝ} (hp : p ∈ regionIIUVRect c Λ uIn u v) (hX1 : |p.1| ≤ 1)
    (hC : |partialU D r (p.1,vCurve c Λ p.1)+1/2| ≤ A*|p.1|^2) :
    (|∫ t in vCurve c Λ p.1..p.2, Ω2 (p.1, t) * r (p.1, t)| ≤
      (G * (1 / 2 + Cr) * (Riid288.curveK c Λ) ^ (1 - c ^ 2) / (1 - c ^ 2)) * |p.1| ^ (2 : ℕ)) ∧
    |partialU D r p + 1 / 2| ≤
      (A + |Λ| / 2 * (G * (1 / 2 + Cr) *
        (Riid288.curveK c Λ) ^ (1 - c ^ 2) / (1 - c ^ 2))) * |p.1| ^ (2 : ℕ) := by
  let a := vCurve c Λ p.1
  let b := p.2
  have hab : a ≤ b := hp.2.2.2.1
  have hb : b < 0 := hp.1.2.2.2
  have hu : p.1 < 0 := hp.1.2.1
  have hX : 0 < |p.1| := abs_pos.mpr hu.ne
  have hK := Riid288.curveK_pos c hΛ
  have ha : |a| = Riid288.curveK c Λ * |p.1| ^ (c ^ 2 + 2) := by
    dsimp [a]
    rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hc), abs_neg,
      abs_of_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (abs_nonneg p.1) _))]
  have hmap : MapsTo (fun t => (p.1, t)) (Icc a b) D :=
    fun t ht => hsub (vertical_mem_regionIIUVRect hp ht)
  have hpair : ContinuousOn (fun t : ℝ => (p.1, t)) (Icc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hrsmall : ∀ t ∈ Icc a b, |r (p.1, t)| ≤ (1 / 2 + Cr) * |p.1| := by
    intro t ht
    have hh := hr _ (vertical_mem_regionIIUVRect hp ht)
    have hpw : |p.1| ^ (c ^ 2 + 2) ≤ |p.1| := by
      calc
        _ ≤ |p.1| ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hX hX1 (by nlinarith [sq_nonneg c])
        _ = _ := Real.rpow_one _
    have he : |r (p.1, t)| ≤ |r (p.1, t) + p.1 / 2| + |p.1 / 2| := by
      calc
        _ = |(r (p.1, t) + p.1 / 2) - p.1 / 2| := by congr 1; ring
        _ ≤ _ := by simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (r (p.1, t) + p.1 / 2) 0 (p.1 / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at he
    nlinarith only [he, hh, mul_le_mul_of_nonneg_left hpw hCr]
  have hΩabs : ∀ t ∈ Icc a b, |Ω2 (p.1, t)| ≤ G * |p.1| ^ (c ^ 2) * |t| ^ (-c ^ 2) := by
    intro t ht
    rw [abs_of_pos (hsol.2.2.2.2.2.1 _ (hmap ht))]
    exact hΩ _ (vertical_mem_regionIIUVRect hp ht)
  have hInt := lapse_radius_slice_integral_bound (sq_nonneg c) hc1 hK hG
    (show 0 ≤ 1 / 2 + Cr by linarith) hX hX1 hab hb ha
    (hsol.2.2.1.continuousOn.comp hpair hmap)
    (hsol.2.2.2.1.continuousOn.comp hpair hmap) hΩabs hrsmall
  simp only [Function.comp_def, a, b] at hInt
  refine ⟨hInt, ?_⟩
  have hId := (preliminaryBoundsII_slice_identities hc hΛ hcorner D hsub Ω2 r φ hsol hp).2
  have hdiff : |partialU D r p - partialU D r (p.1, a)| ≤
      |Λ| / 2 * (G * (1 / 2 + Cr) * (Riid288.curveK c Λ) ^ (1 - c ^ 2) / (1 - c ^ 2)) * |p.1| ^ 2 := by
    rw [hId, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hh := mul_le_mul_of_nonneg_left hInt (show 0 ≤ |Λ| / 2 by positivity)
    simpa only [mul_assoc] using hh
  have htri := abs_add_le (partialU D r p - partialU D r (p.1, a))
    (partialU D r (p.1, a) + 1 / 2)
  have he : (partialU D r p - partialU D r (p.1, a)) +
      (partialU D r (p.1, a) + 1 / 2) = partialU D r p + 1 / 2 := by ring
  rw [he] at htri
  nlinarith only [htri, hdiff, hC]

private theorem firstStrip_slice {c Λ eps uIn : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hd0 : cEps c eps ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ firstStrip c Λ uIn eps) :
    let d := cEps c eps
    let E := regionIIBootXi d Λ uIn p.1 p.2
    p ∈ regionII d Λ uIn ∧ p ∈ E ∧ E ⊆ firstStrip c Λ uIn eps := by
  intro d E
  let S := firstStrip c Λ uIn eps
  have ht := uEps_neg he
  have hvT : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps _ hΛ hd0 ht
  have hCurve (t : ℝ) : vCurveEps c Λ eps t =
      -(4^zC d * |Λ|^(1/d^2) * |t|^(1+alphaC d/d^2)) := by
    rw [congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) t]
    rfl
  have hreg (q : ℝ × ℝ) (hq : q ∈ S) : q ∈ regionII d Λ uIn :=
    ⟨hq.1.1,hq.1.2.1.trans_lt ht,(hCurve q.1) ▸ hq.1.2.2.1,hq.2.trans_lt hvT⟩
  have hpR := hreg p hp
  have hvc (t : ℝ) : vCurve d Λ t = vCurveEps c Λ eps t :=
    (congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) t).symm
  have hpCurve : vCurve d Λ p.1 ≤ p.2 := (hvc p.1) ▸ hp.1.2.2.1
  have hpU := (xi_vCurve_le_iff_le_uCurve hd0 hΛ hpR.2.1 hpR.2.2.2).mp hpCurve
  have hUT : uCurve d Λ p.2 ≤ uEps eps := by
    by_contra! h
    have htV : vCurve d Λ (uEps eps) ≤ p.2 :=
      (xi_vCurve_le_iff_le_uCurve hd0 hΛ ht hpR.2.2.2).mpr h.le
    have heq : vCurve d Λ (uEps eps) = p.2 := htV.antisymm (by rw [hvc]; exact hp.2)
    rw [← heq, Riid288.uCurve_vCurve (sq_pos_of_ne_zero hd0) hΛ ht] at h
    exact (lt_irrefl _ h)
  have hES : E ⊆ S := by
    intro q hq
    have hqCurve : vCurve d Λ q.1 ≤ q.2 := by
      rw [hvc q.1, hCurve q.1]
      exact hq.1.2.2.1
    exact ⟨⟨hq.1.1,hq.2.2.1.trans hUT,(hvc q.1) ▸ hqCurve,hq.1.2.2.2.le⟩,hq.2.2.2.trans hp.2⟩
  exact ⟨hpR,⟨hpR,le_rfl,hpU,le_rfl⟩,hES⟩

/-- RR-64-B1, L.1548–1559. The preliminary radius and incoming
radius-derivative bounds are local to each backward-past test set.
Only the closed matching-curve radius rows are read, and all PDE
derivatives are taken on the same ambient development. -/
theorem rr64b1_testPastRadiusRows {n : ℕ} (hn : 4 ≤ n) {c Λ A H G : ℝ}
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) (hΛ : Λ < 0)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hG : 0 ≤ G) :
    ∃ C > 0, ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ eps ∈ Ioc (0 : ℝ) (1/16), ∀ X : ℝ,
      let d := cEps c eps
      let S := firstStrip c Λ uIn eps
      3/4 ≤ d^2 →
      ∀ (D Gpast : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsBPast (kM uIn (uEps eps) X) Gpast → S ⊆ kM uIn (uEps eps) X →
      Gpast ⊆ D → IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ u ∈ Icc uIn (uEps eps),
        |r (u,vCurve d Λ u)-(vCurve d Λ u-u)/2| ≤ A*|u|^3 ∧
        |partialU D r (u,vCurve d Λ u)+1/2| ≤ A*|u|^2) →
      (∀ p ∈ S ∩ Gpast, |partialV D r p| ≤ H*(1+|p.1|^(d^2+2)*|p.2|^(-d^2))) →
      (∀ p ∈ S ∩ Gpast, Ω p ≤ G*|p.1|^(d^2)*|p.2|^(-d^2)) →
      ∀ p ∈ S ∩ Gpast, |r p-|p.1|/2| ≤ C*|p.1|^(d^2+2) ∧
        |partialU D r p+1/2| ≤ C*|p.1|^2 := by
  obtain ⟨_,_,Kmax,hKmax,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let Q := (1+Kmax)*(2*(n:ℝ))
  let R := A+Kmax/2+H*(Kmax+Q)
  let C := 1+R+A+|Λ|/2*(G*(1/2+R)*Q)
  have hR : 0 ≤ R := by dsimp [R,Q]; positivity
  refine ⟨C,by dsimp [C,Q]; positivity,?_⟩
  intro uIn hu eps he X d S hd D Gpast Ω r φ hPast hSP hSub hSol hData hrv hΩ p hp
  have hd0 : d ≠ 0 := by intro hz; norm_num [hz] at hd
  have hdle : d^2 ≤ c^2 := by
    have habs : |d| ≤ |c| := by
      change |(1-eps)*c| ≤ |c|
      rw [abs_mul,abs_of_nonneg (by linarith only [he.2] : 0 ≤ 1-eps)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [he.1])
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg d) (abs_nonneg c)).mpr habs
  have hc1 : c^2 < 1 := by
    rw [hc]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hd1 := hdle.trans_lt hc1
  have hdSub : (2*(n:ℝ))⁻¹ ≤ 1-d^2 := by
    calc
      _ = 1-c^2 := by rw [hc]; field_simp; ring
      _ ≤ _ := by linarith only [hdle]
  have hInv : (1-d^2)⁻¹ ≤ 2*(n:ℝ) := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (show 0 < 2*(n:ℝ) by positivity)) hdSub
  let K := Riid288.curveK d Λ
  have hK : 0 < K := Riid288.curveK_pos d hΛ
  have hKmax' : K ≤ Kmax := (HK c eps hc he.1.le he.2).2
  have hKPower : K^(1-d^2) ≤ 1+Kmax := by
    by_cases h : K ≤ 1
    · exact (Real.rpow_le_one hK.le h (sub_nonneg.mpr hd1.le)).trans (by linarith only [hKmax])
    · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h)
        (show 1-d^2 ≤ 1 by linarith only [sq_nonneg d])
      rw [Real.rpow_one] at hh
      exact hh.trans (by linarith only [hKmax'])
  have hRate : K^(1-d^2)/(1-d^2) ≤ Q := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hKPower hInv (by positivity) (by positivity)
  let E := regionIIBootXi d Λ uIn p.1 p.2
  obtain ⟨hpReg,hpE,hES⟩ := firstStrip_slice hΛ he.1 hd0 hp.1
  have hRect (q : ℝ × ℝ) (hq : q ∈ Rii283.regionIIUVRect d Λ uIn p.1 p.2) : q ∈ E := by
    rwa [Rii283.regionIIUVRect_eq_sourceSet] at hq
  have hpRect : p ∈ Rii283.regionIIUVRect d Λ uIn p.1 p.2 := by
    rw [Rii283.regionIIUVRect_eq_sourceSet]
    exact hpE
  have hToTest (q : ℝ × ℝ) (hq : q ∈ E) : q ∈ S ∩ Gpast :=
    ⟨hES hq,hPast.2 p hp.2 q (hSP (hES hq)) ⟨hq.2.1,hq.2.2.2⟩⟩
  have hCurveTime (q : ℝ × ℝ) (hq : q ∈ E) : q.1 ∈ Icc uIn (uEps eps) :=
    ⟨(hES hq).1.1,(hES hq).1.2.1⟩
  have hToD : Rii283.regionIIUVRect d Λ uIn p.1 p.2 ⊆ D :=
    fun q hq => hSub (hToTest q (hRect q hq)).2
  have hAbs (q : ℝ × ℝ) (hq : q ∈ E) : |q.1| ≤ 1 := by
    rw [abs_of_neg hq.1.2.1]
    linarith only [hu.1,hq.1.1]
  have hCR : A+K/2+H*(K+K^(1-d^2)/(1-d^2)) ≤ R := by
    dsimp only [R]
    nlinarith only [hKmax',mul_le_mul_of_nonneg_left (add_le_add hKmax' hRate) hH]
  have hRadius (q : ℝ × ℝ) (hq : q ∈ Rii283.regionIIUVRect d Λ uIn p.1 p.2) :
      |r q+q.1/2| ≤ R*|q.1|^(d^2+2) :=
    (radius_of_curve_value hΛ hd0 hd1 hpReg hA hH D hToD Ω r φ
      hSol (fun z hz => hrv z (hToTest z (hRect z hz))) hq (hAbs q (hRect q hq))
      (hData q.1 (hCurveTime q (hRect q hq))).1).trans
      (mul_le_mul_of_nonneg_right hCR (by positivity))
  have hIncoming := (incoming_radius_of_curve_value hΛ hd0 hd1 hpReg
    hA hG hR D hToD Ω r φ hSol (fun z hz => hΩ z (hToTest z (hRect z hz)))
    hRadius hpRect (hAbs p hpE) (hData p.1 (hCurveTime p hpE)).2).2
  have hRle : R ≤ C := by
    dsimp only [C]
    have h : 0 ≤ |Λ|/2*(G*(1/2+R)*Q) := by dsimp only [Q]; positivity
    linarith only [hA,h]
  have hIncLe : A+|Λ|/2*(G*(1/2+R)*K^(1-d^2)/(1-d^2)) ≤ C := by
    have h : G*(1/2+R)*K^(1-d^2)/(1-d^2) ≤ G*(1/2+R)*Q := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hRate (by positivity)
    dsimp only [C]
    linarith only [hR,mul_le_mul_of_nonneg_left h (show 0 ≤ |Λ|/2 by positivity)]
  have hrp := (hRadius p hpRect).trans
    (mul_le_mul_of_nonneg_right hRle (Real.rpow_nonneg (abs_nonneg p.1) (d^2+2)))
  refine ⟨?_,hIncoming.trans (mul_le_mul_of_nonneg_right hIncLe (sq_nonneg |p.1|))⟩
  simpa only [abs_of_neg hpReg.2.1,neg_div,sub_neg_eq_add] using hrp

/-- RR-64-B1, L.1548–1559 and GT-CONT §2.9 BS3. The weak A3/A4
sublevels give preliminary positive slope, radius and lapse bounds
on each covered backward-past test. The matching radius constant
is fixed before the cone cutoff. -/
theorem rr64b1_testPastGeometry (n : ℕ) (c Λ A : ℝ) (hn : 4 ≤ n)
    (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ))) (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, ∃ M > 0, ∃ G > 0, ∃ L > 0,
    ∀ eps ∈ Ioc (0:ℝ) (1/16), ∀ uIn ∈ Ico (-U) 0, ∀ X : ℝ, ∀ (D Gpast : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      let d := cEps c eps
      let a := d^2
      let S := firstStrip c Λ uIn eps
      let γ := Model2.renormLapse D Ω r
      IsBPast (kM uIn (uEps eps) X) Gpast → S ⊆ kM uIn (uEps eps) X →
      Gpast ⊆ D → IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ u ∈ Icc uIn (uEps eps),
        |r (u,vCurve d Λ u)-(vCurve d Λ u-u)/2| ≤ A*|u|^3 ∧
        |partialU D r (u,vCurve d Λ u)+1/2| ≤ A*|u|^2) →
      (∀ p ∈ S ∩ Gpast,
        |γ p-gammaA d Λ p| ≤ |p.1|^((2-alphaC d)/2)*
          (|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
        |partialV D r p-dvRA d Λ p| ≤ |p.1|^((2-alphaC d)/2)*
          (1+|p.1|^(a+2)*|p.2|^(-a))) →
      ∀ p ∈ S ∩ Gpast,
        (0 < partialV D r p ∧ |r p-|p.1|/2| ≤ M*|p.1|^(a+2) ∧
          γ p ≤ M*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
          Ω p ≤ G*|p.1|^a*|p.2|^(-a)) ∧
        |p.1|/4 ≤ r p ∧ r p ≤ |p.1| ∧ |partialU D r p+1/2| ≤ L*|p.1|^2 ∧
        (p.2-p.1)/4 ≤ r p ∧ Ω p ≤ G*|uIn|^a*|vCurveEps c Λ eps (uEps eps)|^(-a) := by
  obtain ⟨Uc,hUc,gl,hgl,gh,hgh,dl,hdl,dh,hdh,HC⟩ :=
    rr64b1_uniformWeakCoefficients hn hΛ
  let G := gh*dh
  have hG : 0 < G := mul_pos hgh hdh
  obtain ⟨L,hL,HR⟩ := rr64b1_testPastRadiusRows hn hc hΛ hA.le hdh.le hG.le
  let U := min Uc (min 1 (1/(4*L)))
  let M := max L gh
  refine ⟨U,lt_min hUc (lt_min one_pos (by positivity)),
    M,hL.trans_le (le_max_left _ _),G,hG,L,hL,?_⟩
  intro eps he uIn hu X D Gpast Ω r φ d a S γ hPast hSP hSub hSol hData hBoot
  have huC : uIn ∈ Ico (-Uc) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have hUL : U ≤ 1/(4*L) := (min_le_right _ _).trans (min_le_right _ _)
  have hU₁ : U ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hu₁ : uIn ∈ Ico (-1:ℝ) 0 := ⟨(neg_le_neg hU₁).trans hu.1,hu.2⟩
  obtain ⟨hc₀,hc₁⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have ha : (3/4:ℝ) ≤ a := (Rrx294.rrP_parameterShifts hc₀ hc₁ he.1.le he.2).2.2.2.1.le
  have hd₀ : 0 < d^2 := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  have hdn := sq_pos_iff.mp hd₀
  have ht := uEps_neg he.1
  have hCap : vCurveEps c Λ eps (uEps eps) < 0 :=
    vCurveEps_neg c Λ eps _ hΛ hdn ht
  have hRegion (q : ℝ × ℝ) (hq : q ∈ S) : q ∈ regionII d Λ uIn :=
    Eps290.regionIIEps_mem_regionII ht hq.1 (hq.2.trans_lt hCap)
  have hSize {u : ℝ} (h : u ∈ Ico uIn 0) : |u| ≤ U := by
    rw [abs_of_neg h.2]
    exact neg_le.mp (hu.1.trans h.1)
  have hCoef (p : ℝ × ℝ) (hp : p ∈ S ∩ Gpast) :=
    HC hc ⟨he.1.le,he.2⟩ huC p (hRegion p hp.1) (Ω p) (partialV D r p)
      (hBoot p hp).1 (hBoot p hp).2
  have hSlope (p : ℝ × ℝ) (hp : p ∈ S ∩ Gpast) : 0 < partialV D r p :=
    (mul_pos hdl (show 0 < 1+|p.1|^(d^2+2)*|p.2|^(-d^2) by positivity)).trans_le
      (hCoef p hp).2.1.1
  have hRad := HR uIn hu₁ eps he X ha D Gpast Ω r φ hPast hSP hSub hSol hData
    (fun p hp => by rw [abs_of_pos (hSlope p hp)]; exact (hCoef p hp).2.1.2)
    (fun p hp => by simpa only [G,mul_assoc] using (hCoef p hp).2.2.2)
  intro p hp
  have hreg := hRegion p hp.1
  have hp₀ := abs_pos.mpr hreg.2.1.ne
  have hpU := hSize ⟨hreg.1,hreg.2.1⟩
  have hPow := Real.rpow_le_rpow_of_exponent_ge hp₀ (hpU.trans hU₁)
    (show 1 ≤ a+1 by linarith)
  rw [Real.rpow_one] at hPow
  have hSmall : L*|p.1|^(a+1) ≤ 1/4 := calc
    _ ≤ L*(1/(4*L)) := mul_le_mul_of_nonneg_left ((hPow.trans hpU).trans hUL) hL.le
    _ = _ := by field_simp
  have hErr := (hRad p hp).1
  have hQuarter : |r p-|p.1|/2| ≤ |p.1|/4 := calc
    _ ≤ L*|p.1|^(a+2) := hErr
    _ = (L*|p.1|^(a+1))*|p.1| := by
      rw [show a+2 = (a+1)+1 by ring,Real.rpow_add_one hp₀.ne',mul_assoc]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hSmall hp₀.le]
  have hULe : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hreg.2.1,abs_of_neg hu.2]
    exact neg_le_neg hreg.1
  have hVLe : |vCurveEps c Λ eps (uEps eps)| ≤ |p.2| := by
    rw [abs_of_neg hCap,abs_of_neg hreg.2.2.2]
    exact neg_le_neg hp.1.2
  have hLapseBound : Ω p ≤ G*|uIn|^a*|vCurveEps c Λ eps (uEps eps)|^(-a) := by
    have huPow := Real.rpow_le_rpow (abs_nonneg p.1) hULe (sq_nonneg d)
    have hvPow := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hCap.ne) hVLe
      (neg_nonpos.mpr (sq_nonneg d))
    calc
      Ω p ≤ G*|p.1|^a*|p.2|^(-a) := by
        simpa only [G,mul_assoc] using (hCoef p hp).2.2.2
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left huPow hG.le) hvPow (by positivity)
        (by positivity)
  refine ⟨⟨hSlope p hp,hErr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    (hCoef p hp).1.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
    by simpa only [G,mul_assoc] using (hCoef p hp).2.2.2⟩,
    by linarith only [(abs_le.mp hQuarter).1],
    by linarith only [(abs_le.mp hQuarter).2,hp₀],(hRad p hp).2,?_,hLapseBound⟩
  rw [abs_of_neg hreg.2.1] at hQuarter
  linarith only [(abs_le.mp hQuarter).1,hreg.2.2.2]

private theorem outgoing_relative_on_closed_curve {c Λ uIn uTilde vTilde A Cr Cg : ℝ}
    (hc : c ≠ 0) (hc0 : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hA : 0 ≤ A) (hCr : 0 ≤ Cr) (hCg : 0 ≤ Cg)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn)
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsub : regionIIBootXi c Λ uIn uTilde vTilde ⊆ D)
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hpos : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde, 0 < partialV D r p)
    (hrad : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
      |r p + p.1 / 2| ≤ Cr * |p.1| ^ (c ^ 2 + 2))
    (hgam : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
      ∃ e : ℝ, |e| ≤ Cg * |p.1| ^ (2 - alphaC c) ∧
        Model2.renormLapse D Ω2 r p =
          ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) +
            |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ * (1 + e))
    {p : ℝ × ℝ} (hp : p ∈ regionIIBootXi c Λ uIn uTilde vTilde)
    (hData : |partialV D r (uCurve c Λ p.2,p.2)-1/2| ≤
      A*|uCurve c Λ p.2|^(2-alphaC c))
    (hX1 : |p.1| ≤ 1) (hAsmall : A * |p.1| ^ (2 - alphaC c) ≤ 1 / 4)
    (hsmall : (4 * (A + 1 / (2 * (c ^ 2 + 2))) +
      2 * (c ^ 2 + 2) * (Cg * (1 / 2 + Cr) + Cr) / (2 - alphaC c)) *
      |p.1| ^ (2 - alphaC c) ≤ 1) :
    ∃ e : ℝ,
      |e| ≤ (2 * (4 * (A + 1 / (2 * (c ^ 2 + 2))) +
        2 * (c ^ 2 + 2) * (Cg * (1 / 2 + Cr) + Cr) / (2 - alphaC c))) *
        |p.1| ^ (2 - alphaC c) ∧
      partialV D r p = dvRA c Λ p * (1 + e) := by
  let E := regionIIBootXi c Λ uIn uTilde vTilde
  let R := regionII c Λ uIn
  let s := uCurve c Λ p.2
  let β := 2 - alphaC c
  let γ := Model2.renormLapse D Ω2 r
  let g : ℝ × ℝ → ℝ := fun z =>
    ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |z.2| ^ (c ^ 2) * |z.1| ^ (-c ^ 2) +
      |Λ| / (4 * (c ^ 2 + 2)) * |z.1| ^ 2)⁻¹
  let G := 4 * (c ^ 2 + 2) / |Λ|
  let B := 2 * (c ^ 2 + 2) * (Cg * (1 / 2 + Cr) + Cr)
  let A₀ := 4 * (A + 1 / (2 * (c ^ 2 + 2)))
  have hβ : 0 < β := sub_pos.mpr (RiiX2.regionAlpha_lt_two (sq_pos_of_ne_zero hc) hc1)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hG : 0 < G := by dsimp [G]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hs : s < 0 := xi_uCurve_neg_of_neg hc hΛ hp.1.2.2.2
  have has : p.1 ≤ s :=
    (xi_vCurve_le_iff_le_uCurve hc hΛ hp.1.2.1 hp.1.2.2.2).1 hp.1.2.2.1
  have hmapE : MapsTo (fun t => (t, p.2)) (Icc p.1 s) E := fun t ht =>
    A3g306.mem_regionIIBootXi_slice hc hΛ hTilde hp ⟨hp.2.1.trans ht.1, ht.2⟩
  have hmapD : MapsTo (fun t => (t, p.2)) (Icc p.1 s) D := fun _ ht => hsub (hmapE ht)
  have hmapR : MapsTo (fun t => (t, p.2)) (Icc p.1 s) R := fun _ ht => (hmapE ht).1
  have hvc : vCurve c Λ s = p.2 := Riid288.vCurve_uCurve (sq_pos_of_ne_zero hc) hΛ hp.1.2.2.2
  have hspow : |s| ^ β ≤ |p.1| ^ β := by
    apply Real.rpow_le_rpow (abs_nonneg s) _ hβ.le
    rw [abs_of_neg hs, abs_of_neg hp.1.2.1]
    linarith
  have hClo : 1 / 4 ≤ partialV D r (s, p.2) := by
    have H := (abs_le.mp hData).1
    have H' := mul_le_mul_of_nonneg_left hspow hA
    change A * |s| ^ β ≤ A * |p.1| ^ β at H'
    linarith
  have hdaC : dvRA c Λ (s, p.2) = 1 / 2 + 1 / (2 * (c ^ 2 + 2)) * |s| ^ β := by
    rw [← hvc]
    exact Rii295.dvRA_on_curveC hc hΛ.ne hs
  have hdaClo : 1 / 4 ≤ dvRA c Λ (s, p.2) := by
    rw [hdaC]
    have H : 0 ≤ 1 / (2 * (c ^ 2 + 2)) * |s| ^ β := by positivity
    linarith
  have hCdiff : |partialV D r (s, p.2) - dvRA c Λ (s, p.2)| ≤
      (A + 1 / (2 * (c ^ 2 + 2))) * |s| ^ β := by
    calc
      _ = |(partialV D r (s, p.2) - 1 / 2) - (dvRA c Λ (s, p.2) - 1 / 2)| := by congr 1; ring
      _ ≤ |partialV D r (s, p.2) - 1 / 2| + |dvRA c Λ (s, p.2) - 1 / 2| := abs_sub ..
      _ ≤ A * |s| ^ β + (1 / (2 * (c ^ 2 + 2))) * |s| ^ β := by
        rw [hdaC, add_sub_cancel_left,
          abs_of_nonneg (show 0 ≤ 1 / (2 * (c ^ 2 + 2)) * |s| ^ β by positivity)]
        exact add_le_add hData le_rfl
      _ = _ := by ring
  have hboundary : |Real.log (partialV D r (s, p.2) / dvRA c Λ (s, p.2))| ≤ A₀ * |s| ^ β := by
    have H := (abs_log_ratio_le (by norm_num : (0 : ℝ) < 1 / 4) hClo hdaClo).trans
      (mul_le_mul_of_nonneg_left hCdiff (by norm_num : (0 : ℝ) ≤ (1 / 4)⁻¹))
    norm_num only [one_div, inv_inv] at H
    simpa only [A₀, mul_assoc, one_div] using H
  have hr3 : ContDiffOn ℝ 3 r D := hSol.2.2.2.1
  have hv1 : ContDiffOn ℝ 1 (partialV D r) D :=
    contDiffOn_partialV (hr3.of_le (by norm_num)) hSol.2.1
  have hpair : ContinuousOn (fun t : ℝ => (t, p.2)) (Icc p.1 s) :=
    continuous_id.prodMk continuous_const |>.continuousOn
  have hvC := hv1.continuousOn.comp hpair hmapD
  have hrC := hr3.continuousOn.comp hpair hmapD
  have hΩC := hSol.2.2.1.continuousOn.comp hpair hmapD
  have hγC : ContinuousOn (fun t => γ (t, p.2)) (Icc p.1 s) :=
    hΩC.div hvC (fun t ht => (hpos _ (hmapE ht)).ne')
  have hda : ContDiffOn ℝ 1 (dvRA c Λ) R := Rii283.dvRA_contDiffOn
  have hdaCont := hda.continuousOn.comp hpair hmapR
  have hfCont : ContinuousOn (fun t => Real.log (partialV D r (t, p.2) / dvRA c Λ (t, p.2)))
      (Icc p.1 s) :=
    (hvC.div hdaCont (fun _ _ => Phias301.dvRA_pos.ne')).log
      (fun t ht => (div_pos (hpos _ (hmapE ht)) Phias301.dvRA_pos).ne')
  have hdenpos : ∀ t ∈ Icc p.1 s,
      0 < (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |t| ^ (-c ^ 2) +
        |Λ| / (4 * (c ^ 2 + 2)) * |t| ^ 2 := by
    intro t ht
    have ht0 : t < 0 := ht.2.trans_lt hs
    have hv0 : 0 < |p.2| := abs_pos.mpr hp.1.2.2.2.ne
    have hx0 : 0 < |t| := abs_pos.mpr ht0.ne
    positivity
  have hgC : ContinuousOn (fun t => g (t, p.2)) (Icc p.1 s) := by
    have hcP : ContinuousOn (fun t : ℝ => |t| ^ (-c ^ 2)) (Icc p.1 s) :=
      continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl (abs_ne_zero.mpr (ht.2.trans_lt hs).ne))
    exact ((continuousOn_const.mul hcP).add (continuousOn_const.mul (continuous_abs.pow 2).continuousOn)).inv₀
      (fun t ht => (hdenpos t ht).ne')
  let d : ℝ → ℝ := fun t => Λ / 2 * (γ (t, p.2) * r (t, p.2) - g (t, p.2) * (-t / 2))
  have hdC : ContinuousOn d (Icc p.1 s) :=
    continuousOn_const.mul ((hγC.mul hrC).sub (hgC.mul (continuous_id.neg.div_const 2).continuousOn))
  have hd : ∀ t ∈ Icc p.1 s,
      HasDerivWithinAt (fun t => Real.log (partialV D r (t, p.2) / dvRA c Λ (t, p.2)))
        (d t) (Icc p.1 s) t := by
    intro t ht
    have htD := hmapD ht
    have hdv := (hv1.differentiableOn one_ne_zero _ htD).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id t (Icc p.1 s)).prodMk (hasDerivWithinAt_const t (Icc p.1 s) p.2)) hmapD
    have hdv' : HasDerivWithinAt (fun t => partialV D r (t, p.2))
        (partialU D (partialV D r) (t, p.2)) (Icc p.1 s) t := hdv
    have hlogv := hdv'.log (hpos _ (hmapE ht)).ne'
    have heq : partialU D (partialV D r) (t, p.2) / partialV D r (t, p.2) =
        Λ / 2 * γ (t, p.2) * r (t, p.2) := by
      have hw := (hSol.2.2.2.2.2.2 _ htD).2.1
      dsimp [γ, Model2.renormLapse]
      field_simp [(hpos _ (hmapE ht)).ne']
      nlinarith only [hw]
    rw [heq] at hlogv
    have hloga : DifferentiableOn ℝ (fun z => Real.log (dvRA c Λ z)) R :=
      (hda.log (fun _ _ => Phias301.dvRA_pos.ne')).differentiableOn one_ne_zero
    have hdaD := (hloga _ (hmapR ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id t (Icc p.1 s)).prodMk (hasDerivWithinAt_const t (Icc p.1 s) p.2)) hmapR
    have hdaD' : HasDerivWithinAt (fun t => Real.log (dvRA c Λ (t, p.2)))
        (partialU R (fun z => Real.log (dvRA c Λ z)) (t, p.2)) (Icc p.1 s) t := hdaD
    rw [approximate_outgoing_log_derivative hc hΛ (hmapR ht)] at hdaD'
    convert (hlogv.sub hdaD').congr
      (fun z hz => Real.log_div (hpos _ (hmapE hz)).ne' Phias301.dvRA_pos.ne')
      (Real.log_div (hpos _ (hmapE ht)).ne' Phias301.dvRA_pos.ne') using 1
    dsimp [d, g]
    ring
  have hb : ∀ t ∈ Icc p.1 s, |d t| ≤ B * |t| ^ (β - 1) := by
    intro t ht
    have htE := hmapE ht
    have ht0 : t < 0 := ht.2.trans_lt hs
    have hx : 0 < |t| := abs_pos.mpr ht0.ne
    have hx1 : |t| ≤ 1 := by rw [abs_of_neg ht0]; rw [abs_of_neg hp.1.2.1] at hX1; linarith [ht.1]
    obtain ⟨e, he, hγe⟩ := hgam _ htE
    have hg0 : 0 ≤ g (t, p.2) := (inv_pos.mpr (hdenpos t ht)).le
    have hgG : g (t, p.2) ≤ G * |t| ^ (-2 : ℝ) := by
      have hx2 : 0 < |Λ| / (4 * (c ^ 2 + 2)) * |t| ^ 2 := by positivity
      have hle : |Λ| / (4 * (c ^ 2 + 2)) * |t| ^ 2 ≤
          (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |t| ^ (-c ^ 2) +
          |Λ| / (4 * (c ^ 2 + 2)) * |t| ^ 2 := le_add_of_nonneg_left (by positivity)
      have H := inv_anti₀ hx2 hle
      apply H.trans_eq
      rw [mul_inv_rev, inv_div, Real.rpow_neg (abs_nonneg t), Real.rpow_two]
      dsimp [G]
      ring
    have hβq : β ≤ c ^ 2 + 1 := by dsimp [β, alphaC]; nlinarith [sq_nonneg (c ^ 2)]
    have H := radius_lapse_product_error hx hx1 (sq_nonneg c) hβq hCr hCg hG.le hg0 hgG
      (by simpa only [abs_of_neg ht0, neg_div, sub_neg_eq_add] using hrad _ htE) he hγe
    dsimp [d]
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ |Λ| / 2 by positivity)
    convert H' using 1
    all_goals dsimp [B, G]
    all_goals rw [abs_of_neg ht0]
    all_goals field_simp
    all_goals ring
  exact (relative_error_of_log_derivative has hs hβ hB hA₀
    (fun t ht => hpos _ (hmapE ht)) (fun _ _ => Phias301.dvRA_pos)
    hfCont hdC hd hb hboundary hsmall).2

/-- RR-64-B1, L.1610–1618. On the covered test past, the relative
lapse improvement yields the relative outgoing slope control and
the factor-one-half A4 bound. Its transport uses the actual slope
at the closed matching endpoint of the horizontal segment. -/
theorem rr64b1_testPastRadiusImprovement {c Λ A Cr Cg : ℝ}
    (hc : c^2 < 1) (hΛ : Λ < 0) (hA : 0 ≤ A) (hCr : 0 ≤ Cr) (hCg : 0 ≤ Cg) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioc (0 : ℝ) 1, ∀ X : ℝ,
      let d := cEps c eps
      let b := 2-alphaC d
      let S := firstStrip c Λ uIn eps
      3/4 ≤ d^2 →
      ∀ (D Gpast : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsBPast (kM uIn (uEps eps) X) Gpast → S ⊆ kM uIn (uEps eps) X →
      Gpast ⊆ D → IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ u ∈ Icc uIn (uEps eps), |partialV D r (u,vCurve d Λ u)-1/2| ≤ A*|u|^b) →
      (∀ p ∈ S ∩ Gpast, 0 < partialV D r p) →
      (∀ p ∈ S ∩ Gpast, |r p+p.1/2| ≤ Cr*|p.1|^(d^2+2)) →
      (∀ p ∈ S ∩ Gpast, ∃ e : ℝ, |e| ≤ Cg*|p.1|^b ∧
        Model2.renormLapse D Ω r p = gammaA d Λ p*(1+e)) →
      ∀ p ∈ S ∩ Gpast,
        (∃ e : ℝ, |e| ≤ C*|p.1|^b ∧ partialV D r p = dvRA d Λ p*(1+e)) ∧
        |partialV D r p/dvRA d Λ p-1| ≤ (1/2)*|p.1|^(b/2) ∧
        |partialV D r p-dvRA d Λ p| ≤
          (1/2)*|p.1|^(b/2)*(1+|p.1|^(d^2+2)*|p.2|^(-d^2)) := by
  obtain ⟨Ug,hUg,G,hG,hApprox⟩ := EpsChainB.firstStrip_approximateGamma_uniform c Λ hc hΛ
  let b₀ := 2-c^2*(c^2+1)
  have hb₀ : 0 < b₀ := by
    dsimp [b₀]
    nlinarith only [mul_pos (sub_pos.mpr hc) (show 0 < c^2+2 by positivity)]
  let G' := G+Cg+G*Cg
  have hG' : 0 ≤ G' := by dsimp [G']; positivity
  let B := 4*(A+1)+6*(G'*(1/2+Cr)+Cr)/b₀
  have hB : 0 < B := by dsimp [B]; positivity
  let M := 1+|Λ|
  have hM₀ : 0 < M := by dsimp [M]; positivity
  have hM₁ : 1 ≤ M := by dsimp [M]; linarith only [abs_nonneg Λ]
  obtain ⟨Us,hUs,hAbsorb⟩ := Riia291.power_absorb (a := 0) (b := b₀/2)
    (by linarith : (0 : ℝ) < b₀/2) (show 0 < M*(2*B) by positivity)
    (by norm_num : (0 : ℝ) < 1/2)
  let U := min 1 (min Ug Us)
  refine ⟨U,lt_min one_pos (lt_min hUg hUs),2*B,by positivity,?_⟩
  intro uIn hu eps he X d b S hd D Gpast Ω r φ hPast hSP hSub hSol hData hpos hrad hgam p hp
  have hdabs : |d| ≤ |c| := by
    change |(1-eps)*c| ≤ |c|
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr he.2)]
    exact mul_le_mul_of_nonneg_right (by linarith only [he.1]) (abs_nonneg c) |>.trans_eq (one_mul _)
  have hdc : d^2 ≤ c^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg d) (abs_nonneg c)).mpr hdabs
  have hd0 : d ≠ 0 := by
    intro h
    norm_num [h] at hd
  have hb : b₀ ≤ b := by
    dsimp [b₀,b,alphaC]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hdc) (show 0 ≤ c^2+d^2+1 by positivity)]
  have hbp : 0 < b := hb₀.trans_le hb
  let E := regionIIBootXi d Λ uIn p.1 p.2
  obtain ⟨hpR,hpE,hES⟩ := firstStrip_slice hΛ he.1 hd0 hp.1
  have hToTest (q : ℝ × ℝ) (hq : q ∈ E) : q ∈ S ∩ Gpast :=
    ⟨hES hq,hPast.2 p hp.2 q (hSP (hES hq)) ⟨hq.2.1,hq.2.2.2⟩⟩
  have hUUg : U ≤ Ug := (min_le_right _ _).trans (min_le_left _ _)
  have hUUs : U ≤ Us := (min_le_right _ _).trans (min_le_right _ _)
  have hbase (q : ℝ × ℝ) (hq : q ∈ regionII d Λ uIn) : |q.1| ≤ U := by
    rw [abs_of_neg hq.2.1]
    linarith only [hq.1,hu.1]
  have hPow (q : ℝ × ℝ) (hq : q ∈ regionII d Λ uIn) : |q.1|^b ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) ((hbase q hq).trans (min_le_left _ _)) hbp.le
  have hGamma (q : ℝ × ℝ) (hq : q ∈ E) :
      ∃ e : ℝ, |e| ≤ G'*|q.1|^b ∧ Model2.renormLapse D Ω r q =
        ((4:ℝ)^(2*d^2-1/2)*|q.2|^(d^2)*|q.1|^(-d^2) +
          |Λ|/(4*(d^2+2))*|q.1|^2)⁻¹*(1+e) := by
    have huG : uIn ∈ Ico (-Ug) 0 := ⟨(neg_le_neg hUUg).trans hu.1,hu.2⟩
    obtain ⟨e₁,he₁,hm⟩ := hApprox eps ⟨he.1.le,he.2⟩ hd uIn huG q hq.1
    obtain ⟨e₂,he₂,hs⟩ := hgam q (hToTest q hq)
    refine ⟨e₁+e₂+e₁*e₂,?_,?_⟩
    · have hP := hPow q hq.1
      have he₁' : |e₁| ≤ G := he₁.trans (by nlinarith only [mul_nonneg hG.le (sub_nonneg.mpr hP)])
      calc
        _ ≤ |e₁|+|e₂|+|e₁*e₂| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ ≤ G*|q.1|^b+Cg*|q.1|^b+G*(Cg*|q.1|^b) := by
          rw [abs_mul]
          exact add_le_add (add_le_add he₁ he₂) (mul_le_mul he₁' he₂ (abs_nonneg _) hG.le)
        _ = _ := by dsimp [G']; ring
    · rw [hs,hm]
      ring
  let Bp := 4*(A+1/(2*(d^2+2)))+2*(d^2+2)*(G'*(1/2+Cr)+Cr)/b
  have hBp : Bp ≤ B := by
    have haux : 1/(2*(d^2+2)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [sq_nonneg d])
    have hcoef : 2*(d^2+2) ≤ 6 := by linarith only [hdc,hc]
    dsimp [Bp,B]
    apply add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right haux A) (by norm_num))
    have hM : 0 ≤ G'*(1/2+Cr)+Cr := by positivity
    calc
      _ ≤ 6*(G'*(1/2+Cr)+Cr)/b :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hM) hbp.le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hM) hb₀ hb
  have hx : 0 < |p.1| := abs_pos.mpr hpR.2.1.ne
  have hxU := hbase p hpR
  have hx1 := hxU.trans (min_le_left _ _)
  have hsmallM : (M*(2*B))*|p.1|^(b/2) ≤ 1/2 := by
    have hP := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show b₀/2 ≤ b/2 by linarith)
    exact (mul_le_mul_of_nonneg_left hP (by positivity)).trans
      (by simpa using hAbsorb |p.1| hx (hxU.trans hUUs))
  have hsmall : 2*B*|p.1|^(b/2) ≤ 1/2 := calc
    _ = 1*(2*B*|p.1|^(b/2)) := by ring
    _ ≤ M*(2*B*|p.1|^(b/2)) := mul_le_mul_of_nonneg_right hM₁ (by positivity)
    _ = (M*(2*B))*|p.1|^(b/2) := by ring
    _ ≤ 1/2 := hsmallM
  have hfull : B*|p.1|^b ≤ 1/4 := by
    have hP := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show b/2 ≤ b by linarith)
    have hh := (mul_le_mul_of_nonneg_left hP (show 0 ≤ 2*B by positivity)).trans hsmall
    linarith only [hh]
  have hA' : A ≤ B := by
    dsimp only [B]
    have hh : 0 ≤ 6*(G'*(1/2+Cr)+Cr)/b₀ := by positivity
    linarith only [hh,hA]
  have hAcut : A*|p.1|^b ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right hA' (by positivity)).trans hfull
  have hBcut : Bp*|p.1|^b ≤ 1 :=
    (mul_le_mul_of_nonneg_right hBp (by positivity)).trans (hfull.trans (by norm_num))
  let s := uCurve d Λ p.2
  have hsE : (s,p.2) ∈ E :=
    A3g306.mem_regionIIBootXi_slice hd0 hΛ hpR hpE
      ⟨hpE.2.1.trans hpE.2.2.1,le_rfl⟩
  have hsTime : s ∈ Icc uIn (uEps eps) :=
    ⟨(hES hsE).1.1,(hES hsE).1.2.1⟩
  have hsData := hData s hsTime
  rw [Riid288.vCurve_uCurve (sq_pos_of_ne_zero hd0) hΛ hpR.2.2.2] at hsData
  obtain ⟨e,he',hr⟩ := outgoing_relative_on_closed_curve hd0 hd (hdc.trans_lt hc)
    hΛ hA hCr hG' hpR (fun q hq => hSub (hToTest q hq).2) hSol
    (fun q hq => hpos q (hToTest q hq)) (fun q hq => hrad q (hToTest q hq))
    hGamma hpE hsData hx1 hAcut hBcut
  have heC : |e| ≤ 2*B*|p.1|^b :=
    he'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBp (by norm_num)) (by positivity))
  have hPowEq : |p.1|^b = |p.1|^(b/2)*|p.1|^(b/2) := by
    rw [← Real.rpow_add hx,show b/2+b/2=b by ring]
  have hratio : dvRA d Λ p*(1+e)/dvRA d Λ p-1 = e := by
    field_simp [Phias301.dvRA_pos.ne']
    ring
  refine ⟨⟨e,heC,hr⟩,?_,?_⟩
  · rw [hr,hratio]
    calc
      _ ≤ 2*B*|p.1|^b := heC
      _ = (2*B*|p.1|^(b/2))*|p.1|^(b/2) := by rw [hPowEq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
  · let Q := |p.1|^(d^2+2)*|p.2|^(-d^2)
    let k := 1/2*(4:ℝ)^(-2*d^2-1/2)*(|Λ|/(d^2+2))
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hk4 : (4:ℝ)^(-2*d^2-1/2) ≤ 1 := by
      rw [← Real.rpow_zero (4:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [sq_nonneg d])
    have hkΛ : |Λ|/(d^2+2) ≤ |Λ| := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_nonneg (abs_nonneg Λ) (sq_nonneg d),abs_nonneg Λ]
    have hkM : k ≤ M := by
      have hh := mul_le_mul hk4 hkΛ (show 0 ≤ |Λ|/(d^2+2) by positivity) (by norm_num : (0:ℝ) ≤ 1)
      dsimp [k,M]
      linarith only [hh,abs_nonneg Λ]
    have hModel : dvRA d Λ p ≤ M*(1+Q) := by
      have hEq : dvRA d Λ p = 1/2+k*Q := by dsimp [dvRA,k,Q]; ring
      rw [hEq,mul_add,mul_one]
      exact add_le_add (by linarith only [hM₁]) (mul_le_mul_of_nonneg_right hkM hQ)
    have heSmall : M*|e| ≤ (1/2)*|p.1|^(b/2) := calc
      _ ≤ M*(2*B*|p.1|^b) := mul_le_mul_of_nonneg_left heC hM₀.le
      _ = ((M*(2*B))*|p.1|^(b/2))*|p.1|^(b/2) := by rw [hPowEq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmallM (by positivity)
    calc
      _ = dvRA d Λ p*|e| := by
        rw [hr,show dvRA d Λ p*(1+e)-dvRA d Λ p=dvRA d Λ p*e by ring,abs_mul,
          abs_of_pos Phias301.dvRA_pos]
      _ ≤ (M*(1+Q))*|e| := mul_le_mul_of_nonneg_right hModel (abs_nonneg _)
      _ = (M*|e|)*(1+Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right heSmall (by positivity)

end CriticalCollapse.Prio12
