module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripApproximateFromData
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData DoubleNull Elem

/-- RR-64-B1, approximate-scalar terms in the two energy identities.
The full matching data give both derivative bounds of the explicit
approximation in the actual first-strip power chart. The parameter A
is fixed before the uniform cutoffs. -/
theorem firstStrip_actualApproximateGradient_uniform
    (n c Λ A : ℝ) (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*n))
    (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, ∃ E₀ > 0, ∃ B > 0,
      ∀ eps ∈ Ioo (0:ℝ) E₀,
      let ce := cEps c eps
      let b := 1-ce^2
      let m := 1/(2*b)
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let RI := regionI ce Λ uIn
      let t := uEps eps
      let D := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
      let E := (fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)) '' D
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let θC := fun v => Real.sqrt (r (uCurve ce Λ v,v)) *
        partialV RI φ (uCurve ce Λ v,v) / partialV RI r (uCurve ce Λ v,v)
      let φC := fun u => φ (u,vCurve ce Λ u)
      let Φ := phiA ce Λ θC φC ∘ w
      IsDoubleNullSolution 2 Λ RI Ω r φ → HasCurveCData ce Λ uIn RI A Ω r φ →
      UniqueDiffOn ℝ D →
      ContDiffOn ℝ 2 Φ E ∧
      (∀ q ∈ E, |partialU E Φ q| ≤ B*|q.1|⁻¹ ∧
        |partialV E Φ q| ≤ B*(|q.1|^(-(1/2:ℝ))*|q.2|^(m-1))) := by
  obtain ⟨UT,hUT,ET,hET,_,_,HT⟩ := firstStrip_sourceTraces_uniform n Λ A hn hΛ hA
  obtain ⟨UP,hUP,EP,hEP,P,hP,HP⟩ := firstStrip_approximateInputs_of_curveData n c Λ A hn hc hΛ hA
  obtain ⟨EW,hEW,_,HW⟩ := firstStrip_perturbedIndexWindow n hn
  let U := min UT UP
  let E₀ := min ET (min EP EW)
  have hn₀ : 0 < n := by linarith only [hn]
  let B := 2*n*P
  have hB : 0 < B := by dsimp [B]; positivity
  have hPB : P ≤ B := by
    dsimp only [B]
    nlinarith only [mul_nonneg (show 0 ≤ 2*n-1 by linarith only [hn]) hP.le]
  refine ⟨U,lt_min hUT hUP,E₀,lt_min hET (lt_min hEP hEW),B,hB,?_⟩
  intro eps he ce b m uIn huIn Ω r φ RI t D E w θC φC Φ hsol hdata hD
  have heT : eps ∈ Icc (0:ℝ) ET := ⟨he.1.le,he.2.le.trans (min_le_left _ _)⟩
  have heP : eps ∈ Icc (0:ℝ) EP :=
    ⟨he.1.le,he.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have heW : eps ∈ Icc (0:ℝ) EW :=
    ⟨he.1.le,he.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨(neg_le_neg (min_le_left UT UP)).trans huIn.1,huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨(neg_le_neg (min_le_right UT UP)).trans huIn.1,huIn.2⟩
  obtain ⟨ha,ha1,_,hmn,_⟩ := HW c hc eps heW
  have hce := sq_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4) ha)
  have hb : 0 < b := sub_pos.mpr ha1
  have hm : 0 < m := one_div_pos.mpr (mul_pos (by norm_num) hb)
  have ht : t < 0 := uEps_neg he.1
  have hvD (q : ℝ × ℝ) (hq : q ∈ D) : q.2 < 0 :=
    hq.2.trans_lt (vCurveEps_neg c Λ eps t hΛ hce ht)
  let R := regionII ce Λ uIn
  have hsub : D ⊆ R := fun q hq => Eps290.regionIIEps_mem_regionII ht hq.1 (hvD q hq)
  obtain ⟨hθ,hφC,_,_⟩ := HT c hc eps heT uIn huT Ω r φ hsol hdata
  let G := phiA ce Λ θC φC
  have hG : ContDiffOn ℝ 2 G R := Duphia302.phiA_contDiffOn_two hce ha1 hΛ huIn.2 θC φC hθ hφC
  have hmaps : MapsTo w E D := by
    rintro _ ⟨q,hq,rfl⟩
    simpa only [w,negativePowerChart_inverse hb.ne' (hvD q hq),Prod.eta] using hq
  have hEneg : MapsTo Prod.snd E (Iio (0:ℝ)) := by
    rintro _ ⟨q,hq,rfl⟩
    exact (negativePowerChart_diffeomorphism hb 1).mapsTo (hvD q hq)
  have hw : ContDiffOn ℝ 2 w E := contDiffOn_fst.prodMk
    ((negativePowerChart_contDiffOn b⁻¹ 2).comp contDiffOn_snd hEneg)
  refine ⟨(hG.mono hsub).comp hw hmaps,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  let V := negativePowerChart b q.2
  have hR := hsub hq
  have hv := hvD q hq
  have hv₀ : 0 < |q.2| := abs_pos.mpr hv.ne
  have hjac : (b*(-q.2)^(b-1))⁻¹ = 2*m*|q.2|^(ce^2) := by
    have H := firstStripPower_reciprocalJacobian (v := q.2) ha1
    have hIndex : 1/(2*m) = b := firstStripPower_exponent ha1
    change 2*m*|q.2|^(ce^2) = ((1/(2*m))*|q.2|^(1/(2*m)-1))⁻¹ at H
    rw [hIndex,abs_of_neg hv] at H
    simpa only [abs_of_neg hv] using H.symm
  have hTex := (hG.differentiableOn (by norm_num)) q hR
  obtain ⟨hU,hV⟩ := negativePowerChart_partials hb hvD hD hq (hTex.mono hsub)
  change partialU E Φ (q.1,V) = partialU D G q at hU
  change partialV E Φ (q.1,V) = (b*(-q.2)^(b-1))⁻¹*partialV D G q at hV
  rw [Model2.partialU_subset hsub hD hq hTex] at hU
  rw [Model2.partialV_subset hsub hD hq hTex,hjac] at hV
  have hBounds := HP eps heP uIn huP Ω r φ hsol hdata q hR
  have hpow : |q.2|^(ce^2)*|q.2|^(-(1/2:ℝ)) = |V|^(m-1) := by
    have hvEq : |V| = |q.2|^b := by
      dsimp [V,negativePowerChart]
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hv.le) _),abs_of_neg hv]
    rw [hvEq,← Real.rpow_mul hv₀.le,← Real.rpow_add hv₀]
    congr 1
    have hIndex : b*m = 1/2 := by
      change b*(1/(2*b)) = 1/2
      field_simp [hb.ne']
    change ce^2+ -(1/2:ℝ) = b*(m-1)
    nlinarith only [hIndex,show b = 1-ce^2 from rfl]
  change |partialU E Φ (q.1,V)| ≤ B*|q.1|⁻¹ ∧
    |partialV E Φ (q.1,V)| ≤ B*(|q.1|^(-(1/2:ℝ))*|V|^(m-1))
  refine ⟨?_,?_⟩
  · rw [hU]
    exact hBounds.2.1.trans (mul_le_mul_of_nonneg_right hPB (by positivity))
  · rw [hV,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*m*|q.2|^(ce^2))]
    calc
      _ ≤ (2*m*|q.2|^(ce^2))*(P*(|q.1|^(-(1/2:ℝ))*|q.2|^(-(1/2:ℝ)))) :=
        mul_le_mul_of_nonneg_left hBounds.1 (by positivity)
      _ = (2*m*P)*(|q.1|^(-(1/2:ℝ))*|V|^(m-1)) := by rw [← hpow]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp only [B]
        gcongr

end CriticalCollapse.EpsChainB
