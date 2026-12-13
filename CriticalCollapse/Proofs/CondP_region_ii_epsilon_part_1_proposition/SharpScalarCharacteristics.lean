module

/- Characteristic scalar comparison for Proposition 6.4, adapted from CondIIF_PHI/Characteristics.lean. -/

public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarClosedQ
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarClosedP
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarFluxProjection
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarSourceWidths
public import CriticalCollapse.Proofs.MiscBGB.FirstStripSourceSlice
public import CriticalCollapse.Proofs.MiscBGB.FirstStripDomain
public import CriticalCollapse.Proofs.EpsChainB.ScalarTransport

@[expose] public section
namespace CriticalCollapse.Cond.ScalarTransport
open Set B0 Elem NCData Gt36 MeasureTheory MiscBGB

/- The outgoing and incoming characteristic estimates of II-F-CLOSE §4
   with solution data on the closed common chart. -/
theorem boundQ {n : ℕ} (hn : 4 ≤ n)
    {Lambda theta B : ℝ} (hLambda : Lambda < 0)
    (ht : 0 < theta) (ht8 : theta ≤ 1/8) (hB : 0 < B)
    :
    ∃ U E C : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < E ∧ E ≤ 1/16 ∧ 0 < C ∧
      ∀ eps uIn : ℝ, 0 < eps → eps ≤ E → uIn ∈ Ico (-U) 0 → uIn < Elem.uEps eps →
      let c := b0c n
      let a := c^2
      let alpha := a*(a+1)
      let S := firstStripCommonDomain n c Lambda eps uIn
      ∀ O r phi Oe re phie : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Lambda S O r phi →
        IsDoubleNullSolution 2 Lambda S Oe re phie →
        (∀ p ∈ S, |p.1|/4 ≤ re p ∧ re p ≤ 5*|p.1|/4) →
        (∀ p ∈ S, 0 < r p) →
        (∀ p ∈ S, |partialU S phi p| ≤ B*|p.1|^(-1:ℝ) ∧
          |partialV S phi p| ≤ B*(|p.2|^((n:ℝ)-1)*|p.1|^(-1/2:ℝ)+|p.1|^(a+1))) →
        let P := differenceV S n eps phie (fun p => (1-eps)*phi p)
        let Q := differenceU S phie (fun p => (1-eps)*phi p)
        let Ae := fun p => partialU S re p/re p
        let Bc := fun p => partialV S re p/re p
        let Ab := fun p => partialU S r p/r p
        let Bb := fun p => partialV S r p/r p
        (∀ p ∈ S,
          let ell := 1+Real.log (1/|p.1|)-Real.log |p.2|
          |Ae p*(vEpsFactor n eps p.2)⁻¹| ≤ B*|p.1|⁻¹ ∧
          |Ae p*(vEpsFactor n eps p.2)⁻¹-Ab p| ≤ B*eps*|p.1|⁻¹*ell ∧
          |Bc p-Bb p| ≤ B*eps*|p.1|⁻¹*(|p.1|^(a+2)+|p.2|^(2*n-1))*ell) →
        (∀ p ∈ S,
          let VC := fun x => B0.b0Vchart n (vCurveEps c Lambda eps x)
          let uC := uCurve (cEps c eps) Lambda (B0.b0vOfV n p.2)
          (∫ V in VC p.1..p.2, (P (p.1,V))^2)+
            (∫ u in p.1..uC, ∫ V in VC u..p.2, |u|⁻¹*(P (u,V))^2) ≤
            B*eps^2*|p.1|^(alpha+a-1-4*theta)) →
        (∀ u ∈ Icc uIn (Elem.uEps eps),
          |Q (u,b0Vchart n (vCurveEps c Lambda eps u))| ≤ B*eps*|u|^((a-1)/2-2*theta)) →
        ∀ p ∈ S, |Q p| ≤ C*eps*|p.1|^((a-1)/2-2*theta) := by
  obtain ⟨UG,EG,Z,H,_,hUG,hUG1,hUG16,hEG,hEG16,hZ,hH,_,HG⟩ := firstStrip_actual_slice_geometry hn hLambda
  let Hq := (1+H)*theta⁻¹
  let Cq := Real.sqrt 5*B+(Real.sqrt 5/2*B)*(Real.sqrt Z*Real.sqrt B)+
    (Real.sqrt 5/2*(B*B))*(Z^n*Hq+2*(Z*Hq)+Z^(2*n)*Hq)
  let C := 1+Cq
  have hCq : 0 ≤ Cq := by dsimp [Cq,Hq]; positivity
  let E := min EG (1/16)
  have hE : 0 < E := lt_min hEG (by norm_num)
  have hE16 : E ≤ 1/16 := min_le_right _ _
  refine ⟨UG,E,C,hUG,hUG1,hE,hE16,by dsimp [C]; positivity,?_⟩
  intro eps uIn he heE huIn huE c a alpha S O r phi Oe re phie hSol hSe hRange hrPos hPhi P Q Ae Bc Ab Bb
    hCoeff hEnergy hDatum
  have he16 := heE.trans hE16
  have heG := heE.trans (min_le_left _ _ : E ≤ EG)
  have he1 : eps ≤ 1 := by linarith only [he16]
  have hc := b0Par_c_sq n hn
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hClosure := (firstStripCommonDomain_geometry hn hc hLambda he he16 huE).2
  have hNeg : ∀ p ∈ S, p.2 < 0 := by
    rintro p ⟨q,hq,rfl⟩
    exact b0Vchart_neg (hq.2.2.trans_lt (vCurveEps_neg _ _ _ _ hLambda hce (Elem.uEps_neg he)))
  have hrNonzero : ∀ p ∈ S, r p ≠ 0 := fun p hp => (hrPos p hp).ne'
  have hrePositive : ∀ p ∈ S, 0 < re p := by
    rintro p ⟨q,hq,rfl⟩
    have hu := abs_pos.mpr (hq.1.2.trans_lt (Elem.uEps_neg he)).ne
    exact (div_pos hu (by norm_num)).trans_le (hRange _ ⟨q,hq,rfl⟩).1
  have hreNonzero : ∀ p ∈ S, re p ≠ 0 := fun p hp => (hrePositive p hp).ne'
  have hMuNonzero : ∀ p ∈ S, vEpsFactor n eps p.2 ≠ 0 :=
    fun p hp => (EpsChainB.vEpsFactor_pos (by omega) he.le he1 (hNeg p hp)).ne'
  rintro p ⟨⟨u,v⟩,hp,rfl⟩
  let V := B0.b0Vchart n v
  let VC := B0.b0Vchart n (vCurveEps c Lambda eps u)
  let w := |V|
  let b := |VC|
  have hpS : (u,V) ∈ S := ⟨(u,v),hp,rfl⟩
  obtain ⟨hU0,hU1,hw,hwb,hb1,_,hWidth,hLog,_⟩ := HG eps uIn u v he heG
    huIn hp.1 hp.2.1 hp.2.2
  have hv0 := hp.2.2.trans_lt (vCurveEps_neg _ _ _ _ hLambda hce (Elem.uEps_neg he))
  have hV0 : V < 0 := B0.b0Vchart_neg hv0
  have hVC0 : VC < 0 := B0.b0Vchart_neg (hp.2.1.trans_lt hv0)
  have hSegment (t : ℝ) (htI : t ∈ Icc w b) : (u,-t) ∈ S := by
    obtain ⟨_,hvI,hChart⟩ := firstStrip_reflected_point hn hp.2.1 hv0 htI
    exact ⟨(u,B0.b0vOfV n (-t)),⟨hp.1,hvI.1,hvI.2.trans hp.2.2⟩,Prod.ext rfl hChart⟩
  have hRadius (t : ℝ) (htI : t ∈ Icc w b) : |u|/4 ≤ re (u,-t) ∧ re (u,-t) ≤ 5*|u|/4 :=
    hRange _ (hSegment t htI)
  have hFlux : (∫ t in w..b, (P (u,-t))^2) ≤ B*eps^2*|u|^(alpha+a-1-4*theta) := by
    have hAt := hEnergy (u,V) hpS
    have hInv : B0.b0vOfV n V = v := (background_power_chart 2 hn).leftInvOn hv0
    rw [hInv] at hAt
    exact iifPhi_actual_reflected_flux (by omega : 1 ≤ n) hLambda he hce hp.1 hp.2.1 hp.2.2 hAt
  have hData : |Q (u,-b)| ≤ B*eps*|u|^((a-1)/2-2*theta) := by
    simpa only [b,VC,abs_of_neg hVC0,neg_neg] using hDatum u hp.1
  have hLogPower : (1+Real.log (1/|u|))+1-Real.log b ≤ Hq*|u|^(-theta) := by
    have hAbsorb := Rrx294.rrP_one_add_log_le (one_div_pos.mpr hU0) ht (by linarith only [ht8] : theta ≤ 1)
    rw [one_div,Real.inv_rpow hU0.le,← Real.rpow_neg hU0.le] at hAbsorb
    have hAbsorb' : 1+Real.log (1/|u|) ≤ theta⁻¹*|u|^(-theta) := by
      simpa only [one_div] using hAbsorb
    calc
      _ ≤ (1+H)*(1+Real.log (1/|u|)) := by linarith only [hLog]
      _ ≤ (1+H)*(theta⁻¹*|u|^(-theta)) := mul_le_mul_of_nonneg_left hAbsorb' (by positivity)
      _ = _ := by dsimp [Hq]; ring
  have hResult := iifPhi_Q_on_closed_characteristic hn hSol hSe hClosure hNeg hrNonzero hreNonzero hMuNonzero
    (b0Par_c_sq n hn) hw hwb hb1 hU0 hU1 ht.le he.le he1 hZ.le hB.le hB.le hB.le hB.le
    hWidth hLogPower hSegment hRadius hFlux hData ?_
  · have hAt : |Q (u,-w)| ≤ Cq*eps*|u|^((a-1)/2-2*theta) := hResult
    have hEq : -w = V := by dsimp [w]; rw [abs_of_neg hV0,neg_neg]
    rw [hEq] at hAt
    change |Q (u,V)| ≤ C*eps*|u|^((a-1)/2-2*theta)
    have hCC : Cq ≤ C := by dsimp [C]; linarith
    exact hAt.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC he.le) (by positivity))
  · intro t htI
    have ht0 := hw.trans_le htI.1
    have hAt := hCoeff (u,-t) (hSegment t htI)
    simp only [abs_neg,abs_of_pos ht0] at hAt
    obtain ⟨hPhiU,hPhiV⟩ := hPhi (u,-t) (hSegment t htI)
    refine ⟨hAt.1,hAt.2.1,hAt.2.2,?_,?_⟩
    · simpa only [Real.rpow_neg_one] using hPhiU
    · simpa only [a,c,abs_neg,abs_of_pos ht0,← Real.rpow_natCast,
        Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] using hPhiV


theorem boundP {n : ℕ} (hn : 4 ≤ n)
    {Lambda theta B Bq : ℝ} (hLambda : Lambda < 0)
    (ht : 0 ≤ theta) (ht8 : theta ≤ 1/8) (hB : 0 < B) (hBq : 0 ≤ Bq) :
    ∃ U E C : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < E ∧ E ≤ 1/16 ∧ 0 < C ∧
      ∀ eps uIn : ℝ, 0 < eps → eps ≤ E → uIn ∈ Ico (-U) 0 → uIn < Elem.uEps eps →
      let c := b0c n
      let a := c^2
      let S := firstStripCommonDomain n c Lambda eps uIn
      ∀ O r phi Oe re phie : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Lambda S O r phi →
        IsDoubleNullSolution 2 Lambda S Oe re phie →
        (∀ p ∈ S, |p.1|/4 ≤ re p ∧ re p ≤ 5*|p.1|/4) →
        (∀ p ∈ S, 0 < r p) →
        (∀ p ∈ S, |partialU S phi p| ≤ B*|p.1|^(-1:ℝ) ∧
          |partialV S phi p| ≤ B*(|p.2|^((n:ℝ)-1)*|p.1|^(-1/2:ℝ)+|p.1|^(a+1))) →
        let P := differenceV S n eps phie (fun p => (1-eps)*phi p)
        let Q := differenceU S phie (fun p => (1-eps)*phi p)
        let Ae := fun p => partialU S re p/re p
        let Be := fun p => vEpsFactor n eps p.2*partialV S re p/re p
        let Ab := fun p => partialU S r p/r p
        let Bb := fun p => partialV S r p/r p
        (∀ p ∈ S,
          |Be p| ≤ B*(|p.1|^(a+1)+|p.2|^(2*n-1)*|p.1|^(-1:ℝ)) ∧
          |Ae p-Ab p| ≤ B*eps*|p.1|^(a-theta) ∧
          |Be p-Bb p| ≤ B*eps*(|p.1|^(a+1-theta)+|p.2|^(2*n-1)*|p.1|^(-1-theta))) →
        (∀ p ∈ S, |Q p| ≤ Bq*eps*|p.1|^((a-1)/2-2*theta)) →
        (∀ u ∈ Icc uIn (Elem.uEps eps),
          let V := b0Vchart n (vCurveEps c Lambda eps u)
          |P (u,V)| ≤ B*eps*(|u|^(a+1-2*theta)+
            (1+Real.log (1/|u|))*|V|^(n-1)*|u|^(-1/2:ℝ))) →
        ∀ p ∈ S, |P p| ≤ C*eps*(|p.1|^(a+1-2*theta)+
          (1+Real.log (1/|p.2|))*|p.2|^(n-1)*|p.1|^(-1/2:ℝ)) := by
  obtain ⟨UG,EG,Z,H,hUG,hUG1,hEG,hEG16,hZ,hH,HG⟩ := iifPhi_actual_incoming_geometry hn hLambda
  let a := b0c n^2
  let q := (a-1)/2-2*theta
  let A := B
  let D0 := B*(1+H)
  let Cp := 2*(2*D0+(A*Bq+A*A)*
    ((a+5/2+q)⁻¹+Z*(q+1/2)⁻¹+(a+1-theta)⁻¹+
      (2*a+5/2-theta)⁻¹+(a+3/2-theta)⁻¹+Z*(1/2+theta)⁻¹))
  let C := 1+max Cp 0
  have ha : 7/8 ≤ a := by dsimp [a]; rw [b0Par_c_sq n hn]; exact (strip_exponent_margins hn).1
  have hA : 0 < A := hB
  have hBA : B ≤ A := le_rfl
  have hABA : B ≤ A := le_rfl
  let E := min EG (1/16)
  have hE : 0 < E := lt_min hEG (by norm_num)
  have hE16 : E ≤ 1/16 := min_le_right _ _
  refine ⟨UG,E,C,hUG,hUG1,hE,hE16,by dsimp [C]; positivity,?_⟩
  intro eps uIn he heE huIn huE c a' S O r phi Oe re phie hSol hSe hRange hrPos hPhi P Q Ae Be Ab Bb
    hCoeff hQ hDatum
  have he16 := heE.trans hE16
  have heG := heE.trans (min_le_left _ _ : E ≤ EG)
  have he1 : eps ≤ 1 := by linarith only [he16]
  have hc := b0Par_c_sq n hn
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hClosure := (firstStripCommonDomain_geometry hn hc hLambda he he16 huE).2
  have hNeg : ∀ p ∈ S, p.2 < 0 := by
    rintro p ⟨q,hq,rfl⟩
    exact b0Vchart_neg (hq.2.2.trans_lt (vCurveEps_neg _ _ _ _ hLambda hce (Elem.uEps_neg he)))
  have hrNonzero : ∀ p ∈ S, r p ≠ 0 := fun p hp => (hrPos p hp).ne'
  have hrePositive : ∀ p ∈ S, 0 < re p := by
    rintro p ⟨q,hq,rfl⟩
    have hu := abs_pos.mpr (hq.1.2.trans_lt (Elem.uEps_neg he)).ne
    exact (div_pos hu (by norm_num)).trans_le (hRange _ ⟨q,hq,rfl⟩).1
  have hreNonzero : ∀ p ∈ S, re p ≠ 0 := fun p hp => (hrePositive p hp).ne'
  have hMuNonzero : ∀ p ∈ S, vEpsFactor n eps p.2 ≠ 0 :=
    fun p hp => (EpsChainB.vEpsFactor_pos (by omega) he.le he1 (hNeg p hp)).ne'
  rintro p ⟨⟨u,v⟩,hp,rfl⟩
  let V := B0.b0Vchart n v
  let uC := uCurve (cEps c eps) Lambda v
  let s := |uC|
  let t := |u|
  let W := |V|^(n-1)
  let Y := |V|^(2*n-1)
  let ell := 1+Real.log (1/|V|)
  have hGeom := HG eps uIn u v he heG huIn hp.1 hp.2.1 hp.2.2
  obtain ⟨hs,hst,ht1,hV,hV1,hWidthU,hWidthL,hMatchingLog,hSegment⟩ := hGeom
  obtain ⟨hUC,hUC0,hInv,_,_⟩ := firstStrip_vertical_segment (n := n) hLambda he hce hp.1 hp.2.1 hp.2.2
  have huC : uC ∈ Icc uIn (Elem.uEps eps) := ⟨hp.1.1.trans hUC.1,hUC.2⟩
  have hEll : 1 ≤ ell := by
    have hh := Real.log_nonneg ((one_le_div hV).2 hV1)
    dsimp [ell]; linarith only [hh]
  have hData : |P (-s,V)| ≤ D0*eps*(s^(a+1-2*theta)+ell*W*s^(-1/2:ℝ)) := by
    have hDC := hDatum uC huC
    dsimp only at hDC
    rw [hInv] at hDC
    change |P (uC,V)| ≤ B*eps*(s^(a+1-2*theta)+(1+Real.log (1/s))*W*s^(-1/2:ℝ)) at hDC
    have hEnd : -s = uC := by dsimp [s]; rw [abs_of_neg hUC0,neg_neg]
    rw [hEnd]
    change |P (uC,V)| ≤ _
    apply hDC.trans
    have hLog : 1+Real.log (1/|uC|) ≤ (1+H)*ell :=
      hMatchingLog.trans (mul_le_mul_of_nonneg_right (by linarith only [hH] : H ≤ 1+H) (by linarith only [hEll]))
    have hPow : |uC|^(a+1-2*theta) ≤ (1+H)*|uC|^(a+1-2*theta) :=
      le_mul_of_one_le_left (by positivity) (by linarith only [hH])
    have hSum := add_le_add hPow (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hLog (show 0 ≤ W by positivity)) (by positivity : 0 ≤ |uC|^(-1/2:ℝ)))
    have hm := mul_le_mul_of_nonneg_left hSum (show 0 ≤ B*eps by positivity)
    convert hm using 1 <;> dsimp [D0,W,V,s] <;> ring
  have hRadius (x : ℝ) (hx : x ∈ Icc s t) : x/4 ≤ re (-x,V) ∧ re (-x,V) ≤ 5*x/4 := by
    have hx0 := hs.trans_le hx.1
    simpa only [abs_neg,abs_of_pos hx0] using hRange _ (hSegment x hx)
  have hResult := iifPhi_P_on_closed_characteristic hSol hSe hClosure hNeg hrNonzero hrePositive hMuNonzero
    hs hst ht1 ha ht ht8 he.le he1 hEll hZ.le (by positivity : 0 ≤ W) (by positivity : 0 ≤ Y)
    (by dsimp [a]; positivity : 0 ≤ (a+2)/2) (by linarith only [ha,ht8] : 1/2+theta ≤ (a+2)/2)
    hA.le hBq (by dsimp [D0]; positivity : 0 ≤ D0) hWidthU hWidthL hSegment hRadius hData ?_
  · have hAt : |P (-t,V)| ≤ Cp*eps*(t^(a+1-2*theta)+ell*W*t^(-1/2:ℝ)) := hResult
    have hu0 := hp.1.2.trans_lt (Elem.uEps_neg he)
    have hEnd : -t = u := by dsimp [t]; rw [abs_of_neg hu0,neg_neg]
    rw [hEnd] at hAt
    change |P (u,V)| ≤ C*eps*(t^(a+1-2*theta)+ell*W*t^(-1/2:ℝ))
    have hCC : Cp ≤ C := (le_max_left _ _).trans (by dsimp [C]; linarith)
    exact hAt.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC he.le) (by positivity))
  · intro x hx
    have hx0 := hs.trans_le hx.1
    have hAt := hCoeff (-x,V) (hSegment x hx)
    have hQAt := hQ (-x,V) (hSegment x hx)
    obtain ⟨hPhiU,hPhiV⟩ := hPhi (-x,V) (hSegment x hx)
    simp only [abs_neg,abs_of_pos hx0] at hAt hQAt hPhiU hPhiV
    refine ⟨hAt.1.trans (by gcongr),hAt.2.1.trans (by gcongr),hAt.2.2.trans (by gcongr),hQAt,?_,?_⟩
    · have hPhiV' : |partialV S phi (-x,V)| ≤ B*(W*x^(-1/2:ℝ)+x^(a+1)) := by
        simpa only [a,a',c,W,← Real.rpow_natCast,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] using hPhiV
      exact hPhiV'.trans (mul_le_mul_of_nonneg_right hABA (by dsimp [W]; positivity))
    · exact hPhiU.trans (mul_le_mul_of_nonneg_right hABA (by positivity))


end CriticalCollapse.Cond.ScalarTransport
