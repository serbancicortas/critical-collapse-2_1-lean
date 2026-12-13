module

public import CriticalCollapse.Proofs.RrChainE.FirstStripBootstrapLogEnergy
public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergyPositiveRadius

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Geom B0 Elem NCData RiiEps MiscBGB MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.1–2.9).
On the physical first strip the logarithmic and energy bootstrap rows need
only hold on the relative bootstrap past. The common-chart equations and
positive radius are derived from the same perturbed solution. The flux
coefficients precede both logarithmic bootstrap constants and the cone cutoff. -/
theorem rr64c1_physicalEnergyOnBootstrapPast {n : ℕ} (hn : 4 ≤ n)
    {Λ eta C Cδ : ℝ} (hΛ : Λ < 0)
    (heta : 0 < eta) (heta₁ : eta ≤ 1) (hC : 0 ≤ C) (hCδ : 0 ≤ Cδ) :
    ∃ B₁ > 0, ∃ B₂ > 0, ∀ {M₃ M₄ : ℝ}, 0 ≤ M₃ → 0 ≤ M₄ →
    ∃ U ∈ Ioc (0 : ℝ) 1, ∃ E > 0, ∀ {uIn eps : ℝ} {OIE rE phiE : ℝ × ℝ → ℝ},
      0 < eps → eps ≤ E → eps < eps1 uIn → uIn < sourceConeCutoff eps → |uIn| ≤ U →
      let c := b0c n
      let a := c^2
      let ae := (cEps c eps)^2
      let theta := eta/(40*(n : ℝ))
      let d := 1+(a+1)/2-a*(a+1)
      let v := vCurveEps c Λ eps
      let I := regionIEps uIn (uEps eps) c Λ eps
      let T := {p : ℝ × ℝ | p.1 ∈ Icc uIn (uEps eps) ∧
        v p.1 ≤ p.2 ∧ p.2 ≤ v (uEps eps)}
      let D := firstStripSourceDomain n Λ uIn eps
      let F := fun p : ℝ × ℝ => (p.1,b0vOfV n p.2)
      let r := bgSourceRadius hn hΛ uIn
      let phi := bgSourceScalar hn hΛ uIn
      let O := bgCommonLapse hn hΛ uIn
      let mu := fun y : ℝ => ((1-a)/(1-ae))*|y|^(2*(n : ℝ)*(ae-a))
      let OE := fun q => OIE (F q)*derivWithin (b0vOfV n) (Iio 0) q.2
      IsDoubleNullSolution 3 Λ (I ∪ T) OIE rE phiE →
      (∀ p ∈ T, 0 < partialV (I ∪ T) rE p) →
      (∀ p ∈ I,
        |RiEps.radiusDifference r rE p| ≤ Cδ*eps*(r p)^2*|p.1| ∧
        |partialU I (RiEps.radiusDifference r rE) p| ≤ Cδ*eps*r p*|p.1|) →
      (∀ x ∈ Icc uIn (uEps eps),
        let q := (x,v x)
        let f := RiEps.scalarDifference phi phiE eps
        |partialU I f q| ≤ C*eps*|x|^(d-4*theta) ∧
        |partialV I f q| ≤ C*eps*(|x|^(a+1)*|v x|^(-a)*|x/v x|^theta+
          |x|^(d-4*theta))) →
      ∀ S : Set (ℝ × ℝ), IsBPast D S →
      (∀ q ∈ S,
        let w := |q.1|
        let rv := partialV D (r ∘ F) q
        let rvE := partialV D (rE ∘ F) q
        |Real.log (OE q/rvE)-Real.log (O q/rv)| ≤ M₃*eps*(1+Real.log (1/w)) ∧
        |Real.log (mu q.2*rvE)-Real.log rv| ≤ M₄*eps*(1+Real.log (1/w))) →
      let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
      let b := fun p : ℝ × ℝ => Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) p.2
      let W := fun p : ℝ × ℝ => (Icc p.1 (b p) ×ˢ Icc (t p.1) (t (b p))) ∩ {q | t q.1 ≤ q.2}
      let P := fun q => mu q.2*partialV D (phiE ∘ F) q-(1-eps)*partialV D (phi ∘ F) q
      let Q := fun q => partialU D (phiE ∘ F) q-(1-eps)*partialU D (phi ∘ F) q
      let E₁ := fun p : ℝ × ℝ =>
        (∫ y in t p.1..t (b p), (P (p.1,y))^2)+(∫ q in W p, (P q)^2/|q.1|)
      let E₂ := fun p : ℝ × ℝ => ∫ x in p.1..b p, |x|^a*(Q (x,p.2))^2
      let e₁ := 2-(8*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*eta
      let e₂ := (5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*eta
      let d₁ := a^2+2*a-1-4*theta
      let d₂ := (5*(n : ℝ)-1)/(4*(n : ℝ)^2)-4*theta
      (∀ p ∈ S, E₁ p ≤ (8*B₁)*eps^2*|p.1|^d₁ ∧ E₂ p ≤ (4*B₂)*eps^2*|p.1|^d₂) →
      ∀ p ∈ S,
        t (b p) = p.2 ∧
        E₁ p ≤ ((8*B₁)/2)*eps^2*|p.1|^d₁ ∧
        E₂ p ≤ ((4*B₂)/2)*eps^2*|p.1|^d₂ ∧
        E₁ p ≤ ((8*B₁)/2)*eps^2*|p.1|^e₁ ∧
        E₂ p ≤ ((4*B₂)/2)*eps^2*|p.1|^e₂ ∧
        E₁ p ≤ ((8*B₁)/2)*eps^2*|p.1|^(2-(8*(n : ℝ)-1)/(2*(n : ℝ)^2)-2*eta) := by
  obtain ⟨UB,hUB,EB,hEB,hEB16,CB,hCB,HB⟩ := rr64c1_landedEnergyBackground hn hΛ
  obtain ⟨UR,hUR,ER,hER,_,CR,hCR,HR⟩ := rr64c1_landedRadiusBackground hn hΛ
  obtain ⟨UI,hUI,HI⟩ := rr64c1_matchingPartials hn hΛ
  obtain ⟨UT,hUT,HT⟩ := rr64c1_regionIRadiusTraces hn hΛ
  obtain ⟨UC,hUC,Cmu,hCmu,HC⟩ := rr64c1_physicalChartTrace hn hΛ heta heta₁
  obtain ⟨US,hUS,HS⟩ := rr64c1_regionITraceBounds (eta := eta) hn hΛ
  obtain ⟨UA,hUA,Cphi,HA⟩ :=
    rr64c1_backgroundToPerturbedScalarTrace (Cbg := CB) hn hΛ heta heta₁ hC
  have hCoef : 0 ≤ Cδ*(1:ℝ)^2 := by positivity
  obtain ⟨EP,hEP,HP⟩ := rr64c1_positiveRadiusOfMatching (n := n) (Λ := Λ) hCoef
  obtain ⟨B₁,hB₁,B₂,hB₂,HE⟩ :=
    rr64c1_energyOfLogBootstrapOnPast (CD := C) (Cp := Cphi) (Cu := C)
      hn hΛ heta heta₁ hC hCmu.le
  refine ⟨B₁,hB₁,B₂,hB₂,?_⟩
  intro M₃ M₄ hM₃ hM₄
  let M := max M₃ M₄
  let R := max (max CB CR) (6:ℝ)
  have hCBR : CB ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hCRR : CR ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hSix : 6 ≤ R := le_max_right _ _
  obtain ⟨UE,hUE,run⟩ := HE (R := R) (M := M) (Bvalue := Cδ*1^2) (Bslope := Cδ*1)
    ((by norm_num : (0 : ℝ) ≤ 6).trans hSix) (by dsimp [M]; positivity) hCoef (by positivity)
  let U := min (min (min UB UR) (min UI UT)) (min (min UC US) (min UA UE))
  let E := min EB (min ER EP)
  have hUL : U ≤ min (min UB UR) (min UI UT) := min_le_left _ _
  have hURight : U ≤ min (min UC US) (min UA UE) := min_le_right _ _
  have hUE' : U ≤ UE := hURight.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨U,⟨lt_min (lt_min (lt_min hUB hUR) (lt_min hUI hUT))
    (lt_min (lt_min hUC.1 hUS) (lt_min hUA.1 hUE.1)),hUE'.trans hUE.2⟩,
    E,lt_min hEB (lt_min hER hEP),?_⟩
  intro uIn eps OIE rE phiE he heE heRange hIn hSmall
    c a ae theta d v I T D F r phi O mu OE hPhysical hSign hRI hTrace S hPast hBoot
  have hEB' := heE.trans (min_le_left EB _)
  have hER' := heE.trans ((min_le_right EB _).trans (min_le_left ER EP))
  have hEP' := heE.trans ((min_le_right EB _).trans (min_le_right ER EP))
  have he16 := hEB'.trans hEB16
  have hEnd := uEps_neg he
  have hIn' : uIn < uEps eps := hIn
  have hNeg := hIn'.trans hEnd
  have hu {V : ℝ} (hV : U ≤ V) : uIn ∈ Ico (-V) 0 := by
    refine ⟨?_,hNeg⟩
    have h := hSmall.trans hV
    rwa [abs_of_neg hNeg,neg_le] at h
  have hUI' : U ≤ UI := hUL.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hI := (HI (hu hUI') he he16 heRange).1
  have hSolI : IsDoubleNullSolution 3 Λ I OIE rE phiE :=
    Model2.isDoubleNullSolution_mono hPhysical subset_union_left hI
  have hDrE := hPhysical.2.2.2.1.differentiableOn (by norm_num)
  have hDphiE := hPhysical.2.2.2.2.1.differentiableOn (by norm_num)
  have hcE : cEps c eps ≠ 0 :=
    mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hDdef : D = firstStripCommonDomain n c Λ eps uIn := by
    ext q
    rw [firstStripCommonDomain_iff (by omega : 1 ≤ n) hΛ he hcE]
    simp only [D,c,firstStripSourceDomain,sourceStripEndpoint,sourceConeCutoff,uEps,
      Eps290.vCurveEps_eq_vCurve,NCData.cEps,b0Vchart,mem_ofPred_eq,mem_Icc,and_assoc]
  obtain ⟨hSol,hTransform⟩ :=
    firstStrip_epsilon_solution_pullback hn (b0Par_c_sq n hn) hΛ he he16 hIn'
      (by norm_num : 2 ≤ (3:ℕ)) OIE rE phiE hPhysical
  have hSolE : IsDoubleNullSolution 3 Λ D OE (rE ∘ F) (phiE ∘ F) := hDdef.symm ▸ hSol
  have hSlopePos p (hp : p ∈ D) : 0 < partialV D (rE ∘ F) p := by
    rw [hDdef] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    have hSlope := (hTransform q hq).2.2.2.2.1
    change partialV (firstStripCommonDomain n c Λ eps uIn) (rE ∘ F) (toUV n q) =
      (2*(n : ℝ)*|(toUV n q).2|^(2*(n : ℝ)-1))*partialV (I ∪ T) rE q at hSlope
    rw [hDdef,hSlope]
    have hqNeg := hq.2.2.trans_lt (vCurveEps_neg c Λ eps _ hΛ hcE hEnd)
    have hChartNeg : (toUV n q).2 < 0 := b0Vchart_neg hqNeg
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact mul_pos (mul_pos (mul_pos (by norm_num) hnR)
      (Real.rpow_pos_of_pos (abs_pos.mpr hChartNeg.ne) _)) (hSign q hq)
  obtain ⟨hSolB,hBackground,hValue,hDr,hDphi,hScalar⟩ :=
    HB uIn eps (hu (hUL.trans ((min_le_left _ _).trans (min_le_left _ _))))
      he hEB' hSolE.2.1 hSolI.2.1
  have hSharp := HR uIn eps (hu (hUL.trans ((min_le_left _ _).trans (min_le_right _ _))))
    he hER' hSolE.2.1
  have hMatch := HT (Cr := 1) (Cδ := Cδ) (by norm_num) hCδ
    (hu (hUL.trans ((min_le_right _ _).trans (min_le_right _ _)))) he he16 heRange hDr hDrE
    (fun p hp => ⟨by simpa only [one_mul] using hValue p hp, (hRI p hp).1, (hRI p hp).2⟩)
  have hPositive := HP he hEP' hIn (hSmall.trans (hUE'.trans hUE.2))
    (hSolE.2.2.2.1.differentiableOn (by norm_num)) hSlopePos
    (fun p hp => (hBackground p hp).1) (fun x hx => (hMatch x hx).1)
  have hBgPos (p : ℝ × ℝ) (hp : p ∈ D) : 0 < (r ∘ F) p := by
    have huPos := abs_pos.mpr (hp.2.1.trans_lt hEnd).ne
    exact (div_pos huPos (by norm_num : (0 : ℝ) < 3)).trans_le (hBackground p hp).1
  have hAbsolute := HA (hu (hURight.trans ((min_le_right _ _).trans (min_le_left _ _))))
    he he16 heRange hDphi hDphiE
  have hSc := HS (hu (hURight.trans ((min_le_left _ _).trans (min_le_right _ _))))
    he he16 heRange hIn hDphi hDphiE (fun x hx => by
      obtain ⟨hUTrace,hVTrace⟩ := hTrace x hx
      exact ⟨hUTrace,hVTrace,hAbsolute x hx (hScalar x hx) hVTrace⟩)
  have hChart := HC he he16 hIn (hSmall.trans (hURight.trans
    ((min_le_left _ _).trans (min_le_left _ _))))
  have hData : ∀ q ∈ S,
      let w := |q.1|
      let y := |q.2|
      let ru := partialU D (r ∘ F) q
      let rv := partialV D (r ∘ F) q
      let rvE := partialV D (rE ∘ F) q
      0 < (r ∘ F) q ∧ 0 < (rE ∘ F) q ∧ 0 < rv ∧ 0 < rvE ∧
      ((r ∘ F) q)⁻¹ ≤ R*w^(-1 : ℝ) ∧ ((rE ∘ F) q)⁻¹ ≤ R*w^(-1 : ℝ) ∧
      |(r ∘ F) q-w/2| ≤ R*w^(a+2) ∧ |ru+1/2| ≤ R*w^2 ∧ |ru| ≤ R ∧
      O q*(r ∘ F) q ≤ R*w^(a+1) ∧
      |Real.log (OE q/rvE)-Real.log (O q/rv)| ≤ M*eps*(1+Real.log (1/w)) ∧
      |rv| ≤ R*(y^(2*(n : ℝ)-1)+w^(a+2)) ∧
      |Real.log (mu q.2*rvE)-Real.log rv| ≤ M*eps*(1+Real.log (1/w)) ∧
      |partialV D (phi ∘ F) q| ≤ R*(y^((n : ℝ)-1)*w^(-1/2 : ℝ)+w^(a+1)) ∧
      |partialU D (phi ∘ F) q| ≤ R*w^(-1 : ℝ) := by
    intro q hq w y ru rv rvE
    have hqD := hPast.1 hq
    obtain ⟨_,_,hrInv,hru,hOr,hrv,hpv,hpu⟩ := hBackground q hqD
    obtain ⟨hrvPos,hrErr,hruErr⟩ := hSharp q hqD
    change 0 < rv at hrvPos
    obtain ⟨_,hrE,hrInvE⟩ := hPositive q hqD
    obtain ⟨hLog₃,hLog₄⟩ := hBoot q hq
    have hw : 0 < w := abs_pos.mpr (hqD.2.1.trans_lt hEnd).ne
    have hqNeg := hqD.2.1.trans_lt hEnd
    have hMagnitude : w ≤ |uIn| := by
      dsimp only [w]
      rw [abs_of_neg hqNeg,abs_of_neg hNeg]
      exact neg_le_neg hqD.1
    have hw₁ : w ≤ 1 := hMagnitude.trans (hSmall.trans (hUE'.trans hUE.2))
    have hLog : 0 ≤ 1+Real.log (1/w) := by
      have h := Real.log_nonneg ((le_div_iff₀ hw).mpr (by simpa using hw₁))
      exact add_nonneg zero_le_one h
    have hMono {K : ℝ} (hK : K ≤ M) :
        K*eps*(1+Real.log (1/w)) ≤ M*eps*(1+Real.log (1/w)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK he.le) hLog
    refine ⟨hBgPos q hqD,hrE,hrvPos,hSlopePos q hqD,
      hrInv.trans (by gcongr),hrInvE.trans (by gcongr),
      hrErr.trans (by gcongr),hruErr.trans (by gcongr),hru.trans (by linarith),
      hOr.trans (by gcongr),hLog₃.trans (hMono (le_max_left _ _)),?_,
      hLog₄.trans (hMono (le_max_right _ _)),hpv.trans (by gcongr),hpu.trans (by gcongr)⟩
    rw [abs_of_pos hrvPos]
    exact hrv.trans (by gcongr)
  intro t b W P Q E₁ E₂ e₁ e₂ d₁ d₂ hEnergyBoot p hp
  have hpD := hPast.1 hp
  have hTriangle : W p = D ∩ bCone p :=
    rr64c1_triangleEqRelativePast hn hΛ he (he16.trans_lt (by norm_num)) hIn p hpD
  have hInside : W p ⊆ S := by
    intro q hq
    rw [hTriangle] at hq
    exact hPast.2 p hp q hq.1 hq.2
  have hScAt := hSc p hpD
  have hMuAt := hChart p hpD
  obtain ⟨hAt,hB₁',hB₂',hStrong,hPrinted₂⟩ := run he he16 hIn (hSmall.trans hUE')
    hSolB hSolE hMatch
    (fun q hq => ⟨hBgPos q hq,(hPositive q hq).2.1,(hSlopePos q hq).le⟩)
    S hPast hData p hp
    (fun y hy => ⟨(hScAt.1 y hy).1,(hMuAt y hy).1,(hScAt.1 y hy).2⟩)
    hScAt.2 (hEnergyBoot p hp).1 (fun q hq => (hEnergyBoot q (hInside hq)).2)
  change t (b p) = p.2 at hAt
  change (∫ x in p.1..b p, |x|^a*(Q (x,t (b p)))^2) ≤
    ((4*B₂)/2)*eps^2*|p.1|^d₂ at hB₂'
  change (∫ x in p.1..b p, |x|^a*(Q (x,t (b p)))^2) ≤
    ((4*B₂)/2)*eps^2*|p.1|^e₂ at hPrinted₂
  rw [hAt] at hB₂' hPrinted₂
  have hpNeg := hpD.2.1.trans_lt hEnd
  have hpOne : |p.1| ≤ 1 := by
    rw [abs_of_neg hpNeg]
    have h := hSmall.trans (hUE'.trans hUE.2)
    rw [abs_of_neg hNeg] at h
    linarith only [hpD.1,h]
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hNum : 0 ≤ 8*(n:ℝ)-1 := by linarith only [hnR]
  have hDen : (8*(n:ℝ)-1)/(2*(n:ℝ)^2) = 2*((8*(n:ℝ)-1)/(4*(n:ℝ)^2)) := by
    have hn₀ : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hExp : 2-(8*(n:ℝ)-1)/(2*(n:ℝ)^2)-2*eta ≤ e₁ := by
    dsimp only [e₁]
    rw [hDen]
    linarith only [div_nonneg hNum (show 0 ≤ 4*(n:ℝ)^2 by positivity)]
  exact ⟨hAt,hB₁',hB₂',hStrong,hPrinted₂,hStrong.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
      (abs_pos.mpr hpNeg.ne) hpOne hExp) (by positivity))⟩

end CriticalCollapse.RrChainE
