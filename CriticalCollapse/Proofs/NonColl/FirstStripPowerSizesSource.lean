module

public import CriticalCollapse.Proofs.NonColl.FirstStripHighRowsSource
public import CriticalCollapse.Proofs.NonColl.FirstStripPaperCarrier
public import CriticalCollapse.Proofs.RrChainB.FirstStripPointwiseGeometry
public import CriticalCollapse.Proofs.RrChainB.FirstStripPowerContract

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Function DoubleNull Cond NCData Elem B0 B0x287 B0ChainB BnChainA EpsChainB
  Gcc258 Geom Rrx294 RrChainA RrChainB RrChainC LocRi191 GammaCe
open Cond.FirstStripFrozen (coordVEpsMap regionIIEpsS1Set)

/-- Graph node P:main-noncollapsing-proposition (TeX L.2399, L.2565).
Transfer the first-strip radius, lapse and lapse quotient bounds to
any realization of the prescribed mixed data, on the full closed
power chart and with a shared parameter-only coefficient. -/
theorem mainNoncollapsing_firstStripPowerSizesOfSource
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ δ > 0, ∃ C > 0,
      ∀ a ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      ((IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ωb) (b0D a) ∧
          ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D a) ∧
          ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D a)) ∧
        ∀ u ∈ Ico a 0,
          rb (u,b0VGamma n u) = 0 ∧ hawkingMass Λ (b0P n a V₀) Ωb rb (u,b0VGamma n u) = 0 ∧
          φb (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
          partialV (b0P n a V₀) rb (u,b0VGamma n u) /
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2)) →
      ∀ eps ∈ Ioo (0:ℝ) (min δ (eps1 a)),
        let c := b0c n
        let t := uEps eps
        let X := epsilonSeam c Λ eps
        let B := kM a t X
        let d := cEps c eps
        let q := 1-d^2
        let w := fun p : ℝ × ℝ => (p.1,negativePowerChart q⁻¹ p.2)
        ∀ D : Set (ℝ × ℝ), ∀ Ω r φ : ℝ × ℝ → ℝ,
          B ⊆ D →
          IsDoubleNullSolution 3 Λ D Ω r φ →
          HasCenterData D (phiCenterLog d) Ω r φ →
          (∀ v ∈ Icc t X, r (t,v) = rb (toUV n (t,v)) ∧
            φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
          let Q := (fun p : ℝ × ℝ => (p.1,coordVEpsMap c eps p.2)) '' regionIIEpsS1Set c Λ a eps
          let R := r ∘ w
          let O := fun p => Ω (w p) / (q*(-(w p).2)^(q-1))
          let m := firstStripIndex c eps
          ∀ p ∈ Q,
            let U := |p.1|
            let G := (U^(2:ℝ)+|p.2|^(2*m-1)*U^(-d^2))⁻¹
            C⁻¹*U ≤ R p ∧ R p ≤ C*U ∧
            C⁻¹*G ≤ O p / partialV Q R p ∧ O p / partialV Q R p ≤ C*G ∧
            C⁻¹*U^(d^2) ≤ O p ∧ O p ≤ C*U^(d^2) := by
  obtain ⟨UB,hUB,e,he,he₁,_,_,_,_,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,
    hB1⟩ := rr64B1_prescribedPowerMetricAndEnergy hn hΛ
  obtain ⟨UR,hUR,_,hRadius⟩ := rr64B1_pointwiseRadiusComparisons hCr.le hCu.le
  let C : ℝ := max 4 (max lo⁻¹ hi)
  have h4 : 4 ≤ C := le_max_left _ _
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) h4
  have hLo : C⁻¹ ≤ lo := by
    have h := inv_le_inv₀ hC (inv_pos.mpr hlo)
    simpa only [inv_inv] using h.mpr ((le_max_left lo⁻¹ hi).trans (le_max_right 4 _))
  have hHi : hi ≤ C := (le_max_right lo⁻¹ hi).trans (le_max_right 4 _)
  refine ⟨min UB (min UR (1/2)),lt_min hUB (lt_min hUR (by norm_num)),
    e,he,C,hC,?_⟩
  intro a ha V₀ hV₀ Ωb rb φb hb eps hε c t X B d q w D Ω r φ hBand hSol hCenter hTop
  let S := firstStrip c Λ a eps
  have haU : a ∈ Ico (-UB) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩
  have haR : |a| ≤ UR := by
    rw [abs_of_neg ha.2]
    exact (neg_le.mp ha.1).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha₁ : -1 < a := by
    have h := (min_le_right UB (min UR (1/2:ℝ))).trans (min_le_right UR (1/2:ℝ))
    linarith only [ha.1,h]
  have hat : a < t := ((bn01_between_iff ha.2 ha₁ hε.1).2
    (hε.2.trans_le (min_le_right _ _))).1
  have ht : t < 0 := uEps_neg hε.1
  have hc := (b0Par_c_sq_mem n hn).1
  have hShift := rrP_parameterShifts hc.1 hc.2 hε.1.le ((hε.2.le.trans (min_le_left _ _)).trans he₁)
  have hd₀ : 3/4 ≤ d^2 := hShift.2.2.2.1.le
  have hd₁ : d^2 < 1 := hShift.2.2.2.2.1.trans_lt hc.2
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le hd₀)
  have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  obtain ⟨hPaper,hCentre⟩ := nonCollapsingDataDefinition_smoothPaperBackground hn hΛ ha.2 hV₀ hb
  obtain ⟨_,_,_,_,_,hMixed,dev,_,_,_,_,hData,hCover,hS,_,_,hForcing,_,hSize⟩ :=
    hB1 a haU V₀ hV₀ Ωb rb φb hb.1 hCentre eps hε
  let I := regionIEps a t c Λ eps
  have hSSub : S ⊆ B := fun _ hp => dev.sub (hS hp)
  have htX : t < X := lt_of_lt_of_le (lt_add_of_pos_right t hMixed.eta_pos) hMixed.eta_right
  have hB := gtContU_uniqueDiff_kM hat htX
  have hBase := Model2.isDoubleNullSolution_mono dev.solution hCover hB
  have hNew := Model2.isDoubleNullSolution_mono hSol hBand hB
  have hCentreData := RiiOwnerB.centerData_restrict (gtContU_solution_two hSol) hB hBand hCenter
  have hCenFull := nonCollapsingDataDefinition_centerNormalization hat
    (a := phiCenterLog d) (fun x hx =>
      ((Real.differentiableAt_log (neg_ne_zero.mpr (hx.2.trans_lt ht).ne)).comp x
        differentiableAt_id.neg).const_mul _) dev
  have hCenBase := RiiOwnerB.centerData_restrict (gtContU_solution_two dev.solution) hB hCover hCenFull
  have hTopB (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ B :=
    ⟨hat.le, le_rfl, hv.1, hv.2⟩
  have hTopBg : ∀ v ∈ Icc t X, (t,v) ∈ b0D a :=
    fun _ hx => ⟨hat.le,hx.1,hx.2.trans_lt hX⟩
  have hSlope := (b0Mono_fromSolution_of_inputs hn hΛ ha.2 hV₀ hb)
  have hSl (v : ℝ) (hv : v ∈ Icc t X) : 0 < partialV B r (t,v) := by
    have hR := trace_hasDerivWithinAt hTopB
      (hNew.2.2.2.1.differentiableOn (by norm_num) _ (hTopB v hv))
    have hRb := trace_hasDerivWithinAt hTopBg
      ((hPaper 3 (by decide)).2.2.2.1.differentiableOn (by norm_num) _ (hTopBg v hv))
    rw [(uniqueDiffOn_Icc htX v hv).eq_deriv _ hR
      (hRb.congr_of_mem (fun v hv => (hTop v hv).1) hv)]
    exact (by norm_num : (0:ℝ) < 1/2).trans_le (hSlope _ (hTopBg v hv)).2.1
  have hPos {O R P : ℝ × ℝ → ℝ} (h : HasCenterData B (phiCenterLog d) O R P)
      (p : ℝ × ℝ) (hp : p ∈ B) (hoff : p ∉ centerLine) : 0 < R p :=
    lt_of_le_of_ne (h.1 p hp).1 (Ne.symm fun hz => hoff ((h.1 p hp).2.mp hz))
  have hDiag {O R P : ℝ × ℝ → ℝ} (h : HasCenterData B (phiCenterLog d) O R P)
      (p : ℝ × ℝ) (hp : p ∈ B ∩ centerLine) :
      R p = 0 ∧ partialV B R p = 1/2 ∧ O p = 1 ∧ P p = phiCenterLog d p.1 :=
    ⟨(h.1 p hp.1).2.mpr hp.2,(h.2 p hp.1 hp.2).1,
      (h.2 p hp.1 hp.2).2.2.2.2.1,(h.2 p hp.1 hp.2).2.1⟩
  have hTopI (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ I :=
    ⟨hat.le,le_rfl,hv.1,hv.2⟩
  obtain ⟨hEqO,hEqR,_⟩ := bnasm_covered_cone_uniqueness hΛ hat htX
    hNew hBase (hPos hCentreData) (hPos hCenBase) (hDiag hCentreData) (hDiag hCenBase) hSl
    (fun v hv => ⟨(hData v (hTopI v hv)).1.trans (hTop v hv).1.symm,
      (hData v (hTopI v hv)).2.trans (hTop v hv).2.symm⟩)
  intro Q R O m p hp
  let T := (fun p : ℝ × ℝ => (p.1,negativePowerChart q p.2)) '' S
  have hTQ : T = Q := firstStrip_powerCarrier_eq_paper hΛ hε.1 hd hd₁
  have hpT : p ∈ T := hTQ ▸ hp
  obtain ⟨z,hz,rfl⟩ := hpT
  have hpT : (z.1,negativePowerChart q z.2) ∈ T :=
    mem_image_of_mem (fun x : ℝ × ℝ => (x.1,negativePowerChart q x.2)) hz
  have hw : MapsTo w T S := by
    rintro _ ⟨p,hp,rfl⟩
    change (p.1,negativePowerChart q⁻¹ (negativePowerChart q p.2)) ∈ S
    have hInv : negativePowerChart q⁻¹ (negativePowerChart q p.2) = p.2 :=
      negativePowerChart_inverse (sub_pos.mpr hd₁).ne' (hp.2.trans_lt hX)
    rwa [hInv, Prod.eta]
  have hR : EqOn R (dev.radius ∘ w) T := fun p hp => hEqR (hSSub (hw hp))
  have hO : EqOn O (fun p => dev.lapse (w p)/(q*(-(w p).2)^(q-1))) T := by
    intro p hp
    change Ω (w p)/_ = _
    rw [hEqO (hSSub (hw hp))]
  have hCal := hForcing z hz
  have hzNeg : z.1 < 0 := hz.1.2.1.trans_lt ht
  have hzSize : |z.1| ≤ UR := by
    rw [abs_of_neg hzNeg]
    rw [abs_of_neg ha.2] at haR
    exact (neg_le_neg hz.1.1).trans haR
  have hRad := hRadius (abs_pos.mpr hzNeg.ne) hzSize (sq_nonneg d) hCal.2.2.2.2.1 hCal.2.2.2.2.2
  let zP := (z.1,negativePowerChart q z.2)
  let W := (|z.1|^(2:ℝ)+|zP.2|^(2*m-1)*|z.1|^(-d^2))⁻¹
  let lapse := dev.lapse (w zP)/(q*(-(w zP).2)^(q-1))
  have hVal := hSize zP hpT
  have hVal' :
      (lo*W ≤ lapse / partialV T (dev.radius ∘ w) zP ∧
        lapse / partialV T (dev.radius ∘ w) zP ≤ hi*W) ∧
      lo*|z.1|^(d^2) ≤ lapse ∧ lapse ≤ hi*|z.1|^(d^2) := by
    let originalW := (|zP.2|^(2*m-1)*|z.1|^(-d^2)+|z.1|^(2:ℝ))⁻¹
    have hOld : lo*originalW ≤ lapse / partialV T (dev.radius ∘ w) zP ∧
        lapse / partialV T (dev.radius ∘ w) zP ≤ hi*originalW := hVal.1
    have hEq : originalW = W := congrArg Inv.inv (add_comm _ _)
    rw [hEq] at hOld
    exact ⟨hOld, hVal.2.2⟩
  have hAvg : C⁻¹ ≤ (1/4 : ℝ) := by
    simpa only [one_div] using (inv_le_inv₀ hC (show (0:ℝ) < 4 by norm_num)).mpr h4
  have hOne : (1:ℝ) ≤ C := (by norm_num : (1:ℝ) ≤ 4).trans h4
  dsimp only
  rw [← hTQ]
  rw [hR hpT, hO hpT, DoubleNull.partialV_congr hR hpT]
  have hWz : w zP = z :=
    Prod.ext rfl (negativePowerChart_inverse (sub_pos.mpr hd₁).ne' (hz.2.trans_lt hX))
  change C⁻¹*|z.1| ≤ dev.radius (w zP) ∧ dev.radius (w zP) ≤ C*|z.1| ∧
    C⁻¹*W ≤ lapse / partialV T (dev.radius ∘ w) zP ∧
    lapse / partialV T (dev.radius ∘ w) zP ≤ C*W ∧
    C⁻¹*|z.1|^(d^2) ≤ lapse ∧ lapse ≤ C*|z.1|^(d^2)
  have hW_nonneg : 0 ≤ W := by dsimp only [W]; positivity
  rw [hWz]
  refine ⟨(mul_le_mul_of_nonneg_right hAvg (abs_nonneg _)).trans ?_,
    hRad.2.1.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (abs_nonneg z.1)),
    (mul_le_mul_of_nonneg_right hLo hW_nonneg).trans hVal'.1.1,
    hVal'.1.2.trans (mul_le_mul_of_nonneg_right hHi hW_nonneg),
    (mul_le_mul_of_nonneg_right hLo (by positivity)).trans hVal'.2.1,
    hVal'.2.2.trans (mul_le_mul_of_nonneg_right hHi (by positivity))⟩
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hRad.1

end CriticalCollapse.NonColl
