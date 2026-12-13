module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.StructuralExistence
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FullConeBackground
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.QuantitativeBounds
public import CriticalCollapse.Proofs.Skel.RIIE1_E
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.HigherRows
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.ConeMatching
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BondiBounds
import CriticalCollapse.Proofs.Cext206.MixedGeometry
import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
import CriticalCollapse.Proofs.Prio12.FirstStripEnergyIdentities
import CriticalCollapse.Proofs.MiscBGB.CurveInclusion
import CriticalCollapse.Proofs.EpsChainB.PerturbedIndexWindow
import CriticalCollapse.Proofs.RrChainB.OutgoingPowerCalculus
import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set Geom B0 Elem B0x287 NCData EpsChainB RrChainB RrChainC Rrx294 Prio12 FirstStripCorrected

set_option autoImplicit false

/-- The weighted physical Bondi estimates on the mixed development with the prescribed data. -/
theorem firstStrip_attainedBondiBounds_of_riiE1E
    (hExist : Skel.RIIE1_E)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ B₃ > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
        HasCenterData (b0D uIn) (phiCenterLog (b0c n))
          (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
        ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
          let c := b0c n
          let t := uEpsVal ε
          let d := (1 - ε) * c
          let m := 1 / (2 * (1 - d ^ 2))
          let I := regionIEpsSet c Λ uIn ε
          let S := regionIIEpsS1Set c Λ uIn ε
          let D := I ∪ S
          ∃ Ω r φ : ℝ × ℝ → ℝ,
            uIn < t ∧ t < vCurveEps c Λ ε t ∧ D = kM uIn t (vCurveEps c Λ ε t) ∧
            IsDoubleNullSolution 3 Λ D Ω r φ ∧
            HasCenterData D (phiCenterLog d) Ω r φ ∧
            (∀ v, (t,v) ∈ D →
              r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1 - ε) * φb (toUV n (t,v))) ∧
            (∀ p ∈ D, 0 < partialV D r p) ∧
            (let H₀ := fun v => ε * (2 - ε) * Real.log
                (2 * partialV (b0D uIn) (rb ∘ toUV n) (uEps ε,v))
             let seam := firstStripPowerV c ε (uEps ε)
             let H := fun W => if seam < W then H₀ (outgoingPowerInverse m W)
               else H₀ (outgoingPowerInverse m seam)
             let Vhat := firstStripChart c Λ ε H true
             ∀ p ∈ S, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
               let x := |p.1|
               let W := |Vhat p.2|^(1/2:ℝ) * x^(-20:ℝ)
               let Dr := BdBondi.radial D r
               |((Dr^[j]) (Gt36.bondiGamma D Ω r)) p| ≤ B₃ * (x^(-2-(j:ℝ)) + W) ∧
               |((Dr^[j]) (Gt36.bondiGammabar D r)) p| ≤ B₃ * (x^(-(j:ℝ)) + W) ∧
               |((Dr^[j]) φ) p| ≤ B₃ * (x^(-(j:ℝ)) + W) ∧
               |((Dr^[j]) (partialU D φ)) p| ≤ B₃ * (x^(-1-(j:ℝ)) + W)) := by
  obtain ⟨C₂₃, hC₂₃, Cγ, hCγ, Cd, hCd, Cr, hCr, Cu, hCu, lo, hlo, hi, hhi, C₁, hC₁, B, hB, _, _,
    η₀, hη₀, hExist⟩ := hExist n hn Λ hΛ
  obtain ⟨Ur,hUr,_,hRadius⟩ := rr64B1_pointwiseRadiusComparisons hCr.le hCu.le
  obtain ⟨B₃, hB₃, UE₀, hUE₀, eE₀, heE₀, _, hExist⟩ :=
    hExist (η₀ / 2) ⟨half_pos hη₀, (half_lt_self hη₀).le⟩
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  let ηSides : ℝ := (6 * (n : ℝ) - 1) / (320 * (n : ℝ)^2)
  have hnPos : (0 : ℝ) < n := by linarith
  have hNum : 0 < 6 * (n : ℝ) - 1 := by linarith
  have hηSides : ηSides ∈ Ioc (0 : ℝ) ((6 * (n : ℝ) - 1) / (160 * (n : ℝ)^2)) := by
    refine ⟨div_pos hNum (by positivity), div_le_div_of_nonneg_left hNum.le (by positivity) ?_⟩
    nlinarith [sq_nonneg (n : ℝ)]
  let hB1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  let hSides := (FrontierSIDES.rr64b2Sides_source hn hΛ).choose_spec.2 ηSides hηSides
  let UE := min UE₀ (min hB1.choose hSides.choose)
  let eE := min eE₀ (min (min hB1.choose_spec.2.choose hSides.choose_spec.2.choose) (1 / 3184))
  have hUE : 0 < UE := lt_min hUE₀ (lt_min hB1.choose_spec.1 hSides.choose_spec.1)
  have heE : 0 < eE := lt_min heE₀ (lt_min
    (lt_min hB1.choose_spec.2.choose_spec.1 hSides.choose_spec.2.choose_spec.1) (by norm_num))
  obtain ⟨UG,hUG,_,eG,heG,heGcap,hGeometry⟩ :=
    MiscBGB.bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hΛ
  let U := min (min UE UG) (min (1 / 2) Ur)
  let e := min eE eG
  refine ⟨U, lt_min (lt_min hUE hUG) (lt_min (by norm_num) hUr),
    e, lt_min heE heG, B₃, hB₃, ?_⟩
  intro uIn hu
  have huE : uIn ∈ Ico (-UE) 0 :=
    ⟨(neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))).trans hu.1,hu.2⟩
  obtain ⟨C_in, hC_in, hConeExist⟩ := hExist uIn huE
  intro V₀ hV₀ Ωb rb φb hBackground hCenter ε hε c t d m I S D
  have huG : |uIn| ≤ UG := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans ((min_le_left _ _).trans (min_le_right _ _))
  have huSmall : -1 < uIn :=
    (by norm_num : (-1:ℝ) < -(1/2)).trans_le
      ((neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1)
  have hεE : ε ∈ Ioo 0 (min eE (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have hεG : ε ≤ eG := (hε.2.trans_le (min_le_left _ _)).le.trans (min_le_right eE eG)
  have hε1 : ε < 1 := (hεG.trans heGcap).trans_lt (by norm_num)
  obtain ⟨huT, ht⟩ := (bn01_between_iff hu.2 huSmall hε.1).2
    (hε.2.trans_le (min_le_right _ _))
  have hd : 0 < d := mul_pos (sub_pos.mpr hε1) (b0Par_c_pos n hn)
  let X := vCurve d Λ t
  have hXEq : vCurveEps c Λ ε (uEps ε) = X :=
    congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) _
  have hX : X < 0 := by
    rw [← hXEq]
    exact vCurveEps_neg c Λ ε _ hΛ hd.ne' ht
  have hIEq : I = regionIEps uIn (uEps ε) c Λ ε := by
    ext p
    simp only [I, regionIEpsSet, regionIEps, mem_ofPred_eq, uEpsVal, uEps,
      Eps290.vCurveEps_eq_vCurve, cEps]
  have hSEq : S = RrChainC.firstStrip c Λ uIn ε := firstStrip_frozenCarrier c Λ uIn ε hX
  have hCurve (u : ℝ) (h : u ∈ Icc uIn t) : u ≤ vCurve d Λ u := by
    have hMem := hGeometry ε uIn u hε.1 hεG huG h
    simpa only [Eps290.vCurveEps_eq_vCurve, cEps, d, c] using hMem.2.2.1
  obtain ⟨hD, hTerminal, hCenters⟩ :=
    firstStrip_frozenMixedDomain hΛ (b0Par_c_pos n hn) ⟨hε.1,hε1⟩ hCurve
  obtain ⟨_, _, ηM, XL, ΩM, rM, φM, _, dev, _, hUI, hID, hCI, hTrace, hK, hSD,
    _, hSolS, hChartSol, hRelative, hRadiusChart, hC₀, hFirst, source, z, hz, hSourceDomain, hSourceI, _,
    hSourceRadius, _, hCorrected⟩ := hConeExist V₀ hV₀ Ωb rb φb hBackground hCenter ε hεE
  have hK' : kM uIn t (vCurveEps c Λ ε (uEps ε)) ⊆ dev.domain := hK
  have hDom' : I ∪ S = kM uIn t (vCurveEps c Λ ε (uEps ε)) := hD.trans (congrArg (kM uIn t) hXEq.symm)
  obtain ⟨hDEq, hSol, hCenterD⟩ := firstStrip_frozenPhysicalData dev hK' hDom'
    (hIEq.symm ▸ hUI) (hIEq.symm ▸ hCI) hCenters
  have hCone (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ ε (uEps ε))) : (t,v) ∈ D := by
    change (t,v) ∈ I ∪ S
    rw [hDom']
    exact ⟨huT.le,le_rfl,hv.1,hv.2⟩
  have hSlopeTerminal := firstStrip_terminalSlope_of_source source hSol hCone
    (fun v hv => hSourceRadius (by
      rw [← hIEq]
      exact hTerminal v (hCone v hv)))
  have hSlope : ∀ p ∈ D, 0 < partialV D dev.radius p := by
    change ∀ p ∈ I ∪ S, 0 < partialV (I ∪ S) dev.radius p
    change ∀ v ∈ Icc t (vCurveEps c Λ ε (uEps ε)),
      0 < partialV (I ∪ S) dev.radius (t,v) at hSlopeTerminal
    rw [hDom'] at hSol hCenterD hSlopeTerminal ⊢
    exact firstStrip_frozenPhysicalSlope hΛ hSol hCenterD hSlopeTerminal
  have hdle : d ≤ b0c n :=
    mul_le_of_le_one_left (b0Par_c_pos n hn).le (by linarith only [hε.1])
  let b := 1 - d ^ 2
  have hb : 0 < b := by
    have hdSq := pow_le_pow_left₀ hd.le hdle 2
    exact sub_pos.mpr (hdSq.trans_lt (b0Par_c_sq_mem n hn).1.2)
  have hbm : 1 / (2 * m) = b := by dsimp only [m, b]; field_simp
  have hNegS : ∀ p ∈ RrChainC.firstStrip c Λ uIn ε, p.2 < 0 :=
    fun p hp => (hSEq.symm ▸ hp : p ∈ S).2.2.2.trans_lt hX
  have hSubS : RrChainC.firstStrip c Λ uIn ε ⊆ D := fun p hp => Or.inr (hSEq.symm ▸ hp)
  refine ⟨dev.lapse,dev.radius,dev.scalar,huT,source.hab,hDom',hSol,hCenterD,fun v hv => hTrace v (hIEq ▸ hTerminal v hv),hSlope,?_⟩
  · intro H₀ seam H Vhat p hp j hj₁ hj x W Dr
    let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let Vend := firstStripPowerV c ε (epsilonSeam c Λ ε)
    let A := fun v => ε * (2-ε) * Real.log (2 * partialV source.domain source.radius (t,v))
    let Hs := fun Z => if seam < Z then A (outgoingPowerInverse m Z)
      else A (outgoingPowerInverse m seam)
    have hpS := hSEq ▸ hp
    have hq := mem_image_of_mem F hpS
    obtain ⟨_,hJ,_,_,_,_,_,_,_,_,_,_,_,_,_,hJets,_,_,_⟩ := hCorrected
    have hRead := hJets (F p) hq j hj₁ hj
    have hTraceSrc := firstStrip_terminalSourceRadius_eq (r := dev.radius)
      (rb := rb ∘ toUV n) source hSourceI hSourceRadius (fun v hv => (hTrace v hv).1)
    have hFv : firstStripPowerV c ε p.2 = (F p).2 := by
      change -|p.2|^(1/(2*m)) = -(-p.2)^b
      rw [hbm,abs_of_neg (hNegS p hpS)]
    have hupper : (F p).2 ≤ Vend := (hJ hq).2
    have hWeight : renormalizedV Hs Vend (F p).2 = Vhat p.2 := by
      change _ = renormalizedV H Vend (firstStripPowerV c ε p.2)
      rw [hFv]
      exact firstStrip_bondiChart_eq hupper (firstStrip_outgoingAnomaly_eq hn hΛ hV₀
        ⟨hε.1,hε1⟩ hBackground source hSourceDomain hTraceSrc)
    have hi : D ⊆ closure (interior D) := by
      change I ∪ S ⊆ closure (interior (I ∪ S))
      rw [hDom']
      exact Cext206.bn17_mem_closure_interior huT source.hab
    have hrpos (y : ℝ × ℝ) (hy : y ∈ RrChainC.firstStrip c Λ uIn ε) : 0 < dev.radius y := by
      have hy' := hSEq.symm ▸ hy
      have hyu : y.1 < 0 := hy'.2.1.trans_lt ht
      have habs : |y.1| ≤ Ur := by
        rw [abs_of_neg hyu]
        exact (neg_le.mp (hu.1.trans hy'.1)).trans
          ((min_le_right _ _).trans (min_le_right _ _))
      obtain ⟨_,_,_,_,hr,hru⟩ := hRelative y hy
      exact (div_pos (abs_pos.mpr hyu.ne) (by norm_num)).trans_le
        (hRadius (abs_pos.mpr hyu.ne) habs (sq_nonneg d) hr hru).1
    exact firstStrip_transferBondiBound hb hNegS hSubS hSolS hSol hi hrpos hSlope hpS hj hWeight hRead

private theorem bondiIterateEq {D : Set (ℝ × ℝ)} {r r' f g : ℝ × ℝ → ℝ}
    (hr : EqOn r r' D) (hf : EqOn f g D) (j : ℕ) :
    EqOn ((BdBondi.radial D r)^[j] f) ((BdBondi.radial D r')^[j] g) D := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    intro p hp
    simp only [Function.iterate_succ_apply',BdBondi.radial,Calc.partialV_congr ih hp,
      Calc.partialV_congr hr hp]

/-- Prop. 6.4, L.2614. All four weighted Bondi families hold on any mixed
solution with the frozen centre and terminal data, with constants before the cone. -/
theorem firstStrip_prescribedBondiBounds_of_riiE1E
    (hExist : Skel.RIIE1_E)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ B₃ > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
        HasCenterData (b0D uIn) (phiCenterLog (b0c n))
          (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
        ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
          let c := b0c n
          let t := uEpsVal ε
          let d := (1 - ε) * c
          let m := 1 / (2 * (1 - d ^ 2))
          let I := regionIEpsSet c Λ uIn ε
          let S := regionIIEpsS1Set c Λ uIn ε
          let D := I ∪ S
          ∀ Ω r φ : ℝ × ℝ → ℝ,
            IsDoubleNullSolution 3 Λ D Ω r φ →
            HasCenterData D (phiCenterLog d) Ω r φ →
            (∀ v, (t,v) ∈ D →
              r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-ε)*φb (toUV n (t,v))) →
            (let H₀ := fun v => ε * (2 - ε) * Real.log
                (2 * partialV (b0D uIn) (rb ∘ toUV n) (uEps ε,v))
             let seam := firstStripPowerV c ε (uEps ε)
             let H := fun W => if seam < W then H₀ (outgoingPowerInverse m W)
               else H₀ (outgoingPowerInverse m seam)
             let Vhat := firstStripChart c Λ ε H true
             ∀ p ∈ S, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
               let x := |p.1|
               let W := |Vhat p.2|^(1/2:ℝ) * x^(-20:ℝ)
               let Dr := BdBondi.radial D r
               |((Dr^[j]) (Gt36.bondiGamma D Ω r)) p| ≤ B₃ * (x^(-2-(j:ℝ)) + W) ∧
               |((Dr^[j]) (Gt36.bondiGammabar D r)) p| ≤ B₃ * (x^(-(j:ℝ)) + W) ∧
               |((Dr^[j]) φ) p| ≤ B₃ * (x^(-(j:ℝ)) + W) ∧
               |((Dr^[j]) (partialU D φ)) p| ≤ B₃ * (x^(-1-(j:ℝ)) + W)) := by
  obtain ⟨U,hU,e,he,B,hB,H⟩ := firstStrip_attainedBondiBounds_of_riiE1E hExist n hn Λ hΛ
  refine ⟨U,hU,e,he,B,hB,?_⟩
  intro a ha V₀ hV Ωb rb φb hs hc ε hε c t d m I S D Ω r φ hsol hcen htr
  obtain ⟨O,R,F,hat,htw,hK,hsol',hcen',htr',hpos,H'⟩ :=
    H a ha V₀ hV Ωb rb φb hs hc ε hε
  obtain ⟨hO,hR,hF⟩ := firstStrip_mixedSolution_eq hΛ hat htw hK hsol hsol' hcen hcen'
    (fun v hv => ⟨(htr v hv).1.trans (htr' v hv).1.symm,(htr v hv).2.trans (htr' v hv).2.symm⟩) hpos
  have hγ : EqOn (Gt36.bondiGamma D Ω r) (Gt36.bondiGamma D O R) D :=
    fun _ hp => congrArg₂ (· / ·) (hO hp) (Calc.partialV_congr hR hp)
  have hbar : EqOn (Gt36.bondiGammabar D r) (Gt36.bondiGammabar D R) D :=
    fun _ hp => congrArg ((-2:ℝ)*·) (Calc.partialU_congr hR hp)
  have hN : EqOn (partialU D φ) (partialU D F) D := fun _ hp => Calc.partialU_congr hF hp
  intro H₀ seam Hhat Vhat p hp j hj₁ hj x W Dr
  have hpD : p ∈ D := Or.inr hp
  dsimp only [Dr]
  rw [bondiIterateEq hR hγ j hpD,bondiIterateEq hR hbar j hpD,
    bondiIterateEq hR hF j hpD,bondiIterateEq hR hN j hpD]
  exact H' p hp j hj₁ hj

end CriticalCollapse.Cond
