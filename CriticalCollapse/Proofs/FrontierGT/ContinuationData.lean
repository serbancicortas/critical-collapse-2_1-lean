module

public import CriticalCollapse.Proofs.FrontierGT.ContinuationChart
public import CriticalCollapse.Proofs.FrontierGT.PhysicalCone
public import CriticalCollapse.Proofs.FrontierGT.MixedCone
public import CriticalCollapse.Proofs.FrontierGT.ChartTransfer
public import CriticalCollapse.Proofs.FrontierGT.TildeChart
public import CriticalCollapse.Proofs.NCData.CentreDatum
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.CentreGauge2.Centre
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility
public import CriticalCollapse.Proofs.BnChainA.LandedSourceFamilies
public import CriticalCollapse.Proofs.BnChainA.CornerFromLandedSolution
public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
public import CriticalCollapse.Proofs.MiscBGA.BackgroundCurve
public import CriticalCollapse.Proofs.Rm267.RootM
public import CriticalCollapse.Proofs.NonColl.CentreNormalization
public import CriticalCollapse.Proofs.Prio12.Strip2PrescribedCarrierFields

@[expose] public section
namespace CriticalCollapse.FrontierGT

open Set EpsChainB GammaCe B0 B0x287 Elem NCData Rrx294 DoubleNull Gcc258 Eps290 CentreExt
open MeasureTheory
open scoped ContDiff

/-- Graph node GT-CONT-DM6, with the strictly
positive density of L.551. The prescribed cone and the centre data
give (DM1)–(DM3) in the same integral-defined chart. The continuation
bounds transfer in both directions on the source chart intervals. -/
theorem gtContDm6 (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ Vstar > 0, ∃ B ≥ (1 : ℝ), ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
      ∃ epsCap > 0, ∀ (κ : ℝ) (Ω2 radius scalar : ℝ × ℝ → ℝ),
    ∀ (_hBackground :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 radius scalar ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => radius (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => scalar (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        radius (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 radius (u,b0VGamma n u) = 0 ∧
        scalar (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) radius (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2)
    (_hExterior : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) radius p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)),
    ∀ eps ∈ Ioo (0 : ℝ) epsCap,
    let c := b0c n
    let a := uEps eps
    let p := 1/(2*(n : ℝ))
    let ve := epsilonSeam c Λ eps
    let Ve := epsilonVSeam n c Λ eps
    ∀ vc ∈ Ioo (max a ve) 0, ∀ g : ℝ → ℝ,
    ContDiffOn ℝ ∞ g (Iio 0) →
    (∀ v < 0, 0 < g v) →
    (∀ v ≤ vc, g v = 1) →
    (∀ v, vc/2 ≤ v → v < 0 → g v = p*(-v)^(p-1)) →
    let h := fun v => vc + ∫ t in vc..v, g t
    let shift := h (vc/2) - b0Vchart n (vc/2)
    let ξ := fun V => if V < 0 then h (negativePowerChart p⁻¹ V) else V+shift
    let L := b0VGamma n a
    let J := Icc L V0
    let X₂ := V0 + shift
    let F := Function.invFunOn ξ J
    let A := centreDatum c eps
    let VC := b0VC n Λ a
    (∀ v ≤ vc, h v = v) ∧
    (∀ v < 0, ξ (b0Vchart n v) = h v) ∧
    (∀ V ≥ b0Vchart n (vc/2), ξ V = V+shift) ∧
    ContDiff ℝ ∞ ξ ∧ StrictMono ξ ∧
    IsIncrDiffeoOn 4 ξ F J (Icc a X₂) ∧
    (∀ V ∈ J, b0Vchart n (vc/2) ≤ V → derivWithin F (Icc a X₂) (ξ V) = 1) ∧
    (∃ lo > 0, ∃ hi > 0, ∀ v ∈ Icc vc (vc/2), lo ≤ deriv h v ∧ deriv h v ≤ hi) ∧
    ∃ O OB R P G : ℝ → ℝ,
      (∀ V ∈ J, R V = radius (a,V) ∧ P V = (1-eps)*scalar (a,V)) ∧
      (∀ V ∈ Ico L 0,
        G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
      (∀ V ∈ Icc VC V0, G V = OB V) ∧
      (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (O t))
        (interiorLapseCoefficient a eps (fun t => radius (a,b0Vchart n t))
          (fun t => scalar (a,b0Vchart n t)) v) (Ico a 0) v) ∧
      (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (OB t))
        (exteriorLapseCoefficient VC V0 eps (fun t => radius (a,t))
          (fun t => scalar (a,t)) V) (Icc VC V0) V) ∧
      (∀ V ∈ Ico VC 0, OB V =
        2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
      let XL := fun x => (R (F x),Real.log (derivWithin F (Icc a X₂) x*G (F x)),P (F x))
      (∃ η > 0, η < vc-a ∧ a+η ≤ X₂ ∧ ∃ Ω r φ : ℝ × ℝ → ℝ,
        MixedData 3 Λ uIn a X₂ η A XL Ω r φ ∧
        (∀ t ∈ Icc (a-η) a, partialU (Geom.kM (a-η) a (a+η)) r (t,t) = -1/2 ∧
          hawkingMass Λ (Geom.kM (a-η) a (a+η)) Ω r (t,t) = 0) ∧
        ∀ O₀ r₀ φ₀ : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 2 Λ (centreTriangle (a-η) a) O₀ r₀ φ₀ →
          (∀ q ∈ centreTriangle (a-η) a, q.1 < q.2 → 0 < r₀ q) →
          (∀ t ∈ Icc (a-η) a, r₀ (t,t) = 0 ∧
            partialV (centreTriangle (a-η) a) r₀ (t,t) = 1/2 ∧ O₀ (t,t) = 1 ∧ φ₀ (t,t) = A t) →
          EqOn Ω O₀ (centreTriangle (a-η) a) ∧ EqOn r r₀ (centreTriangle (a-η) a) ∧
            EqOn φ φ₀ (centreTriangle (a-η) a)) ∧
      let w := tildeV eps (c^2) |a|
        (fun V => Ω2 (a,V)/partialV (b0P n uIn V0) radius (a,V))
      (∃ κ₁ > 0, ∃ κ₂ > 0, ∀ V ∈ Icc 0 V0, derivWithin w (Icc 0 V0) V ∈ Icc κ₁ κ₂) ∧
      (∀ V ∈ Icc Ve 0, derivWithin w (Icc Ve 0) V ∈ Icc (B⁻¹*(4:ℝ)^(-(c^2+2))) (4*B)) ∧
      ∀ i : Fin 3, ∀ toXi : Bool,
        let lower := if i = 2 then L else b0VGamma n uIn
        let upper := if i = 2 then V0 else Ve
        let I := Icc lower upper
        let chart := (![negativePowerChart p⁻¹,
          negativePowerChart (1-(cEps c eps)^2) ∘ negativePowerChart p⁻¹, w] :
          Fin 3 → ℝ → ℝ) i
        let f := if toXi then chart else ξ
        let k := if toXi then ξ else chart
        ∃ C > 0, ∃ K > 0, ∀ Z ∈ I, ∀ V ∈ I, Z ≤ V →
          ∀ (r Ω c₀ M : ℝ), 0 ≤ c₀ → 0 ≤ M →
            c₀*(f V-f Z) ≤ r → Ω/derivWithin f I V ≤ M →
            (c₀*C)*(k V-k Z) ≤ r ∧ Ω/derivWithin k I V ≤ M*K := by
  obtain ⟨U₁,hU₁,physical⟩ := gtContDm6_physicalCone n hn Λ hΛ
  have hcBounds := (b0Par_c_sq_mem n hn).1
  obtain ⟨e₂,he₂,he20,U₂,hU₂,_,location⟩ :=
    MiscBGA.bgCeps_actualCurve_location (b0c n) Λ hcBounds.1 hcBounds.2 hΛ
  obtain ⟨U₃,hU₃,B,hB,comparison⟩ := RrChainC.tildeVComparability n hn Λ hΛ
  let K := (4:ℝ)^(zC (b0c n))*|Λ|^(1/(b0c n)^2)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  obtain ⟨US,hUS,_,smallSeam⟩ := MiscBGA.bgCepsB1p_uniformCutoff
    (show 0 < 8*K by positivity) (show 0 < (b0c n)^2+1 by positivity)
  let U := min (min U₁ U₂) (min U₃ US)
  refine ⟨U,lt_min (lt_min hU₁ hU₂) (lt_min hU₃ hUS),1,by norm_num,B,hB,?_⟩
  intro uIn huIn V0 hV0
  have hu₁ : uIn ∈ Ioo (-U₁) 0 :=
    ⟨(neg_le_neg ((min_le_left _ _).trans (min_le_left U₁ U₂))).trans_lt huIn.1,huIn.2⟩
  have hu₂ : uIn ∈ Ico (-U₂) 0 :=
    ⟨(neg_le_neg ((min_le_left _ _).trans (min_le_right U₁ U₂))).trans huIn.1.le,huIn.2⟩
  have hu₃ : uIn ∈ Ico (-U₃) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left U₃ US))).trans huIn.1.le,huIn.2⟩
  obtain ⟨e₁,he₁,cone⟩ := physical uIn hu₁ V0 hV0
  refine ⟨min e₁ e₂,lt_min he₁ he₂,?_⟩
  intro κ Ω2 radius scalar hBackground hExterior eps heps c a p ve Ve vc hvc g hg hgp hglo hghi
    h shift ξ L J X₂ F A VC
  have he₁' : eps ∈ Ioo (0:ℝ) e₁ := ⟨heps.1,heps.2.trans_le (min_le_left _ _)⟩
  have he₂' : eps ∈ Ioc (0:ℝ) e₂ := ⟨heps.1,heps.2.le.trans (min_le_right _ _)⟩
  obtain ⟨huA,ha,O,OB,R,P,G,hData,hO,hGneg,hGpos,hOeq,hOBeq,hOverlap,cR,cP,cG,pG,pR,ray⟩ :=
    cone κ Ω2 radius scalar hBackground hExterior eps he₁'
  have hn1 : 1 ≤ n := by omega
  have hp : 0 < p := chartExp_pos hn1
  have havc : a < vc := (le_max_left _ _).trans_lt hvc.1
  have hVeWidth : |ve| ≤ 8*K*|a|^(c^2+2) :=
    (location uIn hu₂ eps he₂' a ⟨huA.le,le_rfl⟩).2.2.2.1
  have he1 : eps < 1 := he₂'.2.trans_lt (he20.trans_lt (by norm_num))
  have hce : cEps c eps ≠ 0 := mul_ne_zero (sub_pos.mpr he1).ne' (b0Par_c_pos n hn).ne'
  have hve : ve < 0 := vCurveEps_neg c Λ eps a hΛ hce ha
  have hVe : Ve < 0 := b0Vchart_neg hve
  have hUs : |a| ≤ US := by
    have hUSc : U ≤ US := (min_le_right _ _).trans (min_le_right _ _)
    rw [abs_of_neg ha]
    linarith only [hUSc,huIn.1,huA]
  have hapos : 0 < |a| := abs_pos.mpr ha.ne
  have hsmall := smallSeam |a| hapos hUs
  have hAV : a < ve := by
    have hsplit : |a|^(c^2+2) = |a|^(c^2+1)*|a| := by
      rw [show c^2+2 = (c^2+1)+1 by ring,Real.rpow_add hapos,Real.rpow_one]
    rw [hsplit,← mul_assoc] at hVeWidth
    have hb := hVeWidth.trans (mul_le_mul_of_nonneg_right hsmall hapos.le)
    rw [abs_of_neg ha,abs_of_neg hve] at hb
    linarith only [hb,ha]
  have hLVe : L ≤ Ve := ((b0Vchart_lt_iff hn1 ha hve).mpr hAV).le
  have hLV0 : L < V0 := (b0Vchart_neg ha).trans hV0.1
  have hPower (v : ℝ) (hv : v < 0) : negativePowerChart p v = b0Vchart n v := by
    simp [negativePowerChart,b0Vchart,p,abs_of_neg hv]
  have hκ : h (vc/2)-negativePowerChart p (vc/2) = shift := by
    rw [hPower _ (by linarith [hvc.2])]
  obtain ⟨hId,hAff,hNeg,cξ,mξ,pξ,dξ,hTransition⟩ :=
    gtContDm6_positiveChart hp hvc.2 hg hgp hglo hghi
  rw [hκ] at hAff hNeg cξ mξ pξ dξ
  have hNeg' (v : ℝ) (hv : v < 0) : ξ (b0Vchart n v) = h v := by
    rw [← hPower v hv]
    exact hNeg v hv
  have hHalf : vc/2 < 0 := by linarith [hvc.2]
  have hLin (V : ℝ) (hV : b0Vchart n (vc/2) ≤ V) : ξ V = V+shift := by
    apply hAff V
    rw [hPower (vc/2) hHalf]
    exact hV
  have hVertex (v : ℝ) (hv : v ≤ vc) : ξ (b0Vchart n v) = v :=
    (hNeg' v (hv.trans_lt hvc.2)).trans (hId v hv)
  have htop : ξ V0 = X₂ := hLin V0 ((b0Vchart_neg (by linarith [hvc.2])).le.trans hV0.1.le)
  have hξWithin {l b : ℝ} (hlb : l < b) :
      ∀ V ∈ Icc l b, derivWithin ξ (Icc l b) V = deriv ξ V := fun V hV =>
    ((cξ.differentiable (by simp) V).derivWithin (uniqueDiffOn_Icc hlb V hV))
  have hChart := gtContDm6_closedChart hLV0 (cξ.of_le (by simp : (4:WithTop ℕ∞) ≤ ∞)).contDiffOn
    (fun V hV => (hξWithin hLV0 V hV).symm ▸ pξ V)
  change IsIncrDiffeoOn 4 ξ F J (Icc (ξ L) (ξ V0)) at hChart
  rw [show ξ L = a from hVertex a havc.le,htop] at hChart
  have hInvUnit : ∀ V ∈ J, b0Vchart n (vc/2) ≤ V →
      derivWithin F (Icc a X₂) (ξ V) = 1 := by
    intro V hV hAffV
    have hInv := hChart.derivWithin_inv_mul (by norm_num) hV
    have hSlope : deriv ξ V = 1 := dξ V (by rw [hPower (vc/2) hHalf]; exact hAffV)
    rw [hξWithin hLV0 V hV,hSlope,mul_one] at hInv
    exact hInv
  refine ⟨hId,hNeg',hLin,cξ,mξ,hChart,hInvUnit,hTransition,
    O,OB,R,P,G,hData,hGneg,hGpos,hOeq,hOBeq,hOverlap,?_⟩
  intro XL
  obtain ⟨hPaper,hCentre⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ huIn.2 hV0.1 hBackground
  have hDataNeg (V : ℝ) (hV : V ∈ Ico L 0) :
      R V = (fun q => radius (toUV n q)) (a,inverseOutgoingChart n V) ∧
      P V = (1-eps)*(fun q => scalar (toUV n q)) (a,inverseOutgoingChart n V) := by
    have hEq : b0Vchart n (inverseOutgoingChart n V) = V := by
      rw [inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hV.2]
    simpa only [toUV,hEq] using hData V ⟨hV.1,hV.2.le.trans hV0.1.le⟩
  obtain ⟨η,hη,hηvc,Ω,r,φ,hMixed⟩ :=
    gtContDm6_mixedCone hn hΛ huA havc hvc.2 hV0.1.le hChart hVertex
      (hPaper 3 (by norm_num)) hCentre
      (fun V hV => (hDataNeg V hV).1) (fun V hV => (hDataNeg V hV).2)
      hO hGneg cR cP cG pG pR ray
  refine ⟨⟨η,hη,hηvc,hMixed.eta_right,Ω,r,φ,hMixed,
    gtContDm6_cornerCentre hΛ hMixed⟩,?_⟩
  intro w
  have hLine : MapsTo (fun V : ℝ => (a,V)) J (b0P n uIn V0) :=
    fun V hV => ⟨huA.le,ha,hV.1,hV.2⟩
  have hΩ : ContDiffOn ℝ 3 (fun V => Ω2 (a,V)) J :=
    hBackground.1.2.2.1.comp (by fun_prop) hLine
  have hΩp (V : ℝ) (hV : V ∈ J) : 0 < Ω2 (a,V) :=
    hBackground.1.2.2.2.2.2.1 (a,V) (hLine hV)
  have hEq (V : ℝ) (hV : V ∈ J) :
      derivWithin R J V = partialV (b0P n uIn V0) radius (a,V) := by
    have hDer := trace_hasDerivWithinAt hLine
      (hBackground.1.2.2.2.1.differentiableOn (by norm_num) _ (hLine hV))
    have hh := hDer.congr (fun z hz => (hData z hz).1) (hData V hV).1
    exact hh.derivWithin (uniqueDiffOn_Icc hLV0 V hV)
  let jac := fun V => (2*|a|^(c^2)/(Ω2 (a,V)/partialV (b0P n uIn V0) radius (a,V)))^(eps*(2-eps))
  obtain ⟨cw,hwd,hwr⟩ :=
    gtContDm6_tildeCoordinate (eps := eps) (c := c) (b0Vchart_neg ha) hV0.1 ha hΩ cR hΩp pR
  have hW : EqOn w
      (tildeV eps (c^2) |a| (fun V => Ω2 (a,V)/derivWithin R J V)) J := by
    intro V hV
    unfold tildeV
    apply intervalIntegral.integral_congr
    intro z hz
    have hzJ := uIcc_subset_Icc ⟨(b0Vchart_neg ha).le,hV0.1.le⟩ hV hz
    simp only [hEq z hzJ]
  have cw' : ContDiffOn ℝ 4 w J := cw.congr hW
  have hJac (V : ℝ) (hV : V ∈ J) :
      jac V = (2*|a|^(c^2)/(Ω2 (a,V)/derivWithin R J V))^(eps*(2-eps)) := by
    simp only [jac,hEq V hV]
  have hwd' (V : ℝ) (hV : V ∈ J) : derivWithin w J V = jac V ∧ 0 < jac V := by
    rw [derivWithin_congr hW (hW hV),hJac V hV]
    exact hwd V hV
  have hwr' (l b : ℝ) (hl : L ≤ l) (hlb : l < b) (hb : b ≤ V0) (V : ℝ)
      (hV : V ∈ Icc l b) : derivWithin w (Icc l b) V = jac V := by
    have hSub : Icc l b ⊆ J := Icc_subset_Icc hl hb
    rw [derivWithin_congr (hW.mono hSub) (hW (hSub hV)),hJac V (hSub hV)]
    exact hwr l b hl hlb hb V hV
  obtain ⟨jlo,hjlo,jhi,hjhi,hj,_⟩ :=
    gtContDm6_compactJacobian hLV0 cw' (fun V hV => (hwd' V hV).1 ▸ (hwd' V hV).2)
  refine ⟨⟨jlo,hjlo,jhi,hjhi,?_⟩,?_,?_⟩
  · intro V hV
    have hVJ : V ∈ J := ⟨(b0Vchart_neg ha).le.trans hV.1,hV.2⟩
    rw [hwr' 0 V0 (b0Vchart_neg ha).le hV0.1 le_rfl V hV]
    have hb : jlo ≤ derivWithin w J V ∧ derivWithin w J V ≤ jhi := hj V hVJ
    rw [(hwd' V hVJ).1] at hb
    exact hb
  · obtain ⟨d,_,_,_⟩ := Rm267.gtContM_of_data hΛ hMixed
    have hA (t : ℝ) (ht : t ∈ Icc uIn a) : DifferentiableAt ℝ A t :=
      (differentiableAt_id.neg.log (neg_pos.mpr (ht.2.trans_lt ha)).ne').const_mul _
    have hCentreD := NonColl.nonCollapsingDataDefinition_centerNormalization huA hA d
    have hTrace (V : ℝ) (hV : V ∈ J) :
        d.radius (a,ξ V) = radius (a,V) ∧ d.scalar (a,ξ V) = (1-eps)*scalar (a,V) := by
      have hQ := hChart.mapsTo hV
      have hInv := hChart.leftInvOn hV
      have hAt : (a,ξ V) ∈ Geom.dataM uIn a X₂ := Or.inr ⟨rfl,hQ.1,hQ.2⟩
      have ha' : a = uEps eps := rfl
      refine ⟨?_,?_⟩
      · simpa only [mixedDatum,Prod.fst,ha',ite_true,hInv,(hData V hV).1] using d.data.2.1 hAt
      · simpa only [mixedDatum,Prod.fst,Prod.snd,ha',ite_true,hInv,(hData V hV).2] using d.data.2.2 hAt
    have hLocalChart : EqOn ξ (inverseOutgoingChart n) (Icc L (b0Vchart n vc)) := by
      intro V hV
      have hv0 : V < 0 := hV.2.trans_lt (b0Vchart_neg hvc.2)
      have hi : inverseOutgoingChart n V < 0 := by
        rw [inverseOutgoingChart_eq_b0vOfV]
        exact b0vOfV_neg hv0
      have hh : b0Vchart n (inverseOutgoingChart n V) = V := by
        rw [inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hv0]
      have hle := (b0Vchart_le_iff hn1 hi hvc.2).mp (hh.symm ▸ hV.2)
      simpa only [hh] using hVertex _ hle
    obtain ⟨D,E,hDD,hDO,hDR,hDP,hED,hEO,hER,hEP,_,_,_,_⟩ :=
      Prio12.strip2G_prescribedCarrierFields hn hΛ huA hAV
        ((le_max_right _ _).trans_lt hvc.1) hvc.2 hV0.1
        hBackground hExterior hLocalChart
        (fun V => ⟨(cξ.differentiable (by simp) V).hasDerivAt,pξ V⟩)
        (by
          change IsIncrDiffeoOn 4 ξ F J (Icc a (ξ V0))
          rw [htop]
          exact hChart) htop d hCentreD hTrace
    have hPowerBack (V : ℝ) (hV : V < 0) : toUV n (Eiib299.chartW n (a,V)) = (a,V) := by
      refine Prod.ext rfl ?_
      change b0Vchart n (-|V|^(2*n : ℕ)) = V
      rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
      exact b0Vchart_b0vOfV hn1 hV
    have hSameR (V : ℝ) (_ : V ∈ Icc Ve 0) (hV : V < 0) :
        E.radius (a,V) = D.radius (Eiib299.chartW n (a,V)) := by
      rw [hER,hDR,Function.comp_apply,hPowerBack V hV]
    have hSameO (V : ℝ) (_ : V ∈ Icc Ve 0) (hV : V < 0) :
        E.OmegaSq (a,V) = (2*(n:ℝ)*|V|^(2*(n:ℝ)-1))*D.OmegaSq (Eiib299.chartW n (a,V)) := by
      rw [hEO,hDO]
      unfold paperLapse
      have hV' := congrArg Prod.snd (hPowerBack V hV)
      change b0Vchart n (Eiib299.chartW n (a,V)).2 = V at hV'
      rw [hV',hPowerBack V hV]
      have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hDen : 0 < 2*(n:ℝ)*|V|^(2*(n:ℝ)-1) :=
        mul_pos (mul_pos (by norm_num) hnR) (Real.rpow_pos_of_pos (abs_pos.mpr hV.ne) _)
      exact (mul_div_cancel₀ _ hDen.ne').symm
    have hSolD : IsDoubleNullSolution 2 Λ (b0D uIn) D.OmegaSq D.radius D.phi := by
      rw [hDO,hDR,hDP]
      exact hPaper 2 le_rfl
    have hCentreD' : HasCenterData (b0D uIn) (phiCenterLog c) D.OmegaSq D.radius D.phi := by
      rw [hDO,hDR,hDP]
      exact hCentre
    have h := comparison c eps uIn V0 (b0c_sq_eq n hn) heps.1 he1 hu₃ huA.le hV0.1.le
      D E hSolD hCentreD' hSameR hSameO
    intro V hV
    have hh := h V hV
    rw [hED,hEO,hER] at hh
    exact ⟨hh.1,hh.2.1⟩
  let Jn := Icc (b0VGamma n uIn) Ve
  have hJn : b0VGamma n uIn < Ve :=
    ((b0Vchart_lt_iff hn1 huIn.2 ha).mpr huA).trans_le hLVe
  have hNegJ : Jn ⊆ Iio (0:ℝ) := fun V hV => hV.2.trans_lt hVe
  let v := negativePowerChart p⁻¹
  let Veps := negativePowerChart (1-(cEps c eps)^2) ∘ v
  have hep : 0 < 1-(cEps c eps)^2 := by
    have hle : (1-eps)^2 ≤ (1:ℝ) := by nlinarith [sq_nonneg eps,mul_pos heps.1 (sub_pos.mpr he1)]
    have hc1 := hcBounds.2
    have hce2 : (cEps c eps)^2 ≤ c^2 := by
      change ((1-eps)*c)^2 ≤ c^2
      rw [mul_pow]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (sq_nonneg c)
    linarith
  have cv : ContDiffOn ℝ 4 v Jn := (negativePowerChart_contDiffOn _ 4).mono hNegJ
  have vneg (V : ℝ) (hV : V ∈ Jn) : v V < 0 :=
    (negativePowerChart_diffeomorphism (inv_pos.mpr hp) 4).mapsTo (hNegJ hV)
  have cvE : ContDiffOn ℝ 4 Veps Jn :=
    (negativePowerChart_contDiffOn _ 4).comp cv vneg
  have pdv (V : ℝ) (hV : V ∈ Jn) : 0 < derivWithin v Jn V := by
    have hd := negativePowerChart_hasDerivAt (p := p⁻¹) (hNegJ hV)
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hJn V hV)]
    exact mul_pos (inv_pos.mpr hp) (Real.rpow_pos_of_pos (neg_pos.mpr (hNegJ hV)) _)
  have pdvE (V : ℝ) (hV : V ∈ Jn) : 0 < derivWithin Veps Jn V := by
    have hvD := (cv.differentiableOn (by norm_num) V hV).hasDerivWithinAt
    have hpow := negativePowerChart_hasDerivAt (p := 1-(cEps c eps)^2) (vneg V hV)
    have hh := hpow.comp_hasDerivWithinAt V hvD
    rw [hh.derivWithin (uniqueDiffOn_Icc hJn V hV)]
    exact mul_pos (mul_pos hep (Real.rpow_pos_of_pos (neg_pos.mpr (vneg V hV)) _)) (pdv V hV)
  have cξ₄ : ContDiff ℝ 4 ξ := cξ.of_le (by simp)
  have pξJn (V : ℝ) (hV : V ∈ Jn) : 0 < derivWithin ξ Jn V :=
    (hξWithin hJn V hV).symm ▸ pξ V
  have pξJ (V : ℝ) (hV : V ∈ J) : 0 < derivWithin ξ J V :=
    (hξWithin hLV0 V hV).symm ▸ pξ V
  have pw (V : ℝ) (hV : V ∈ J) : 0 < derivWithin w J V := by
    rw [(hwd' V hV).1]
    exact (hwd' V hV).2
  intro i toXi
  fin_cases i <;> cases toXi
  · exact gtContDm6_transfer hJn cξ₄.contDiffOn cv pξJn pdv
  · exact gtContDm6_transfer hJn cv cξ₄.contDiffOn pdv pξJn
  · exact gtContDm6_transfer hJn cξ₄.contDiffOn cvE pξJn pdvE
  · exact gtContDm6_transfer hJn cvE cξ₄.contDiffOn pdvE pξJn
  · exact gtContDm6_transfer hLV0 cξ₄.contDiffOn cw' pξJ pw
  · exact gtContDm6_transfer hLV0 cw' cξ₄.contDiffOn pw pξJ

end CriticalCollapse.FrontierGT
