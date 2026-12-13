module

public import CriticalCollapse.Proofs.Prio11.StripCornerChart
public import CriticalCollapse.Proofs.P66ExtB.AttainedCornerJets
public import CriticalCollapse.Proofs.P66ExtB.CommonDataFromJacobian
public import CriticalCollapse.Proofs.P66ExtB.PrescribedWithConstructedJacobian
public import CriticalCollapse.Proofs.Prio11.LandedBackground
public import CriticalCollapse.Proofs.BnChainA.PrescribedSecondStripSlope
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility
public import CriticalCollapse.Proofs.Phia285.TraceExport
public import CriticalCollapse.Proofs.B0ChainA.InteriorSelected
public import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
public import CriticalCollapse.Proofs.RiiOwnerB.DuPhiSource

set_option autoImplicit false

@[expose] public section

namespace CriticalCollapse.Prio11

open Set B0 B0x287 B0ChainB DoubleNull Elem Geom NCData P51x289
open GammaCe RrChainC RrChainD Rrx294 P66ExtB BnChainA Gcc258 LocRi191

/-- Closed-strip part of P66-CORNER (P66-BOOTSTRAP L421–432). The
physical strip obtained by the prescribed-data dispersion proof gives the
closed solution and its three actual cone traces in the P66 chart.
The matching-curve estimates come from the landed Region I proof on the
same background. -/
theorem p66Corner_closedStripOfStandingBackground
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (C_H : ℝ) (hCH : 1 ≤ C_H)
    (η : ℝ) (hη : 0 < η) (hηn : η ≤ 1/(4*(n : ℝ))) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U > 0, ∃ Vstar > 0, ∀ uIn V0 : ℝ,
      uIn < 0 → |uIn| ≤ U → 0 < V0 → V0 ≤ Vstar →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
          φ (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
          partialV (b0P n uIn V0) r (u,b0VGamma n u)/
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
      ∀ (B : ExteriorBackground 3 n Λ κ C_H uIn) (F₀ : ExteriorAuxiliaryFamily B V0),
        localCkLimit 3 uIn V0 F₀.lapse Ω →
        localCkLimit 4 uIn V0 F₀.radius r →
        localCkLimit 3 uIn V0 F₀.scalar φ →
      ∃ e > 0, ∀ eps ∈ Ioo (0 : ℝ) e, uIn < uEps eps →
        let b := uEps eps
        let q := b0c n^2
        let x := epsilonVSeam n (b0c n) Λ eps
        let γ := fun z => Ω (b,z)/derivWithin (fun t => r (b,t)) (Icc x V0) z
        let F := fun z => ∫ t in (0 : ℝ)..z, (2*|b|^q/γ t)^(eps*(2-eps))
        let V := Function.invFunOn F (Icc x V0)
        let N := Icc uIn b ×ˢ Icc (F x) 0
        ∃ Ωw rw φw : ℝ × ℝ → ℝ,
          F x < 0 ∧ 0 < F V0 ∧ IsDoubleNullSolution 3 Λ N Ωw rw φw ∧
          (∀ p ∈ N, 0 < rw p) ∧
          (∀ z ∈ Icc (F x) 0,
            φw (b,z) = (1-eps)*φ (b,V z) ∧
            Real.log (Ωw (b,z)) = -eps*q*(2-eps)*Real.log |b|+Real.log (Ω (b,V z)) ∧
            rw (b,z) = r (b,V z)) ∧
          (∃ vStar ∈ Ioo (epsilonSeam (b0c n) Λ eps) 0,
            ∃ O R P G : ℝ → ℝ,
            O b = 1 ∧
            (∀ z ∈ Icc (b0VGamma n b) V0, R z = r (b,z) ∧ P z = (1-eps)*φ (b,z)) ∧
            (∀ z ∈ Ico (b0VGamma n b) 0,
              G z = 2*(n:ℝ)*|z|^((2*n-1:ℕ):ℝ)*O (inverseOutgoingChart n z)) ∧
            let H := bnc01CommonCoordinate n vStar
            let X := H V0
            let invH := Function.invFunOn H (Icc (b0VGamma n b) V0)
            let XL := fun z => (R (invH z), Real.log (derivWithin invH (Icc b X) z*G (invH z)), P (invH z))
            let α := phiCenterLog (cEps (b0c n) eps)
            ∃ d : BackwardDevelopment 3 Λ (kM uIn b X) (dataM uIn b X)
              centerLine α (fun p => Real.exp (mixedDatum b α XL p).2.1)
              (fun p => (mixedDatum b α XL p).1) (fun p => (mixedDatum b α XL p).2.2),
              IsMaximalBackwardDevelopment d ∧
              ∀ p ∈ N,
                (p.1,H (V p.2)) ∈ d.domain ∧
                Ωw p = d.lapse (p.1,H (V p.2))*derivWithin H (Icc x 0) (V p.2)*
                  derivWithin V (Icc (F x) (F V0)) p.2 ∧
                rw p = d.radius (p.1,H (V p.2)) ∧ φw p = d.scalar (p.1,H (V p.2))) := by
  intro κ
  have hc := Phia285.canonicalParameter_bounds hn (b0c_sq_eq n hn)
  let A := Phia285.sourceCurveDataConstant Λ hΛ (b0c n) hc.1 hc.2.1
  have hA : 0 < A := Phia285.sourceCurveDataConstant_pos Λ hΛ (b0c n) hc.1 hc.2.1
  obtain ⟨UI,hUI,HI⟩ := Phia285.sourceCurveDataConstant_bounds Λ hΛ (b0c n) hc.1 hc.2.1
  obtain ⟨UG,hUG,_,HG⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  obtain ⟨UD,hUD,_,_,_,_,HD⟩ := bnasmC0_prescribed_secondStrip_slope n hn Λ η A hΛ hη hηn hA
  obtain ⟨UE,VE,CE,hUE,hVE,hCE,HE⟩ := p66_sourceBackgroundCharts n hn Λ hΛ C_H hCH
  have hκ : 0 < κ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  have hα := (b0Par_two_sub_alpha n hn).2.1
  have hCEpos : 0 < CE := zero_lt_one.trans_le hCE
  let UP := min (1/2 : ℝ) ((κ/(4*CE))^(1/(2-b0alpha n)))
  have hUP : 0 < UP := lt_min (by norm_num)
    (Real.rpow_pos_of_pos (div_pos hκ (by positivity)) _)
  let U := min (min (UD/2) UI) (min UG (min UE UP))
  refine ⟨U,lt_min (lt_min (half_pos hUD) hUI) (lt_min hUG (lt_min hUE hUP)),
    min 1 VE,lt_min one_pos hVE,?_⟩
  intro uIn V0 hu hU hV hWidth Ω r φ hBg B F₀ hΩ hr hφ
  have hUL : U ≤ min (UD/2) UI := min_le_left _ _
  have hUR : U ≤ min UG (min UE UP) := min_le_right _ _
  have hUER : U ≤ min UE UP := hUR.trans (min_le_right _ _)
  have huD : uIn ∈ Ioo (-UD) 0 := by
    refine ⟨?_,hu⟩
    have h := hU.trans (hUL.trans (min_le_left (UD/2) UI))
    linarith only [neg_abs_le uIn,h,hUD]
  obtain ⟨e,he,HD⟩ := HD uIn huD V0 ⟨hV,hWidth.trans (min_le_left _ _)⟩
  obtain ⟨_,_,_,_,_,_,_,hRows,_⟩ :=
    HE uIn V0 1 hu (hU.trans (hUER.trans (min_le_left _ _)))
      hV (hWidth.trans (min_le_right _ _)) one_pos Ω r φ hBg B F₀ hΩ hr hφ
  have hFromRows := exteriorPositivity_from_source_rows hCEpos hκ hα uIn V0 r φ Ω
    hRows uIn ⟨le_rfl,hu⟩ (hU.trans (hUER.trans (min_le_right _ _)))
  have hRegion : regionExt uIn V0 = Ico uIn 0 ×ˢ Icc 0 V0 := by
    ext p
    simp [regionExt,and_assoc]
  have hExt : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2) := by
    rw [hRegion]
    exact hFromRows
  obtain ⟨hPaper,hCenter⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu hV hBg
  have huI : uIn ∈ Ico (-UI) 0 :=
    ⟨neg_le_of_abs_le (hU.trans (hUL.trans (min_le_right _ _))),hu⟩
  have hGap := HG uIn (hU.trans (hUR.trans (min_le_left _ _)))
  obtain ⟨hRegI,_,_⟩ := B0ChainA.glue_physical_domains hΛ hu hGap
  have hRI := B0in286.b0RegionI_eq_regionI hn Λ uIn
  have hSub : regionI (b0c n) Λ uIn ⊆ b0D uIn := by
    rw [← hRI,← B0.regionI_union_regionII hΛ (B0ChainA.glue_curve_gap hΛ hu hGap)]
    exact subset_union_left
  have hDiff : UniqueDiffOn ℝ (regionI (b0c n) Λ uIn) := hRI ▸ hRegI.unique
  have hTwo := hPaper 2 le_rfl
  have hCurve := HI uIn huI _ _ _ (Model2.isDoubleNullSolution_mono hTwo hSub hDiff)
    (RiiOwnerB.centerData_restrict hTwo hDiff hSub hCenter)
  refine ⟨e,he,?_⟩
  intro eps heps hb b q x γ F V N
  obtain ⟨vStar,hvStar,O,R,P,G,hO,hRP,hG,d,hMax,_,hCover,
    I,E,Ωp,rp,φp,_,_,_,_,_,hEΩ,hEr,hEφ,hOut,hLink,hSol,_,hEst⟩ :=
    HD κ Ω r φ hBg hExt hCenter hCurve eps heps
  have hx : x < 0 := b0Vchart_neg E.hvC.2
  have hData (z : ℝ) (_ : z ∈ Icc x V0) :
      E.OmegaSq (b,z) = Ω (b,z) ∧ E.radius (b,z) = r (b,z) ∧ E.phi (b,z) = φ (b,z) := by
    rw [hEΩ,hEr,hEφ]
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨hLo,hHi,hChart,hTrace⟩ := p66Corner_stripChartIdentification (q := q) E hx hV hData
  let w := tildeV eps q |b| (fun z => E.OmegaSq (b,z)/partialV E.domain E.radius (b,z))
  let fi := Function.invFunOn w (Icc x 0)
  have hwx : w x = F x := hChart ⟨le_rfl,(hx.trans hV).le⟩
  have hN : strip2 uIn b (w x) = N := by
    rw [hwx]
    ext p
    exact ⟨fun hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩,fun hp => ⟨hp.1.1,hp.1.2,hp.2⟩⟩
  have hInv (z : ℝ) (hz : z ∈ Icc (F x) 0) : fi z ∈ Icc x 0 := by
    have hz' : z ∈ Icc (w x) 0 := by rwa [hwx]
    exact (strip2G_actualChartC4 (a := q) E hx hV.le).mapsTo_inv hz'
  refine ⟨(fun p => Ωp (p.1,fi p.2)*Real.exp (-coneLogJacobian E q (fi p.2))),
    (fun p => rp (p.1,fi p.2)),(fun p => φp (p.1,fi p.2)),hLo,hHi,
    hN ▸ (strip2G_sourceChartSolution (a := q) E hb hx hV.le hSol).1,?_,?_,?_⟩
  · intro p hp
    have hmem : (p.1,fi p.2) ∈ strip2 uIn b x := ⟨hp.1.1,hp.1.2,hInv _ hp.2⟩
    exact (hEst _ hmem).1
  · intro z hz
    obtain ⟨hl,hr,hp⟩ := hOut (fi z) (hInv z hz)
    obtain ⟨_,hJ,hr',hp',hl'⟩ := hTrace z hz
    change φp (b,fi z) = _ ∧
      Real.log (Ωp (b,fi z)*Real.exp (-coneLogJacobian E q (fi z))) = _ ∧ rp (b,fi z) = _
    rw [hl,hr,hp,hJ]
    exact ⟨hp',hl',hr'⟩
  · refine ⟨vStar,hvStar,O,R,P,G,hO,hRP,hG,d,hMax,?_⟩
    intro p hp
    obtain ⟨hI,hJ,_,_,_⟩ := hTrace p.2 hp.2
    have hmem : (p.1,fi p.2) ∈ strip2 uIn b x := ⟨hp.1.1,hp.1.2,hInv _ hp.2⟩
    let H := bnc01CommonCoordinate n vStar
    have hI' : fi p.2 = V p.2 := hI
    have hJ' : Real.exp (-coneLogJacobian E q (fi p.2)) =
        derivWithin V (Icc (F x) (F V0)) p.2 := hJ
    obtain ⟨hOphys,hRphys,hPphys⟩ := hLink _ hmem
    change Ωp (p.1,fi p.2) = d.lapse (p.1,H (fi p.2))*
      derivWithin H (Icc x 0) (fi p.2) at hOphys
    change rp (p.1,fi p.2) = d.radius (p.1,H (fi p.2)) at hRphys
    change φp (p.1,fi p.2) = d.scalar (p.1,H (fi p.2)) at hPphys
    refine ⟨?_,?_,?_,?_⟩
    · change (p.1,H (V p.2)) ∈ d.domain
      rw [← hI']
      exact hCover _ hmem
    · change Ωp (p.1,fi p.2)*Real.exp (-coneLogJacobian E q (fi p.2)) =
        d.lapse (p.1,H (V p.2))*derivWithin H (Icc x 0) (V p.2)*
          derivWithin V (Icc (F x) (F V0)) p.2
      rw [hOphys,hJ',hI']
    · change rp (p.1,fi p.2) = d.radius (p.1,H (V p.2))
      rw [hRphys,hI']
    · change φp (p.1,fi p.2) = d.scalar (p.1,H (V p.2))
      rw [hPphys,hI']


/-- Graph node P66-CORNER (P66-BOOTSTRAP L421–432).
Construct the actual closed strip from the prescribed cone and derive
its corner jets, the transported seam jets and all three Taylor bounds. -/
theorem p66Corner_source (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U_E V_E CE : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ CE ∧
    ∀ (a V₀ ε₀ : ℝ), a < 0 → |a| ≤ U_E → 0 < V₀ → V₀ ≤ V_E → 0 < ε₀ →
    ∀ (Ω r φ : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
       (∀ k : ℕ,
         ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
         ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
         ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
       ∀ u ∈ Ico a 0,
         r (u,b0VGamma n u) = 0 ∧
         hawkingMass Λ (b0P n a V₀) Ω r (u,b0VGamma n u) = 0 ∧
         φ (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
         partialV (b0P n a V₀) r (u,b0VGamma n u) /
           (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
    ∀ (B : ExteriorBackground 3 n Λ κ C_H a) (F₀ : ExteriorAuxiliaryFamily B V₀),
      localCkLimit 3 a V₀ F₀.lapse Ω →
      localCkLimit 4 a V₀ F₀.radius r →
      localCkLimit 3 a V₀ F₀.scalar φ →
    ∃ ε₁ > 0, ε₁ ≤ ε₀ ∧
    let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
    let oldS := fun ε => Icc (vneg ε) V₀
    let γ := fun ε v => Ω (Elem.uEps ε,v)/derivWithin (fun v => r (Elem.uEps ε,v)) (oldS ε) v
    let F := fun ε v => ∫ t in (0 : ℝ)..v, (2*|Elem.uEps ε|^(Elem.b0c n^2)/γ ε t)^(ε*(2-ε))
    let lo := fun ε => F ε (vneg ε)
    let W := fun ε => F ε V₀
    let V := fun ε => Function.invFunOn (F ε) (oldS ε)
    let dφ := fun ε w => (1-ε)*φ (Elem.uEps ε,V ε w)
    let dω := fun ε w => -ε*(Elem.b0c n^2)*(2-ε)*Real.log |Elem.uEps ε|+Real.log (Ω (Elem.uEps ε,V ε w))
    let dr := fun ε w => r (Elem.uEps ε,V ε w)
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      let b := Elem.uEps ε
      let Nε := Icc a b ×ˢ Icc (lo ε) 0
      let CL := 5*(38*(128*(max (max CE (4/κ)) 1)^2)^3*(max (max CE (4/κ)) 1)^4)^3*CE
      ∃ Ωε rε φε : ℝ × ℝ → ℝ,
      a < b ∧ ε < ε₁ ∧ lo ε < 0 ∧ 0 < W ε ∧
      IsDoubleNullSolution 3 Λ Nε Ωε rε φε ∧
      (∀ p ∈ Nε, 0 < rε p) ∧
      (∀ w ∈ Icc (lo ε) 0,
        φε (b,w) = dφ ε w ∧ Real.log (Ωε (b,w)) = dω ε w ∧ rε (b,w) = dr ε w) ∧
      (∃ vStar ∈ Ioo (epsilonSeam (b0c n) Λ ε) 0,
        ∃ O R P G : ℝ → ℝ,
        O b = 1 ∧
        (∀ z ∈ Icc (b0VGamma n b) V₀, R z = r (b,z) ∧ P z = (1-ε)*φ (b,z)) ∧
        (∀ z ∈ Ico (b0VGamma n b) 0,
          G z = 2*(n:ℝ)*|z|^((2*n-1:ℕ):ℝ)*O (inverseOutgoingChart n z)) ∧
        let H := bnc01CommonCoordinate n vStar
        let X := H V₀
        let invH := Function.invFunOn H (Icc (b0VGamma n b) V₀)
        let XL := fun z => (R (invH z), Real.log (derivWithin invH (Icc b X) z*G (invH z)), P (invH z))
        let α := phiCenterLog (cEps (b0c n) ε)
        ∃ d : BackwardDevelopment 3 Λ (kM a b X) (dataM a b X)
          centerLine α (fun p => Real.exp (mixedDatum b α XL p).2.1)
          (fun p => (mixedDatum b α XL p).1) (fun p => (mixedDatum b α XL p).2.2),
          IsMaximalBackwardDevelopment d ∧
          ∀ p ∈ Nε,
            (p.1,H (V ε p.2)) ∈ d.domain ∧
            Ωε p = d.lapse (p.1,H (V ε p.2))*derivWithin H (Icc (vneg ε) 0) (V ε p.2)*
              derivWithin (V ε) (Icc (lo ε) (W ε)) p.2 ∧
            rε p = d.radius (p.1,H (V ε p.2)) ∧ φε p = d.scalar (p.1,H (V ε p.2))) ∧
      (∀ j ≤ 3, ((partialV Nε)^[j] φε) (b,0) = iteratedDerivWithin j (dφ ε) (Icc 0 (W ε)) 0) ∧
      (∀ j ≤ 3, ((partialV Nε)^[j] (fun p => Real.log (Ωε p))) (b,0) =
        iteratedDerivWithin j (dω ε) (Icc 0 (W ε)) 0) ∧
      (∀ j ≤ 4, ((partialV Nε)^[j] rε) (b,0) = iteratedDerivWithin j (dr ε) (Icc 0 (W ε)) 0) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ 3 → ∀ Ωpos rpos φpos : ℝ × ℝ → ℝ,
        let P := Icc a b ×ˢ Icc 0 (W ε)
        IsDoubleNullSolution k Λ P Ωpos rpos φpos →
        (∀ p ∈ P, 0 < rpos p) →
        (∀ w ∈ Icc 0 (W ε),
          φpos (b,w) = dφ ε w ∧ Real.log (Ωpos (b,w)) = dω ε w ∧ rpos (b,w) = dr ε w) →
        (∀ u ∈ Icc a b,
          Ωpos (u,0) = Ωε (u,0) ∧ rpos (u,0) = rε (u,0) ∧ φpos (u,0) = φε (u,0)) →
        ∀ u ∈ Icc a b,
          (∀ j ≤ k, ((partialV P)^[j] φpos) (u,0) = ((partialV Nε)^[j] φε) (u,0)) ∧
          (∀ j ≤ k, ((partialV P)^[j] (fun p => Real.log (Ωpos p))) (u,0) =
            ((partialV Nε)^[j] (fun p => Real.log (Ωε p))) (u,0)) ∧
          (∀ j ≤ k+1, ((partialV P)^[j] rpos) (u,0) = ((partialV Nε)^[j] rε) (u,0))) ∧
      (let ψ := exteriorPsi (dφ ε) (fun j => ((partialV Nε)^[j] φε) (b,0))
        ∀ w ∈ Icc 0 (W ε),
          |ψ w| ≤ CL*w^3*|b|^(3*((Elem.b0c n^2)+1)) ∧
          |derivWithin ψ (Icc 0 (W ε)) w| ≤ CL*w^2*|b|^(3*((Elem.b0c n^2)+1)) ∧
          |iteratedDerivWithin 2 ψ (Icc 0 (W ε)) w| ≤ CL*w*|b|^(3*((Elem.b0c n^2)+1))) := by
  intro κ
  have hκ : 0 < κ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  have hq := sq_nonneg (b0c n)
  have hq1 := (b0Par_c_sq_mem n hn).1.2.le
  have hα := (b0Par_two_sub_alpha n hn).2.1
  obtain ⟨UB,VB,CE,hUB,hVB,hCE,hBackground⟩ := p66_sourceBackgroundCharts n hn Λ hΛ C_H hCH
  obtain ⟨UT,hUT,hResult⟩ := p66Trans_prescribed_with_constructed_jacobian hCE hκ hq hq1 hα
  let η := 1/(4*(n : ℝ))
  have hη : 0 < η := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    dsimp [η]
    positivity
  obtain ⟨UG,hUG,VG,hVG,hRG⟩ :=
    p66Corner_closedStripOfStandingBackground n hn Λ hΛ C_H hCH η hη le_rfl
  let U := min (min UB UT) UG
  refine ⟨U,min VB VG,CE,lt_min (lt_min hUB hUT.1) hUG,lt_min hVB hVG,hCE,?_⟩
  intro a V₀ ε₀ ha haU hV₀ hV₀E hε₀ Ω r φ hSol B F₀ hΩ hr hφ
  obtain ⟨ε₁,hε₁,hε₁₀,hPos,hBg,hDomain,hSlope,hRows,hMatch⟩ :=
    hBackground a V₀ ε₀ ha (haU.trans ((min_le_left _ _).trans (min_le_left _ _)))
      hV₀ (hV₀E.trans (min_le_left _ _)) hε₀
      Ω r φ hSol B F₀ hΩ hr hφ
  refine ⟨ε₁,hε₁,hε₁₀,?_⟩
  intro vneg oldS γ F lo W V dφ dω dr
  obtain ⟨eG,heG,hRG⟩ := hRG a V₀ ha (haU.trans (min_le_right _ _))
    hV₀ (hV₀E.trans (min_le_right _ _)) Ω r φ hSol B F₀ hΩ hr hφ
  let N := fun ε => Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0
  let D := Ico a (0 : ℝ) ×ˢ Icc 0 V₀
  let M := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
  obtain ⟨dJ,hdJ,hJac⟩ := p66Jac_from_background_rows hCE hκ hq hq1 hα
    a V₀ ε₁ Λ ha hV₀ hε₁ Ω r φ vneg M hPos hBg hDomain hSlope hRows hMatch
  obtain ⟨dT,hdT,hTrans⟩ := hResult a V₀ ε₁ Λ ha (haU.trans ((min_le_left _ _).trans (min_le_right _ _)))
    hV₀ hε₁ Ω r φ vneg M hPos hBg hDomain hSlope hRows hMatch
  obtain ⟨dC,hdC,hCut⟩ := cutoff_uniform_threshold (abs_pos.mpr ha.ne) hε₁
  let θ := min dJ dC
  have hθ : 0 < θ := lt_min hdJ hdC.1
  have heJ {ε : ℝ} (he : ε ∈ Ioo 0 θ) : ε ∈ Ioo 0 dJ :=
    ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have he₁ {ε : ℝ} (he : ε ∈ Ioo 0 θ) : ε ∈ Ioo 0 ε₁ :=
    (hCut ε ⟨he.1,he.2.trans_le (min_le_right _ _)⟩).1
  have hab {ε : ℝ} (he : ε ∈ Ioo 0 θ) : a < Elem.uEps ε := by
    have hh := (hCut ε ⟨he.1,he.2.trans_le (min_le_right _ _)⟩).2.2
    rw [abs_of_neg (Elem.uEps_neg he.1),abs_of_neg ha] at hh
    linarith
  have hNeg {ε : ℝ} (he : ε ∈ Ioo 0 θ) :=
    Model2.isDoubleNullSolution_mono hBg (hDomain ε (he₁ he)).2
      ((uniqueDiffOn_Icc (hab he)).prod (uniqueDiffOn_Icc (hDomain ε (he₁ he)).1))
  have hLocalMatch : ∀ ε ∈ Ioo 0 θ, ∀ u ∈ Icc a (Elem.uEps ε),
      (∀ j ≤ 3, ((partialV D)^[j] φ) (u,0) = ((partialV (N ε))^[j] φ) (u,0)) ∧
      (∀ j ≤ 3, ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0) =
        ((partialV (N ε))^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ 4, ((partialV D)^[j] r) (u,0) = ((partialV (N ε))^[j] r) (u,0)) := by
    intro ε he u hu
    have huI : u ∈ Ico a 0 := ⟨hu.1,hu.2.trans_lt (Elem.uEps_neg he.1)⟩
    obtain ⟨hlo₀,hSub⟩ := hDomain ε (he₁ he)
    have hp : (u,0) ∈ N ε := ⟨hu,hlo₀.le,le_rfl⟩
    have hQ : UniqueDiffOn ℝ (N ε) := (hNeg he).2.1
    have hω : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) M :=
      hBg.2.2.1.log (fun p hp => (hBg.2.2.2.2.2.1 p hp).ne')
    obtain ⟨_,_,_,hφ,hωj,hr⟩ := hMatch u huI
    exact ⟨fun j hj => (hφ j hj).trans
        (Ren227.iterate_partialV_subset hSub hQ hBg.2.1 hBg.2.2.2.2.1 hj hp).symm,
      fun j hj => (hωj j hj).trans
        (Ren227.iterate_partialV_subset hSub hQ hBg.2.1 hω hj hp).symm,
      fun j hj => (hr j hj).trans
        (Ren227.iterate_partialV_subset hSub hQ hBg.2.1 hBg.2.2.2.1 hj hp).symm⟩
  obtain ⟨dD,hdD,hData⟩ := prescribedData_from_jacobian (CE := CE) (κ := κ) (q := b0c n^2)
    a V₀ θ Λ ha hV₀ hθ Ω r φ vneg hPos
    (fun ε he => (hDomain ε (he₁ he)).1) (fun _ he => hNeg he)
    (fun ε he => ⟨(hJac ε (heJ he)).1,he.2,(hJac ε (heJ he)).2.2⟩) hLocalMatch
  let δ₀ := min (min dD dT) θ
  refine ⟨min δ₀ eG,lt_min (lt_min (lt_min hdD hdT) hθ) heG,?_⟩
  intro ε hε b Nε CL
  have he : ε ∈ Ioo 0 δ₀ := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have heG' : ε ∈ Ioo 0 eG := ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  have heD : ε ∈ Ioo 0 dD :=
    ⟨he.1,(he.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)⟩
  have heT : ε ∈ Ioo 0 dT :=
    ⟨he.1,(he.2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)⟩
  have heθ : ε ∈ Ioo 0 θ := ⟨he.1,he.2.trans_le (min_le_right _ _)⟩
  have hb : a < b := hab heθ
  have he₀ := he₁ heθ
  obtain ⟨Ωε,rε,φε,_,_,hSolε,hRadius,hAttains,hLinked⟩ := hRG ε heG' hb
  obtain ⟨_,_,hlo,hW,_,_,hdφ,hdω,hdr⟩ := hData ε heD
  have hCL : 0 ≤ CL := mul_nonneg
    (mul_nonneg (by norm_num) (pow_nonneg (by positivity) 3)) (by linarith)
  have hThird : ∀ w ∈ Icc 0 (W ε),
      |iteratedDerivWithin 3 (dφ ε) (Icc 0 (W ε)) w| ≤ CL*|b|^(3*((b0c n^2)+1)) := by
    intro w hw
    exact ((hTrans ε heT).2.2.2 w hw).1 3 (by norm_num)
  obtain ⟨hCφ,hCω,hCr,hRemainder,hSeam⟩ := cornerJets_of_attained_data
    (U := b) (β := b0c n^2+1) hb hlo hW hCL hSolε
    hRadius hdφ hdω hdr hAttains hThird
  exact ⟨Ωε,rε,φε,hb,he₀.2,hlo,hW,hSolε,hRadius,hAttains,hLinked,
    hCφ,hCω,hCr,hSeam,hRemainder⟩


end CriticalCollapse.Prio11
