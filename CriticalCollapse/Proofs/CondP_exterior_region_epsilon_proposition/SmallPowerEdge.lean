module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.FirstStripSeam
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.SmallPowerSeam
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone
public import CriticalCollapse.Proofs.RrChainD.AttainedSeamGeometry
public import CriticalCollapse.Proofs.RrChainD.FirstStripBackgroundSlope
public import CriticalCollapse.Proofs.RrChainD.FiniteBackground
public import CriticalCollapse.Proofs.NonColl.CentreNormalization

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 BdFam BnChainA DoubleNull Elem GammaCe Gcc258 Geom Gt36
  LocRi191 NCData Prio10 RrChainA RrChainC RrChainD Rrx294

/-- The two second-strip differences at every paired label on the explicit
terminal range. All three cutoffs and the comparison coefficient precede the data. -/
theorem exteriorFinite_smallPowerZeroEdge (n : ℕ) (hn : 4 ≤ n) (Λ A eta : ℝ)
    (hΛ : Λ < 0) (hA : 0 < A) (heta : 0 < eta) (heta1 : eta ≤ 1) :
    ∃ C > 0, ∃ VStar > 0, ∃ U > 0, U ≤ 1 ∧ ∃ e > 0, e ≤ 1/16 ∧ ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) VStar,
      ∀ (κ : ℝ) (Ωb rb φb : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb ∧
        ∀ u ∈ Ico uIn 0,
          rb (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ωb rb (u,b0VGamma n u) = 0 ∧
          φb (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V0) rb (u,b0VGamma n u) /
            (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
      (∀ p ∈ regionExt uIn V0,
        κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rb p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)) →
      HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      HasCurveCData (b0c n) Λ uIn (regionI (b0c n) Λ uIn) A (paperLapse n Ωb)
        (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let v := epsilonSeam c Λ eps
      let vE := epsilonVSeam n c Λ eps
      ∃ (D : NonCollapsingInteriorData t eps Λ) (E : NonCollapsingExteriorData D v vE V0),
      ∃ vStar ∈ Ioo v 0, ∃ O G R P : ℝ → ℝ,
        O t = 1 ∧
        (∀ z ∈ Icc (b0VGamma n t) V0, R z = rb (t,z) ∧ P z = (1-eps)*φb (t,z)) ∧
        (∀ z ∈ Ico (b0VGamma n t) 0, G z =
          2*(n : ℝ)*|z|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n z)) ∧
        let H := bnc01CommonCoordinate n vStar
        let X := H V0
        let F := Function.invFunOn H (Icc (b0VGamma n t) V0)
        let XL := fun x => (R (F x),Real.log (derivWithin F (Icc t X) x*G (F x)),P (F x))
        let a := fun u => -((1-eps)*c)*Real.log (-u)
        ∃ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
          (fun p => Real.exp (mixedDatum t a XL p).2.1)
          (fun p => (mixedDatum t a XL p).1)
          (fun p => (mixedDatum t a XL p).2.2),
        let K := fun p : ℝ × ℝ => (p.1,H p.2)
        let S := strip2 uIn t vE
        IsMaximalBackwardDevelopment d ∧
        H vE = v ∧
        firstStrip c Λ uIn eps ⊆ d.domain ∧
        IsDoubleNullSolution 3 Λ (firstStrip c Λ uIn eps) d.lapse d.radius d.scalar ∧
        S ⊆ K ⁻¹' d.domain ∧ S ⊆ E.domainEps ∧
        (∀ p ∈ S,
          E.OmegaEpsSq p = d.lapse (K p)*derivWithin H (Icc vE 0) p.2 ∧
          E.radiusEps p = d.radius (K p) ∧ E.phiEps p = d.scalar (K p)) ∧
        D.domain = b0D uIn ∧ D.OmegaSq = paperLapse n Ωb ∧
        D.radius = (fun p => rb (toUV n p)) ∧ D.phi = (fun p => φb (toUV n p)) ∧
        E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
        let a0 := c^2
        let T := |uEps eps|
        let γ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
        let w := tildeV eps a0 T γ
        let wE := w vE
        let fi := Function.invFunOn w (Icc vE 0)
        let Dw := strip2 uIn (uEps eps) wE
        let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
        let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
        ∀ u ∈ Icc uIn t, |u|^eta ≤ eps →
          (∀ x ∈ Icc vE 0,
          |partialU Dw φw (u,w x) - (1-eps)*partialU (b0P n uIn V0) φb (u,x)| ≤
            C*eps*|u|^(1-a0*(a0+1)-eta) ∧
          |bondiGammabar Dw rw (u,w x) - bondiGammabar (b0P n uIn V0) rb (u,x)| ≤
            C*eps*|u|^(2-eta)) ∧
        |partialU Dw φw (u,0) - (1-eps)*partialU (b0P n uIn V0) φb (u,0)| ≤
          C*eps*|u|^(1-a0*(a0+1)-eta) ∧
        |bondiGammabar Dw rw (u,0) - bondiGammabar (b0P n uIn V0) rb (u,0)| ≤
          C*eps*|u|^(2-eta) := by
  obtain ⟨Uf,hUf,hUf1,ef,hef,hef16,hf⟩ :=
    exteriorFinite_zeroEdge_from_seam n hn Λ A eta hΛ hA heta.le
  obtain ⟨Us,Vs,es,B,hUs,_,hVs,hes,_,hB,small⟩ := exteriorFirstStrip_smallPowerSeam hn hΛ
  obtain ⟨Ug,hUg,eg,heg,_,geometry⟩ := strip2G_sourceSeamBetween n hn hΛ
  let U := min Uf (min Us Ug)
  let e := min ef (min es eg)
  refine ⟨B+1,by positivity,min 1 Vs,lt_min one_pos hVs,U,lt_min hUf (lt_min hUs hUg),
    (min_le_left _ _).trans hUf1,e,lt_min hef (lt_min hes heg),(min_le_left _ _).trans hef16,?_⟩
  intro uIn hu V0 hV κ Ωb rb φb hb hpos hcenter hcurve eps hε c t v vE
  have cone {z : ℝ} (h : U ≤ z) : uIn ∈ Ioo (-z) 0 := ⟨(neg_le_neg h).trans_lt hu.1,hu.2⟩
  have cut {z : ℝ} (h : e ≤ z) : eps ∈ Ioo 0 (min z (eps1 uIn)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min h le_rfl)⟩
  have huF := cone (z := Uf) (min_le_left _ _)
  have heF := cut (z := ef) (min_le_left _ _)
  have ht : uIn < t := ((bn01_between_iff hu.2 ((neg_le_neg hUf1).trans_lt huF.1) hε.1).mpr
    (hε.2.trans_le (min_le_right _ _))).1
  have he16 := (heF.2.le.trans (min_le_left _ _)).trans hef16
  have hcE : cEps c eps ≠ 0 := mul_ne_zero (by linarith) (b0Par_c_pos n hn).ne'
  have ht0 : t < 0 := uEps_neg hε.1
  obtain ⟨htv,hvc,hc0,_⟩ := geometry uIn hu.2
    (by rw [abs_of_neg hu.2]; exact (neg_le.mp (cone (z := Ug) (min_le_of_right_le (min_le_right _ _))).1.le))
    eps hε.1 ((cut (z := eg) (min_le_of_right_le (min_le_right _ _))).2.le.trans (min_le_left _ _)) ht
  have hv0 : v < 0 := hvc.trans hc0
  obtain ⟨D,E,vStar,hStar,O,G,R,P,hO,hRP,hG,d,hMax,hSeam,hCover,hSol,
    hMixed,hE,hPhys,hID,hIΩ,hIR,hIP,hED,hEΩ,hER,hEP,hProp⟩ :=
    hf uIn huF V0 ⟨hV.1,hV.2.trans (min_le_left _ _)⟩ κ Ωb rb φb hb hpos hcenter hcurve eps heF
  refine ⟨D,E,vStar,hStar,O,G,R,P,hO,hRP,hG,d,hMax,hSeam,hCover,hSol,
    hMixed,hE,hPhys,hID,hIΩ,hIR,hIP,hED,hEΩ,hER,hEP,?_⟩
  let Q := kM uIn t v
  have corner := hCover (strip2Z0_incomingInFirstStrip hΛ hcE hε.1 (u := uIn) ⟨le_rfl,ht.le⟩)
  have hsX := (d.sub corner).2.2.2
  have hQ : Q ⊆ d.domain := by
    intro p hp
    exact d.past.2 (uIn,v) corner p ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hsX⟩ ⟨hp.1,hp.2.2.2⟩
  have uq := gtContU_uniqueDiff_kM ht htv
  have sq := Model2.isDoubleNullSolution_mono d.solution hQ uq
  have center := NonColl.nonCollapsingDataDefinition_centerNormalization ht (d := d) (by
    intro z hz
    exact (differentiableAt_id.neg.log (neg_pos.mpr (hz.2.trans_lt ht0)).ne').const_mul _)
  have cq := hasCenterData_restrict (gtContU_solution_two d.solution) center hQ uq
  have hn1 : 1 ≤ n := by omega
  have trace := strip2_bncPrescribedTrace hn1 (htv.le.trans hStar.1.le) hStar.2 hV.1.le
    _ G R P d
  have tr (z : ℝ) (hz : z ∈ Icc t v) :
      d.radius (t,z) = rb (toUV n (t,z)) ∧ d.scalar (t,z) = (1-eps)*φb (toUV n (t,z)) := by
    have hzn := hz.2.trans_lt hv0
    have hzV : b0VGamma n z ∈ Icc (b0VGamma n t) V0 :=
      ⟨(b0Vchart_le_iff hn1 ht0 hzn).mpr hz.1,(b0Vchart_neg hzn).le.trans hV.1.le⟩
    obtain ⟨hr,hp⟩ := trace _ hzV
    rw [bnc01_common_centre hn1 hStar.2 (hz.2.trans hStar.1.le)] at hr hp
    exact ⟨hr.trans (hRP _ hzV).1,hp.trans (hRP _ hzV).2⟩
  have slope := strip2G_firstStripSlope_fromBackground hn hΛ ht.le htv hv0 hV.1
    ⟨hb.1,strip2_finiteBackgroundPaperJets hn hΛ hu.2 hV.1 hb.1 hb.2,hb.2⟩
    (Q := Q) (fun z hz => ⟨ht.le,le_rfl,hz⟩) (sq.2.2.2.1.differentiableOn (by decide)) (fun z hz => (tr z hz).1)
  have huS := cone (z := Us) (min_le_of_right_le (min_le_left _ _))
  have estimates := small uIn ⟨huS.1.le,huS.2⟩ V0 ⟨hV.1,hV.2.trans (min_le_right _ _)⟩ Ωb rb φb hb.1 hcenter
    eps (cut (min_le_of_right_le (min_le_left _ _))) ht htv d.lapse d.radius d.scalar sq cq
    (fun z hz => (by norm_num : (0:ℝ) < 1/2).trans_le (slope z hz)) tr
  intro a0 T γ w wE fi Dw rwφ φw u hu' hbranch
  obtain ⟨g,f⟩ := estimates u hu' eta hbranch
  have hpF := strip2Z0_incomingInFirstStrip hΛ hcE hε.1 hu'
  have hpQ : (u,v) ∈ Q := ⟨hu'.1,hu'.2,hu'.2.trans htv.le,le_rfl⟩
  have deriv {l : ℝ × ℝ → ℝ} (hl : DifferentiableOn ℝ l d.domain) :
      partialU (firstStrip c Λ uIn eps) l (u,v) = partialU Q l (u,v) :=
    (Model2.partialU_subset hCover hSol.2.1 hpF (hl _ (hCover hpF))).trans
      (Model2.partialU_subset hQ uq hpQ (hl _ (hQ hpQ))).symm
  apply hProp u hu' B
  · unfold bondiGammabar at g ⊢
    rw [deriv (d.solution.2.2.2.1.differentiableOn (by decide))]
    exact g
  · rw [deriv (d.solution.2.2.2.2.1.differentiableOn (by decide))]
    exact f

end CriticalCollapse.Cond
