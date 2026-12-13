module

public import CriticalCollapse.Proofs.Prio10.CoveredRR654Assembly
public import CriticalCollapse.Proofs.Prio10.UniformStripDispersion
public import CriticalCollapse.Proofs.RrChainD.DispersionMargins
public import CriticalCollapse.Proofs.RrChainD.GIncomingTrace
public import CriticalCollapse.Proofs.RrChainD.PhysicalIncomingZeroOrder
public import CriticalCollapse.Proofs.RrChainC.StripSourceWidth

@[expose] public section

namespace CriticalCollapse.Prio10

open Set B0 B0x287 BdBondi BdFam BnChainA DoubleNull Elem GammaCe Gcc258 Geom Gt36
  LocRi191 NCData RrChainA RrChainC RrChainD Rrx294
open scoped ContDiff

/-- The RR-65-4 assembly with the first strip and the two incoming-radius
estimates retained on the same prescribed mixed development. -/
theorem rr654_prescribed_with_seam_geometry (n : ℕ) (hn : 4 ≤ n) (Λ A : ℝ)
    (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ e > 0, e ≤ 1/16 ∧ ∃ CG ≥ (1 : ℝ), ∃ CZ ≥ (1 : ℝ), ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ (κ : ℝ) (Ωb rb φb : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ωb) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D uIn)) ∧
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
        let m := (n : ℝ)
        let T := |uEps eps|
        let γ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
        let w := tildeV eps a0 T γ
        let wE := w vE
        let fi := Function.invFunOn w (Icc vE 0)
        let Dw := strip2 uIn (uEps eps) wE
        let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
          Real.exp (-coneLogJacobian E a0 (fi p.2))
        let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
        let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
        let Lw := fun p => Real.log (Ωw p)
        (∀ p ∈ Dw, |rw p-|p.1|/2| ≤ CZ*|p.1|^(a0+2) ∧
          |partialU Dw rw p+1/2| ≤ CZ*|p.1|^(a0+1)) ∧
        IsDoubleNullSolution 3 Λ (Dw ∩ {p | p.2 < 0}) Ωw rw φw ∧
        IsDoubleNullSolution 2 Λ Dw Ωw rw φw ∧
        ContDiffOn ℝ 3 φw (Dw) ∧
          ContDiffOn ℝ 3 Lw (Dw) ∧
          ContDiffOn ℝ 4 rw (Dw) ∧
          (∀ p ∈ Dw, |partialU Dw φw p| ≤ CG*|p.1|^(-1:ℝ)) ∧
          ∀ p ∈ Dw,
            CG⁻¹*(|p.1|^(a0+2)+|p.2|^(2*m-1)) ≤ partialV (Dw) rw p ∧
            partialV (Dw) rw p ≤ CG*(|p.1|^(a0+2)+|p.2|^(2*m-1)) ∧
            CG⁻¹*(|p.1|^a0/(|p.1|^(a0+2)+|p.2|^(2*m-1))) ≤ (Ωw p / (partialV (Dw) rw p)) ∧
            (Ωw p / (partialV (Dw) rw p)) ≤ CG*(|p.1|^a0/(|p.1|^(a0+2)+|p.2|^(2*m-1))) ∧
            CG⁻¹*|p.1|^a0 ≤ Ωw p ∧ Ωw p ≤ CG*|p.1|^a0 ∧
            |partialV (Dw) φw p| ≤ CG*(|p.1|^(a0+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)) ∧
            |partialV (Dw) Lw p| ≤ CG*(|p.1|^(a0+1)+|p.2|^(m-1-m/(a0+2))) ∧
            |partialV (Dw) (partialV (Dw) rw) p| ≤ CG*(|p.1|^(2*a0+3)+|p.1|^(a0+2)*|p.2|^(m-1-m/(a0+2))+|p.2|^(2*m-2)) ∧
            |partialV (Dw) (partialV (Dw) φw) p| ≤ CG*(|p.1|^(2*a0+2)+|fi p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)) ∧
            |partialV (Dw) (partialV (Dw) Lw) p| ≤ CG*(|p.1|^(2*a0+2)+|fi p.2|^(m-2-m/(a0+2))) ∧
            |partialV (Dw) (partialV (Dw) (partialV (Dw) rw)) p| ≤ CG*(|p.1|^(3*a0+4)+|p.1|^(a0+2)*|fi p.2|^(m-2-m/(a0+2))+|fi p.2|^(2*m-3)) ∧
            |partialV (Dw) (partialV (Dw) (partialV (Dw) φw)) p| ≤ CG*(|p.1|^(3*a0+3)+|fi p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|fi p.2|^(m-2-m/(a0+2))*|p.1|^(a0+1)) := by
  let c := b0c n
  let eta : ℝ := 1/(4*(n : ℝ))
  have hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := b0c_sq_eq n hn
  have hz : 0 < 2-c^2*(c^2+1)-eta := by
    obtain ⟨_,hρ,heq,_,_⟩ := strip2B_sourceExponents (eta := eta) hn hc
    rw [← heq,hρ]
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    apply sub_pos.mpr
    calc
      eta < 1/(2*(n : ℝ)) := one_div_lt_one_div_of_lt (by positivity) (by linarith only [hn0])
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg c]) (by positivity)
  have hEta : 0 < eta := by dsimp [eta]; positivity
  obtain ⟨US,hUS,eS,heS,CN,hCN,CD,hCD,HS⟩ :=
    bdDec_prescribed_strip_dispersion_uniform n hn Λ eta A hΛ hEta le_rfl hA
  obtain ⟨UM,hUM,_,HM⟩ := strip2G_actualDispersionMargins hn hΛ hc hz hCD
  obtain ⟨UZ,hUZ,_,eZ,heZ,heZ16,B,hB,B0,hB0,HZ⟩ :=
    strip2Z0_fromPhysicalIncoming hn hΛ hc hCN.le
  let CR := 2*B*(2+B0)
  let CU := B+|Λ|/2*(4*B^2)*(1/2+2*B*(2+B0))
  let CZ := max CN (max (2*B) (max (4*B^2) (max CR CU)))
  have hCZ : 1 ≤ CZ :=
    (show 1 ≤ 2*B by linarith).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCZ0 := one_pos.trans_le hCZ
  obtain ⟨UG,hUG,hUG1,eG,heG,heG16,CG,hCG,HG⟩ :=
    rr654_rows_on_covered_prescribed_strip hn hΛ hc A hA CZ hCZ
  let U := min US (min UM (min UZ UG))
  let e := min eS (min eZ eG)
  refine ⟨U,lt_min hUS (lt_min hUM (lt_min hUZ hUG)),
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans hUG1)),
    e,lt_min heS (lt_min heZ heG),
    (min_le_right _ _).trans ((min_le_right _ _).trans heG16),CG,hCG,CZ,hCZ,?_⟩
  intro uIn huIn V0 hV0 κ Ωb rb φb hBg hPos hCenter hCurve eps he c' t v vE
  have uLE {T : ℝ} (h : U ≤ T) : uIn ∈ Ico (-T) 0 :=
    ⟨(neg_le_neg h).trans huIn.1.le,huIn.2⟩
  have huS : uIn ∈ Ioo (-US) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt huIn.1,huIn.2⟩
  have heS' : eps ∈ Ioo (0 : ℝ) (min eS (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _))⟩
  have heZ' : eps < eZ := he.2.trans_le
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heG' : eps ≤ eG := he.2.le.trans
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have he1 : eps < eps1 uIn := he.2.trans_le (min_le_right _ _)
  have he16 := heG'.trans heG16
  have hu1 : -1 < uIn := by
    have hUG' : U ≤ UG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (neg_le_neg (hUG'.trans hUG1)).trans_lt huIn.1
  have hu : uIn < t := ((bn01_between_iff huIn.2 hu1 he.1).mpr he1).1
  obtain ⟨D,E,vStar,hvStar,O,G,R,P,hO,hRP,hG,d,hID,hIΩ,hIR,hIP,hED,hEΩ,hER,hEP,
    hMax,hFirst,hFirstSol,hMix,hOut,hPhysical,hcover,hEq,hIncoming,hDisp⟩ :=
    HS uIn huS V0 hV0 κ Ωb rb φb hBg hPos hCenter hCurve eps heS'
  let S := strip2 uIn t vE
  have hvE : vE < 0 := (rrP_actualVSeamUnit D E he.1).1
  have hSol := gtContU_solution_two D.solution
  rw [hID] at hSol
  have hCentre : HasCenterData (b0D uIn) (phiCenterLog c) D.OmegaSq D.radius D.phi := by
    rw [hIΩ,hIR,hIP]
    exact hCenter
  have hCurve' : HasCurveCData c Λ uIn (regionI c Λ uIn) A D.OmegaSq D.radius D.phi := by
    simpa only [hIΩ,hIR,hIP] using hCurve
  have hW (w : ℝ) (hw : w < 0) :
      Eiib299.chartW n (t,w) = (t,inverseOutgoingChart n w) := by
    change (t,-|w|^(2*n)) = (t,-(-w)^(2*n))
    rw [abs_of_neg hw]
  have hChart (w : ℝ) (hw : w < 0) : b0Vchart n (inverseOutgoingChart n w) = w := by
    rw [inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV (by omega : 1 ≤ n) hw]
  have hr w (_ : w ∈ Icc vE 0) (hw : w < 0) :
      E.radius (t,w) = D.radius (Eiib299.chartW n (t,w)) := by
    rw [hW w hw,hIR,hER]
    change rb (t,w) = rb (t,b0Vchart n (inverseOutgoingChart n w))
    rw [hChart w hw]
  have hφ w (_ : w ∈ Icc vE 0) (hw : w < 0) :
      E.phi (t,w) = D.phi (Eiib299.chartW n (t,w)) := by
    rw [hW w hw,hIP,hEP]
    change φb (t,w) = φb (t,b0Vchart n (inverseOutgoingChart n w))
    rw [hChart w hw]
  have hΩ w (_ : w ∈ Icc vE 0) (hw : w < 0) :
      E.OmegaSq (t,w) = (2*(n : ℝ)*|w|^(2*(n : ℝ)-1))*D.OmegaSq (Eiib299.chartW n (t,w)) := by
    rw [hW w hw,hIΩ,hEΩ]
    change Ωb (t,w) = (2*(n : ℝ)*|w|^(2*(n : ℝ)-1))*
      (Ωb (t,b0Vchart n (inverseOutgoingChart n w))/
        (2*(n : ℝ)*|b0Vchart n (inverseOutgoingChart n w)|^(2*(n : ℝ)-1)))
    rw [hChart w hw]
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hJ : (2*(n : ℝ)*|w|^(2*(n : ℝ)-1)) ≠ 0 :=
      (mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hw.ne) _)).ne'
    simpa only [mul_div_assoc] using (mul_div_cancel_left₀ (Ωb (t,w)) hJ).symm
  have hS := strip2_uniqueDiffOn hu hvE
  have hSolE := Model2.isDoubleNullSolution_mono E.solutionEps hcover hS
  have hRows := HM uIn (uLE ((min_le_right _ _).trans (min_le_left _ _))) eps he.1 he16 hu V0 hV0.1.le
    D E hSol hCentre hr hΩ hcover (by
      intro p hp
      obtain ⟨_,_,hV,_,_,hA,hB⟩ := hDisp p hp
      rw [← partialV_congr (fun q hq => (hEq q hq).2.1) hp] at hV hA hB
      rw [← (hEq p hp).1] at hA
      exact ⟨hV,by simpa only [alphaC,add_comm] using hA,
        by simpa only [alphaC,add_comm] using hB⟩)
  let E0 : NonCollapsingExteriorData D v vE 0 :=
    { E with
      hVCV0 := hvE
      cone := fun x hx => E.cone x ⟨hx.1,hx.2.trans hV0.1.le⟩
      coneEps := fun x hx => E.coneEps x ⟨hx.1,hx.2.trans hV0.1.le⟩
      radius_data := fun x hx => E.radius_data x ⟨hx.1,hx.2.trans hV0.1.le⟩
      scalar_data := fun x hx => E.scalar_data x ⟨hx.1,hx.2.trans hV0.1.le⟩
      dRadius_pos := fun x hx => E.dRadius_pos x ⟨hx.1,hx.2.trans hV0.1.le⟩ }
  have hvTransfer (p : ℝ × ℝ) (hp : p ∈ S) :
      partialV S E.radiusEps p = partialV E.domainEps E.radiusEps p :=
    Model2.partialV_subset hcover hS hp
      (E.solutionEps.2.2.2.1.differentiableOn (by norm_num) p (hcover hp))
  have huTransfer (p : ℝ × ℝ) (hp : p ∈ S) :
      partialU S E.radiusEps p = partialU E.domainEps E.radiusEps p :=
    Model2.partialU_subset hcover hS hp
      (E.solutionEps.2.2.2.1.differentiableOn (by norm_num) p (hcover hp))
  have hZ := HZ uIn (uLE ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    eps he.1 heZ' he1 hu.le D E0 hSol hCentre hr hΩ uIn ⟨le_rfl,hu⟩
    E.OmegaEpsSq E.radiusEps E.phiEps hSolE
    (fun u hu' => (hIncoming u hu').2) (by
      intro p hp
      rw [hvTransfer p hp]
      exact hRows p hp)
  have hH : bnc01CommonCoordinate n vStar vE = v :=
    bnc01_common_centre (by omega : 1 ≤ n) hvStar.2 hvStar.1.le
  refine ⟨D,E,vStar,hvStar,O,G,R,P,hO,hRP,hG,d,hMax,hH,hFirst,hFirstSol,hMix,hcover,hEq,
    hID,hIΩ,hIR,hIP,hED,hEΩ,hER,hEP,?_,?_⟩
  · let w := tildeV eps (c^2) |t|
      (fun x => E.OmegaSq (t,x)/partialV E.domain E.radius (t,x))
    let fi := Function.invFunOn w (Icc vE 0)
    let Dw := strip2 uIn t (w vE)
    let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
    have hw := strip2G_actualChartC4 (a := c^2) E hvE hV0.1.le
    have hU := (strip2G_actualChartTangential (a := c^2) E hu hvE hV0.1.le hcover).1
    have hCR : CR ≤ CZ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hCU : CU ≤ CZ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    change ∀ p ∈ Dw, |rw p-|p.1|/2| ≤ CZ*|p.1|^(c^2+2) ∧
      |partialU Dw rw p+1/2| ≤ CZ*|p.1|^(c^2+1)
    intro p hp
    have hp' : (p.1,fi p.2) ∈ S := ⟨hp.1,hp.2.1,hw.mapsTo_inv hp.2.2⟩
    obtain ⟨_,_,_,_,_,_,hR,hRu⟩ := hZ _ hp'
    rw [hU p hp, ← huTransfer _ hp']
    exact ⟨hR.trans (mul_le_mul_of_nonneg_right hCR (by positivity)),
      hRu.trans (mul_le_mul_of_nonneg_right hCU (by positivity))⟩
  · apply HG uIn (uLE ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      eps he.1 heG' he1 V0 hV0.1.le D E hSol hCentre hr hCurve' hφ hΩ hcover
    · intro u hu'
      have hp : (u,vE) ∈ S := ⟨hu'.1,hu'.2,le_rfl,hvE.le⟩
      rw [← Model2.partialU_subset hcover hS hp
        (E.solutionEps.2.2.2.2.1.differentiableOn (by norm_num) _ (hcover hp))]
      exact (hIncoming u hu').1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · intro p hp
      obtain ⟨hlo,hhi,_,_,hOL,hOH,hR,hRu⟩ := hZ p hp
      rw [hvTransfer p hp] at hlo hhi
      rw [huTransfer p hp] at hRu
      have h2B : 2*B ≤ CZ := (le_max_left _ _).trans (le_max_right _ _)
      have h4B : 4*B^2 ≤ CZ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hCR : CR ≤ CZ :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hCU : CU ≤ CZ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have low {x y k : ℝ} (hx : 0 ≤ x) (hk : 0 < k) (h : k ≤ CZ) (hy : x/k ≤ y) :
          CZ⁻¹*x ≤ y := by
        apply le_trans _ hy
        simpa only [div_eq_mul_inv,mul_comm x] using
          (mul_le_mul_of_nonneg_right (inv_anti₀ hk h) hx)
      exact ⟨low (by positivity) (by positivity) h2B hlo,
        hhi.trans (mul_le_mul_of_nonneg_right h2B (by positivity)),
        low (by positivity) (by positivity) h4B hOL,
        hOH.trans (mul_le_mul_of_nonneg_right h4B (by positivity)),
        hR.trans (mul_le_mul_of_nonneg_right hCR (by positivity)),
        hRu.trans (mul_le_mul_of_nonneg_right hCU (by positivity))⟩

end CriticalCollapse.Prio10
