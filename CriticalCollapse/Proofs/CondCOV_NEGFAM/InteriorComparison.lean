module

public import CriticalCollapse.Proofs.NonColl.RegionIIncomingCone
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.Developments

@[expose] public section
namespace CriticalCollapse.Cond

open Set Function B0 B0x287 B0ChainB BnChainB DoubleNull Elem FrontierBP Geom NCData NonColl

/-- Put the prescribed Region I estimate in the two radius conventions of
BN-05e. The perturbed inverse runs to the retained cut X and the background
uses its twice-radius gauge on the original cone. -/
theorem COV_NEGFAM_regionI_comparison {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ cap > 0, ∀ u ∈ Ico (-U) (0:ℝ), ∃ C > 0,
    ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ, IsB0Solution n Λ u V₀ Ωb rb φb →
    (∀ p ∈ regionExt u V₀, kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2)
      ≤ partialV (regionExt u V₀) rb p ∧ 0 < kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2)) →
    ∀ ε ∈ Ioo 0 (min cap (eps1 u)),
    let c := b0c n
    let t := uEps ε
    let s := Rrx294.epsilonSeam c Λ ε
    let z := vCurveEps c Λ ε u
    let L := kM u t s
    ∀ (Ω r φ : ℝ × ℝ → ℝ) (X : ℝ), s ≤ X →
    IsDoubleNullSolution 3 Λ L Ω r φ →
    HasCenterData L (phiCenterLog (cEps c ε)) Ω r φ →
    (∀ p ∈ L, 0 < partialV L r p) →
    (∀ v ∈ Icc t s, r (t,v) = rb (t,b0Vchart n v) ∧ φ (t,v) = (1-ε)*φb (t,b0Vchart n v)) →
    StrictMonoOn (fun v => r (u,v)) (Icc u X) → z ≤ s →
    let I := Icc 0 (r (u,z))
    let B := Icc 0 (rb (u,V₀))
    I ⊆ B ∧ ∀ i ≤ 2, ∀ ρ ∈ I, |iteratedDerivWithin i (coneDatum u u X r φ) I ρ -
      iteratedDerivWithin i (initialScalar n u V₀ rb φb) B ρ| ≤ C*ε := by
  obtain ⟨U,hU,e,he,H⟩ := mainNoncollapsingProposition_regionIIncomingConeComparison hn hΛ
  refine ⟨U,hU,e,he,?_⟩
  intro u hu
  obtain ⟨C,hC,rows⟩ := H u hu
  refine ⟨C,hC,?_⟩
  intro V₀ hV Ωb rb φb hBg hExt ε hε c t s z L Ω r φ X hsX hSol hCentre hPos hTrace hm hzs I B
  obtain ⟨_,hBelow,hImage,_,_,hDiff⟩ :=
    rows V₀ hV Ωb rb φb hBg hExt ε hε Ω r φ hSol hCentre hPos hTrace
  let T := Icc (b0VGamma n u) V₀
  have ha₀ : b0VGamma n u < 0 := b0Vchart_neg hu.2
  have hGauge := b0GaugeFf_fromSolution_of_inputs hn hΛ hu.2 hBg hExt hV
  have hMonoF := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc
    hGauge.1.continuousOn (fun v hv => (hGauge.2.1 v hv).2)
  have hmB : StrictMonoOn (fun v => rb (u,v)) T := by
    intro v hv w hw hvw
    have h := hMonoF hv hw hvw
    change 2*rb (u,v) < 2*rb (u,w) at h
    linarith
  have hzero := (hBg.2.2 u ⟨le_rfl,hu.2⟩).1
  have hCont : ContinuousOn (fun v => rb (u,v)) T :=
    hBg.1.2.2.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun v hv => ⟨le_rfl,hu.2,hv⟩)
  have hBI := hCont.image_Icc_of_monotoneOn (ha₀.trans hV).le hmB.monotoneOn
  change (fun v => rb (u,v)) '' T = Icc (rb (u,b0VGamma n u)) (rb (u,V₀)) at hBI
  rw [hzero] at hBI
  change (fun v => rb (u,v)) '' T = B at hBI
  change (fun v => r (u,v)) '' Icc u z = I at hImage
  have hBij : BijOn (fun v => rb (u,v)) T B :=
    hBI ▸ ⟨mapsTo_image _ _,hmB.injOn,surjOn_image _ _⟩
  have hBgEq := bn11_radialDatum_eqOn_of_nestedCones (φ := fun v => φb (u,v)) le_rfl hBij hmB
  have hSub : I ⊆ B := Icc_subset_Icc_right (hBelow.trans_le
    (hmB.monotoneOn ⟨ha₀.le,hV.le⟩ ⟨(ha₀.trans hV).le,le_rfl⟩ hV.le)).le
  have hEq : EqOn (coneDatum u u X r φ) (coneDatum u u s r φ) I := by
    intro ρ hρ
    obtain ⟨v,hv,rfl⟩ := hImage.symm ▸ hρ
    have hvs : v ∈ Icc u s := ⟨hv.1,hv.2.trans hzs⟩
    have hvX : v ∈ Icc u X := ⟨hv.1,hvs.2.trans hsX⟩
    simp only [coneDatum,hm.injOn.leftInvOn_invFunOn hvX,
      (hm.mono (Icc_subset_Icc_right hsX)).injOn.leftInvOn_invFunOn hvs]
  refine ⟨hSub,?_⟩
  intro i hi ρ hρ
  rw [iteratedDerivWithin_congr hEq hρ]
  rw [iteratedDerivWithin_congr (show EqOn (initialScalar n u V₀ rb φb)
    (coneDatum u (b0VGamma n u) V₀ rb φb) B from hBgEq.symm) (hSub hρ)]
  exact hDiff i hi ρ hρ

end CriticalCollapse.Cond
