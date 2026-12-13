module

public import CriticalCollapse.Proofs.RrChainC.DispersionPacketRange
public import CriticalCollapse.Proofs.RrChainC.DispersionOnSuppliedDevelopment
public import CriticalCollapse.Proofs.RrChainA.SourceCurveUniform
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.Prio9.BackgroundCentre
public import CriticalCollapse.Proofs.Prio9.BackgroundChart
public import CriticalCollapse.Proofs.Ria279.OwnerSeven
public import CriticalCollapse.Proofs.RiiOwnerB.CenterRestriction
public import CriticalCollapse.Proofs.B0in286.B0In31

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.FrontierORPH

open Set Function B0 B0x287 BnChainA BnChainB Elem NCData GammaCe Rrx294 RrChainA Geom
  Gcc258 LocRi191 DoubleNull RrChainC

/-- RR-65-2. The prescribed development covers the closed second strip
and satisfies the corrected A1–A4 dispersion inequalities. The STRIP2-B
run uses the first-strip tangential and first-transversal seam data. -/
theorem rr65_2 (n : ℕ) (hn : 4 ≤ n) (Λ η : ℝ)
    (hΛ : Λ < 0) (hη : 0 < η) (hη1 : η ≤ 1/(4*(n : ℝ))) :
    ∃ U > 0, ∃ C > 0, ∃ epsB > 0, ∃ Vstar > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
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
      kappaLN n (b0c n) Λ / 4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rb p ∧
      0 < kappaLN n (b0c n) Λ / 4*|p.1|^(b0c n^2+2)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min epsB (eps1 uIn)),
        let c := b0c n
        let T := uEps eps
        let v := epsilonSeam c Λ eps
        let V := epsilonVSeam n c Λ eps
        let b := (cEps c eps)^2
        let m := (2*(n : ℝ)-1)*(1-eps)^2
        let S := strip2 uIn T V
        ∃ (I : NonCollapsingInteriorData T eps Λ)
          (E : NonCollapsingExteriorData I v V V0) (Ω r φ : ℝ × ℝ → ℝ),
          I.domain = b0D uIn ∧ I.OmegaSq = paperLapse n Ωb ∧
          I.radius = (fun p => rb (toUV n p)) ∧ I.phi = (fun p => φb (toUV n p)) ∧
          E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
          (∀ w ∈ Icc V 0, Ω (T,w) = E.OmegaEpsSq (T,w) ∧
            r (T,w) = E.radiusEps (T,w) ∧ φ (T,w) = E.phiEps (T,w)) ∧
          IsDoubleNullSolution 3 Λ S Ω r φ ∧
          let gEnd := fun w => E.OmegaEpsSq (T,w)/partialV E.domainEps E.radiusEps (T,w)
          let rVEnd := fun w => partialV E.domain E.radius (T,w)
          let ψ := stripPsi T V φ
          ∀ p ∈ S, let γ := Ω p/partialV S r p
            0 < r p ∧ 0 < γ ∧ 0 < partialV S r p ∧
            ((∫ t in V..p.2, (partialV S ψ (p.1,t))^2) +
              (∫ s in p.1..T, ∫ t in V..p.2, |s|⁻¹*(partialV S ψ (s,t))^2) ≤
              C*|p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2)-2*η)) ∧
            ((∫ s in p.1..T, |s|^(c^2)*(partialU S ψ (s,p.2))^2) ≤
              C*|p.1|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*η)) ∧
            abs (|p.1|^b/γ-stripInvGammaWeight Λ b T gEnd p) ≤
              C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) ∧
            |partialV S r p-stripDvRA Λ b T gEnd rVEnd p| ≤
              C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) := by
  let c := b0c n
  have hc := b0c_sq_eq n hn
  obtain ⟨hclo,hchi⟩ := rrP_sourceParameterBounds hn hc
  obtain ⟨UI,hUI,_,_,regionI⟩ :=
    Ria279.mainPropositionRegionI Λ hΛ c (by linarith only [hclo]) hchi
  obtain ⟨A,hA,UA,hUA,curve⟩ := rr651_uniformCurveData n hn Λ hΛ
  obtain ⟨US,hUS,C,hC,e,hE,dispersion⟩ :=
    CriticalCollapse.RrChainC.strip2B_dispersionOnPacketRange n hn Λ η A hΛ hη hη1 hA
  let U := min UI (min UA US)
  refine ⟨U,lt_min hUI (lt_min hUA hUS),C,hC,e,hE,1,one_pos,?_⟩
  intro Ωb rb φb uIn hu V0 hV hB hExt
  have liftU {T : ℝ} (h : U ≤ T) : uIn ∈ Ico (-T) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have hMono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ hu.2 hV.1 hB
  let Ω := paperLapse n Ωb
  let r := fun p => rb (toUV n p)
  let φ := fun p => φb (toUV n p)
  obtain ⟨hPaper,hDV,hMass⟩ := Prio9.bn06_backgroundChart hn hu.2 hV.1 hB.1
  have hPaper₂ := GtMisc.gt19_solution_two hPaper
  have hCentre : HasCenterData (b0D uIn) (phiCenterLog c) Ω r φ :=
    Prio9.bn06_backgroundCentreData hPaper₂
      (fun t ht => (hB.2.2 t ht).1)
      (fun t ht => (hDV (t,t) ⟨ht.1,le_rfl,ht.2⟩).trans (hB.2.2 t ht).2.2.2)
      (fun t ht => (hMass (t,t) ⟨ht.1,le_rfl,ht.2⟩).trans (hB.2.2 t ht).2.1)
      (fun t ht => (hB.2.2 t ht).2.2.1)
      (fun p hp => (hMono p hp).2.2)
  have hSub : CriticalCollapse.regionI c Λ uIn ⊆ b0D uIn := by
    intro p hp
    change p ∈ CriticalCollapse.regionI (b0c n) Λ uIn at hp
    rw [← B0in286.b0RegionI_eq_regionI hn Λ uIn] at hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (b0vC_neg n hΛ hp.2.1)⟩
  obtain ⟨_,_,_,hRef,_,_,_⟩ := regionI uIn (liftU (by simp [U,min_le_iff]))
  have hUnique : UniqueDiffOn ℝ (CriticalCollapse.regionI c Λ uIn) :=
    (hRef 2 le_rfl).2.1
  have hCurve := curve c hc uIn (liftU (by simp [U,min_le_iff])) Ω r φ
    (Model2.isDoubleNullSolution_mono hPaper₂ hSub hUnique)
    (RiiOwnerB.centerData_restrict hPaper₂ hUnique hSub hCentre)
  exact dispersion uIn (liftU (by simp [U,min_le_iff])) V0 hV
    (kappaLN n (b0c n) Λ) Ωb rb φb hB hExt hCentre hCurve

end CriticalCollapse.FrontierORPH
