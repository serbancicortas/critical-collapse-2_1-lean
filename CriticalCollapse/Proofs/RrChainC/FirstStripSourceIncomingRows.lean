module

public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedIncomingRows
public import CriticalCollapse.Proofs.Prio12.MixedRegionICoverage

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set B0 B0x287 Elem GammaCe BnChainA Geom Gcc258 LocRi191 Rrx294 NCData

/-- RR-64-B1 and STRIP2-B, STRIP2-CLOSE §§2.2–2.7. The mixed
development constructed from the prescribed background data covers
the closed negative triangle and realizes all four first-strip
estimates used by the second strip on its actual incoming edge. -/
theorem rr64b1_sourceIncomingRows
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ Cγ > 0, ∃ Cr > 0, ∃ Cu > 0, ∃ Cφ > 0,
    ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∃ epsCap > 0, ∀ (κ : ℝ) (Ω2 radius scalar : ℝ × ℝ → ℝ),
    ∀ (_hB0SOL :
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
    (_hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) radius p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)),
    HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
      (paperLapse n Ω2) (fun p => radius (toUV n p)) (fun p => scalar (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) epsCap,
      let a := uEps eps
      let L := b0VGamma n a
      let vEnd := Rrx294.epsilonSeam (b0c n) Λ eps
      ∃ vStar ∈ Ioo vEnd (0 : ℝ), ∃ O R P G : ℝ → ℝ,
        O a = 1 ∧
        (∀ V ∈ Icc L V0, R V = radius (a,V) ∧ P V = (1-eps)*scalar (a,V)) ∧
        (∀ V ∈ Ico L 0,
          G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
        let H := bnc01CommonCoordinate n vStar
        let X₂ := H V0
        let F := Function.invFunOn H (Icc L V0)
        let XL := fun ξ => (R (F ξ),Real.log (derivWithin F (Icc a X₂) ξ*G (F ξ)),P (F ξ))
        let a₀ := fun u => -((1-eps)*b0c n)*Real.log (-u)
        ∃ δ > 0, ∃ Ωc rc φc : ℝ × ℝ → ℝ,
          MixedData 3 Λ uIn a X₂ δ a₀ XL Ωc rc φc ∧
          ∃ d : BackwardDevelopment 3 Λ (kM uIn a X₂) (dataM uIn a X₂)
            centerLine a₀ (fun p => Real.exp (mixedDatum a a₀ XL p).2.1)
            (fun p => (mixedDatum a a₀ XL p).1) (fun p => (mixedDatum a a₀ XL p).2.2),
          IsMaximalBackwardDevelopment d ∧
          let RI := regionIEps uIn a (b0c n) Λ eps
          RI ⊆ d.domain ∧ IsDoubleNullSolution 3 Λ RI d.lapse d.radius d.scalar ∧
          HasCenterData RI (phiCenterLog (cEps (b0c n) eps)) d.lapse d.radius d.scalar ∧
          (∃ M > 0, ∀ p ∈ RI, (p.2-p.1)/2 ≤ d.radius p ∧ d.lapse p ≤ M) ∧
          let P₀ := kM uIn a vEnd
          let S := firstStrip (b0c n) Λ uIn eps
          let cε := cEps (b0c n) eps
          P₀ ⊆ d.domain ∧ IsDoubleNullSolution 3 Λ S d.lapse d.radius d.scalar ∧
          (∀ p ∈ S,
            |d.radius p-|p.1|/2| ≤ Cr*|p.1|^(cε^2+2) ∧
            |partialU S d.radius p+1/2| ≤ Cu*|p.1|^2 ∧
            abs (partialU S d.scalar p-cε/|p.1|) ≤ Cφ*|p.1|^(1-alphaC cε) ∧
            |(d.lapse p/partialV S d.radius p)/gammaA cε Λ p-1| ≤ Cγ*|p.1|^(2-alphaC cε)) ∧
          (∀ v ∈ Icc a vEnd, H (b0Vchart n v) = v ∧
            d.radius (a,v) = radius (a,b0Vchart n v) ∧
            d.scalar (a,v) = (1-eps)*scalar (a,b0Vchart n v)) := by
  obtain ⟨UR,hUR,HR⟩ := Prio12.strip2B_sourceRegionIInMixedDevelopment n hn Λ hΛ
  obtain ⟨US,hUS,eS,heS,_,Cγ,hCγ,Cr,hCr,Cu,hCu,Cφ,hCφ,HS⟩ :=
    rr64b1_prescribedIncomingRows hn hΛ
  refine ⟨min UR (min US 1),lt_min hUR (lt_min hUS one_pos),Cγ,hCγ,Cr,hCr,Cu,hCu,Cφ,hCφ,?_⟩
  intro uIn hu V0 hV0
  have huR : uIn ∈ Ioo (-UR) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
  have huS : uIn ∈ Ico (-US) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1.le,hu.2⟩
  obtain ⟨eR,heR,HR'⟩ := HR uIn huR V0 hV0
  have he1 : 0 < eps1 uIn := by
    have hOne : |uIn| < 1 := by
      rw [abs_of_neg hu.2]
      exact (neg_lt.mp hu.1).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    unfold eps1
    apply one_div_pos.mpr
    exact Real.logb_pos (by norm_num) ((lt_div_iff₀ (abs_pos.mpr hu.2.ne)).mpr (by simpa using hOne))
  refine ⟨min eR (min eS (eps1 uIn)),lt_min heR (lt_min heS he1),?_⟩
  intro κ Ωb rb φb hB hExt hCentre eps he t L vEnd
  have heR' : eps ∈ Ioo (0:ℝ) eR := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have heS' : eps ∈ Ioo (0:ℝ) (min eS (eps1 uIn)) := ⟨he.1,he.2.trans_le (min_le_right _ _)⟩
  obtain ⟨vStar,hvStar,O,R,P,G,hO,hFields,hG,δ,hδ,Ωc,rc,φc,hMix,d,hMax,hRI,hSol,hCI,hBounds,hTrace⟩ :=
    HR' κ Ωb rb φb hB hExt hCentre eps heR'
  let H := bnc01CommonCoordinate n vStar
  let F := Function.invFunOn H (Icc L V0)
  let XL := fun ξ => (R (F ξ),Real.log (derivWithin F (Icc t (H V0)) ξ*G (F ξ)),P (F ξ))
  let a₀ := fun u => -((1-eps)*b0c n)*Real.log (-u)
  have hn1 : 1 ≤ n := by omega
  have hv0 := hvStar.1.trans hvStar.2
  have hEdge : H (b0Vchart n vEnd) = vEnd :=
    bnc01_common_centre hn1 hvStar.2 hvStar.1.le
  have hTop : vEnd ≤ H V0 := calc
    vEnd = H (b0Vchart n vEnd) := hEdge.symm
    _ ≤ H V0 := (bnc01_common_smooth hn1 hvStar.2).2.1.monotone
      ((b0Vchart_neg hv0).le.trans hV0.1.le)
  have hTraceI (v : ℝ) (hv : (t,v) ∈ regionIEps uIn t (b0c n) Λ eps) :
      d.radius (t,v) = rb (toUV n (t,v)) ∧ d.scalar (t,v) = (1-eps)*φb (toUV n (t,v)) :=
    (hTrace v ⟨hv.2.2.1,hv.2.2.2⟩).2
  have hSolI : IsDoubleNullSolution 3 Λ (regionIEps uIn t (b0c n) Λ eps) d.lapse d.radius d.scalar :=
    hSol
  obtain ⟨hP,hS,hRows⟩ := HS uIn huS V0 hV0.1 Ωb rb φb hB.1 hCentre eps heS' (H V0) δ
    hMix.u_lt hTop a₀ XL Ωc rc φc hMix d hMax hSolI.2.1 hRI hCI hTraceI
  exact ⟨vStar,hvStar,O,R,P,G,hO,hFields,hG,δ,hδ,Ωc,rc,φc,hMix,d,hMax,
    hRI,hSol,hCI,hBounds,hP,hS,hRows,hTrace⟩

end CriticalCollapse.RrChainC
