module

public import CriticalCollapse.Proofs.RiEps.BondiDifferenceOnSource
public import CriticalCollapse.Proofs.RrChainB.ConsBondiPullback

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 Elem RiEps

/-- RR-63-F: the first-order Bondi rows with the full background
image and the actual epsilon image. -/
theorem rr63F_sourceFirstBondi {n : ℕ} {Lambda theta : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ C > 0, ∃ U > 0, ∃ e > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData
        (uEps eps) (vCurveEps c Lambda eps (uEps eps)) eps Lambda,
      S.domain = regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c Lambda eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps))
        S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let chart := Gt36.bondiMap S.radius
      let chartE := Gt36.bondiMap S.radiusEps
      let BD := chart '' S.domain
      let BE := chartE '' D
      let inv := Function.invFunOn chart S.domain
      let invE := Function.invFunOn chartE D
      let phiB := fun q => S.phi (inv q)
      let phiBE := fun q => S.phiEps (invE q)
      let gB := fun q => S.OmegaSq (inv q)/partialV S.domain S.radius (inv q)
      let gBE := fun q => S.OmegaEpsSq (invE q)/partialV D S.radiusEps (invE q)
      let barB := fun q => -2*partialU S.domain S.radius (inv q)
      let barBE := fun q => -2*partialU D S.radiusEps (invE q)
      let delta := 1+(c^2*(c^2+1))/(2*c^2)-c^2*(c^2+1)
      ∀ p ∈ D,
        |gBE (chartE p)-gB (chart p)| ≤ C*eps*|p.1/p.2|^(c^2+4*theta) ∧
        |partialV BE gBE (chartE p)-partialV BD gB (chart p)| ≤
          C*eps*|p.2|⁻¹*|p.1/p.2|^(c^2+4*theta) ∧
        |barBE (chartE p)-barB (chart p)| ≤ C*eps*S.radius p*|p.1|^(1-4*theta) ∧
        |partialV BE barBE (chartE p)-partialV BD barB (chart p)| ≤
          C*eps*S.radius p*|p.1/p.2|^(c^2+4*theta) ∧
        |partialV BE phiBE (chartE p)-(1-eps)*partialV BD phiB (chart p)| ≤
          C*eps*S.radius p*|p.1/p.2|^(c^2+1/2+4*theta) ∧
        |BondiConv2.bondiN BE (barBE (chartE p)) phiBE (chartE p)-
          (1-eps)*BondiConv2.bondiN BD (barB (chart p)) phiB (chart p)| ≤
          C*eps*|p.1|^(delta-4*theta) := by
  obtain ⟨C,hC,U1,hU1,e1,he1,H⟩ := rieB01_source hn hLambda ht
  obtain ⟨_,_,UG,hUG,hUG1,HG⟩ := rr63E_backgroundGammaBounds hn hLambda
  let U := min U1 UG
  let eP := 1/(16*(1+|Real.log (|Lambda|)/Real.log 4|))
  let e := min e1 eP
  refine ⟨C,hC,U,lt_min hU1 hUG,e,lt_min he1.1 (by dsimp [eP]; positivity),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D chart chartE BD BE inv invE
    ph phe g ge gb gbe delta p hp
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hu1 : -1 ≤ uIn := by
    linarith only [hu.1,(min_le_right U1 UG).trans hUG1]
  have he' : eps ∈ Ioo 0 (min e1 (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (he.2.trans_le (min_le_right _ _))⟩
  have he16 := he'.2.le.trans ((min_le_left _ _).trans he1.2)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hLambda hc0 hc1 he.1 he16 hu1
      (he.2.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨hGReg,hGPos,_⟩ := HG c uIn hc hu.2 (hcut.trans (min_le_right _ _)) S.OmegaSq S.radius S.phi
    (hdomB ▸ S.solution) (hdomB ▸ hdB)
  rw [← hdomB] at hGReg hGPos
  have hV : ∀ q ∈ S.domain, 0 < partialV S.domain S.radius q := by
    intro q hq
    by_contra! hbad
    exact (div_nonpos_of_nonneg_of_nonpos (S.solution.2.2.2.2.2.1 q hq).le hbad).not_gt
      (hGPos q hq)
  have hr : ContDiffOn ℝ 3 S.radius S.domain := S.solution.2.2.2.1.of_le (by norm_num)
  have hf : ContDiffOn ℝ 1 S.phi S.domain := S.solution.2.2.2.2.1.of_le (by norm_num)
  have hsE := S.solutionEps
  have hEqV : EqOn (partialV D S.radius) (partialV S.domain S.radius) D :=
    fun q hq => Model2.partialV_subset hsub hsE.2.1 hq (hr.differentiableOn (by norm_num) q (hsub hq))
  have hEqU : EqOn (partialU D S.radius) (partialU S.domain S.radius) D :=
    fun q hq => Model2.partialU_subset hsub hsE.2.1 hq (hr.differentiableOn (by norm_num) q (hsub hq))
  have hVD : ∀ q ∈ D, 0 < partialV D S.radius q :=
    fun q hq => (hEqV hq).symm ▸ hV q (hsub hq)
  have hInv := rr63Dc2Cons_backgroundInverseC3
    (show 0 ≤ c^2+2 by positivity) (div_pos (RrChainA.rrP_curveCoefficient_pos hLambda) (by norm_num))
    (hdomB ▸ S.solution.2.1) (hdomB ▸ hr) (hdomB ▸ hV)
  rw [← hdomB] at hInv
  have glue {f fE : ℝ × ℝ → ℝ} (hreg : ContDiffOn ℝ 1 f S.domain) (hEq : EqOn fE f D) :=
    rr63F_bondiImageRestriction hsub hsE.2.1
      ((hr.differentiableOn (by norm_num)).mono hsub) hVD hInv.1 (hInv.2.of_le (by norm_num)) hreg hEq hp
  have ePhi := glue hf (fun _ _ => rfl)
  have eG := glue (hGReg.of_le (by norm_num)) (show
      EqOn (fun q => S.OmegaSq q/partialV D S.radius q)
        (fun q => S.OmegaSq q/partialV S.domain S.radius q) D from by
      intro q hq
      dsimp only
      rw [hEqV hq])
  have hb : ContDiffOn ℝ 1 (fun q => -2*partialU S.domain S.radius q) S.domain :=
    contDiffOn_const.mul (contDiffOn_partialU (n := 1) (hr.of_le (by norm_num)) S.solution.2.1)
  have eGb := glue hb (show EqOn (fun q => -2*partialU D S.radius q)
      (fun q => -2*partialU S.domain S.radius q) D from by
    intro q hq
    dsimp only
    rw [hEqU hq])
  let Bcut := chart '' D
  let iCut := Function.invFunOn chart D
  let fCut := fun q => S.phi (iCut q)
  let gCut := fun q => S.OmegaSq (iCut q)/partialV D S.radius (iCut q)
  let gbCut := fun q => -2*partialU D S.radius (iCut q)
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ :=
    H c hc uIn (⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩)
      eps he' S hdomB hdomE hdB hdE p hp
  change |ge (chartE p)-gCut (chart p)| ≤ _ at h₀
  change |partialV BE ge (chartE p)-partialV Bcut gCut (chart p)| ≤ _ at h₁
  change |gbe (chartE p)-gbCut (chart p)| ≤ _ at h₂
  change |partialV BE gbe (chartE p)-partialV Bcut gbCut (chart p)| ≤ _ at h₃
  change |partialV BE phe (chartE p)-(1-eps)*partialV Bcut fCut (chart p)| ≤ _ at h₄
  change |BondiConv2.bondiN BE (gbe (chartE p)) phe (chartE p)-
    (1-eps)*BondiConv2.bondiN Bcut (gbCut (chart p)) fCut (chart p)| ≤ _ at h₅
  rw [show gCut (chart p) = g (chart p) from eG.1] at h₀
  rw [show partialV Bcut gCut (chart p) = partialV BD g (chart p) from eG.2.1] at h₁
  rw [show gbCut (chart p) = gb (chart p) from eGb.1] at h₂
  rw [show partialV Bcut gbCut (chart p) = partialV BD gb (chart p) from eGb.2.1] at h₃
  rw [show partialV Bcut fCut (chart p) = partialV BD ph (chart p) from ePhi.2.1] at h₄
  have eN : BondiConv2.bondiN Bcut (gbCut (chart p)) fCut (chart p) =
      BondiConv2.bondiN BD (gb (chart p)) ph (chart p) := by
    unfold BondiConv2.bondiN
    rw [show gbCut (chart p) = gb (chart p) from eGb.1,
      show partialV Bcut fCut (chart p) = partialV BD ph (chart p) from ePhi.2.1,
      show partialU Bcut fCut (chart p) = partialU BD ph (chart p) from ePhi.2.2]
  rw [eN] at h₅
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩

end CriticalCollapse.RrChainB
