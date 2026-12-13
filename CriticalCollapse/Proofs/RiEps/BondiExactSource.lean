module

public import CriticalCollapse.Proofs.RiEps.BondiRestrictedSource
public import CriticalCollapse.Proofs.RiEps.BondiC3Regularity
public import CriticalCollapse.Proofs.RrChainA.TableActual
public import CriticalCollapse.Proofs.RrChainA.CurveComparison

@[expose] public section
namespace CriticalCollapse.RiEps

open Set DoubleNull NCData GammaCe Ri211 Elem

/-- Graph node RIE-BC3 (RIEPS-CLOSE §§5.2–5.3): the exact cubic
BCL and one-null formulas on the whole prescribed Region I radial image.
The radius and all three Bondi fields have their source-domain derivatives,
including on the centre, seam and initial slice. -/
theorem rieBC3_exactConversions_onSource {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ U ∈ Ioc (0 : ℝ) (1/2),
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn ∈ Ico (-U) (0 : ℝ),
      ∀ eps ∈ Ioo (0 : ℝ) (min (1/16) (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData
        (uEps eps) (vCurveEps c Lambda eps (uEps eps)) eps Lambda,
      S.domain = regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c Lambda eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps))
        S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let r := S.radiusEps
      let phi := S.phiEps
      let g := fun q => S.OmegaEpsSq q / partialV D r q
      let bar := fun q => -2*partialU D r q
      let chart := Gt36.bondiMap r
      let BE := chart '' D
      let inv := Function.invFunOn chart D
      let phiB := fun q => phi (inv q)
      let barB := fun q => bar (inv q)
      let nf := fun q => BondiConv2.bondiN BE (barB q) phiB q
      BijOn chart D BE ∧ UniqueDiffOn ℝ BE ∧
      (∀ f ∈ ({phi,g,bar} : Set (ℝ × ℝ → ℝ)),
        let F := fun q => f (inv q)
        ContDiffOn ℝ 3 F BE ∧ ∀ p ∈ D,
          let P := partialV D r p
          let h := partialV D (partialV D r) p
          let j := partialV D (partialV D (partialV D r)) p
          let a := partialV D f p
          let b := partialV D (partialV D f) p
          let d := partialV D (partialV D (partialV D f)) p
          F (chart p) = f p ∧
          partialV BE F (chart p) = a/P ∧
          partialV BE (partialV BE F) (chart p) = b/P^2-h*a/P^3 ∧
          partialV BE (partialV BE (partialV BE F)) (chart p) =
            d/P^3-3*h*b/P^4-j*a/P^4+3*h^2*a/P^5) ∧
      ∀ p ∈ D,
        nf (chart p) = partialU D phi p ∧
        partialV BE nf (chart p) = partialV D (partialU D phi) p / partialV D r p ∧
        partialV BE (partialV BE nf) (chart p) =
          partialV D (partialV D (partialU D phi)) p/(partialV D r p)^2 -
          partialV D (partialV D r) p*partialV D (partialU D phi) p/(partialV D r p)^3 := by
  obtain ⟨U,hU,_⟩ := epsilonRegion_uniform_order hn hLambda
  refine ⟨U,hU,?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D r phi g bar chart BE inv phiB barB nf
  obtain ⟨hc0,_⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := mul_ne_zero
    (by have hcap := he.2.trans_le (min_le_left _ _); linarith only [hcap])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hK : 0 < curveCoeffEps c Lambda 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hLambda) (by norm_num)
  have hLower := epsilon_radiusLower_from_sourceData hLambda.le hK hce
    (uEps_neg he.1) S hdomB hdomE rfl hdB hdE
  have hP : ∀ p ∈ D, 1/4 ≤ partialV D r p :=
    fun p hp => (by norm_num : (1 : ℝ)/4 ≤ 1/2).trans (hLower p hp).1
  have hpos : ∀ p ∈ D, 0 < partialV D r p :=
    fun p hp => lt_of_lt_of_le (by norm_num) (hP p hp)
  obtain ⟨hcompact,hsections⟩ := epsilonRegion_compact_slices uIn (uEps eps) c Lambda eps
  rw [← hdomE] at hcompact hsections
  have hs := S.solutionEps
  have hD := hs.2.1
  have hr : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hphi : ContDiffOn ℝ 3 phi D := hs.2.2.2.2.1
  have hg : ContDiffOn ℝ 3 g D := hs.2.2.1.div
    (contDiffOn_partialV hs.2.2.2.1 hD) (fun p hp => (hpos p hp).ne')
  have hbar : ContDiffOn ℝ 3 bar D :=
    contDiffOn_const.mul (contDiffOn_partialU hs.2.2.2.1 hD)
  have hchart := Gt36.gt36_compact_chart hD hcompact hsections hr hpos
  have hBE := bondiImage_uniqueDiffOn hD (hr.differentiableOn (by norm_num))
    (fun p hp => (hpos p hp).ne')
  refine ⟨hchart.1,hBE,?_,(bondi_oneN_on_compactImage hD hcompact hsections hr hphi hpos).2⟩
  intro f hf
  have hf3 : ContDiffOn ℝ 3 f D := by
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact hphi
    · exact hg
    · exact hbar
  obtain ⟨hF,H⟩ := bcl_on_compactBondiImage hD hcompact hsections hr hf3 hP
  exact ⟨hF,fun p hp => ⟨(H p hp).1,(H p hp).2.1,(H p hp).2.2.1,(H p hp).2.2.2.1⟩⟩

end CriticalCollapse.RiEps
