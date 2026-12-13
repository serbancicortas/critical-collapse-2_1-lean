module

public import CriticalCollapse.Proofs.RiEps.HigherEpsilonRows
public import CriticalCollapse.Proofs.RiEps.PureVRadiusOnSource

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData GammaCe Ri211 Elem

/-- RIE-HU, epsilon case: all incoming U1–U11 rows and the pure
outgoing fourth-radius row under one intrinsic cutoff and the literal
epsilon range. -/
theorem rieHU_epsilonRows_withPureV_onSource {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∃ U > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let l := fun q => Real.log (S.OmegaEpsSq q)
      let r := S.radiusEps
      let f := S.phiEps
      let g := fun q => S.OmegaEpsSq q/partialV D r q
      let h := fun q => Real.log (g q)
      ∀ p ∈ D,
        let u := |p.1|
        let v := |p.2|
        let X := |p.1/p.2|
        |partialU D l p| ≤ C/u ∧
        |partialU D (partialU D r) p| ≤ C*min (r p*X^(c^2)) u ∧
        |partialU D (partialU D f) p| ≤ C/u^2*X^(1/2:ℝ) ∧
        |partialU D (partialU D (partialV D f)) p| ≤ C/u^3*X^(3/2:ℝ) ∧
        r p*|partialU D (partialU D (partialV D f)) p| ≤ C/u^2*X^(1/2:ℝ) ∧
        |partialU D (partialU D l) p| ≤ C/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialV D l)) p| ≤ C/(u^2*v) ∧
        |partialU D (partialU D (partialU D r)) p| ≤ C*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D (partialV D r))) p| ≤ C*X^(c^2)/u*(1+Real.log X) ∧
        |partialU D (partialU D (partialV D (partialV D r))) p| ≤ C*X^(c^2)/v ∧
        |partialU D (partialV D (partialV D (partialV D r))) p| ≤ C*X^(c^2+1)/v ∧
        |partialU D (partialU D (partialU D f)) p| ≤ C/u^3*X^(3/2:ℝ) ∧
        |partialU D (partialU D (partialU D l)) p| ≤ C/u^3*X ∧
        |partialU D (partialU D (partialU D (partialU D r))) p| ≤ C/u^3*X^(3/2:ℝ) ∧
        |partialU D h p| ≤ C/u ∧
        |partialU D (partialU D h) p| ≤ C/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D h)) p| ≤ C/u^3*X ∧
        |partialU D (partialV D h) p| ≤ C/(u*v) ∧
        |partialU D g p| ≤ C*X^(c^2)/u ∧
        |partialU D (partialU D g) p| ≤ C*X^(c^2)/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D g)) p| ≤ C*X^(c^2)/u^3*X ∧
        |partialU D (partialU D (partialV D g)) p| ≤ C*X^(c^2)/(u^2*v)*X
        ∧ |partialV D (partialV D (partialV D (partialV D r))) p| ≤ C/v^3 := by
  obtain ⟨A,hA,UA,hUA,HA⟩ := rieHU_epsilonIncomingRows_onSource hn hL heta
  obtain ⟨B,hB,UB,hUB,e,he,HB⟩ := rieHU_pureVRadius_onSource hn hL heta
  obtain ⟨T,hT,HT⟩ := epsilonCap_from_coneCutoff he.1
  let U := min UA (min UB T)
  refine ⟨A+B,add_pos hA hB,U,lt_min hUA (lt_min hUB.1 hT.1),?_⟩
  intro c hc uIn hu eps heps S hDB hDE hdB hdE D l r f g h p hp u v X
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have he' := HT uIn (liftU (by simp [U,min_le_iff])) eps heps
  have hI := HA c hc uIn (liftU (min_le_left _ _)) eps heps S hDB hDE hdB hdE p hp
  have hR := HB c hc uIn (liftU (by simp [U,min_le_iff])) eps he' S hDB hDE hdB hdE p hp
  have hAp : A ≤ A+B := le_add_of_nonneg_right hB.le
  have hBp : B ≤ A+B := le_add_of_nonneg_left hA.le
  have hRG : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  have hUp := hRG.2.1.trans_lt (uEps_neg heps.1)
  obtain ⟨hc0,_⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := mul_ne_zero
    (by linarith only [heps.2.trans_le (min_le_left (1/16:ℝ) (eps1 uIn))])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hVp := hRG.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hUp)
  have hu0 : 0 < u := abs_pos.mpr hUp.ne
  have hv0 : 0 < v := abs_pos.mpr hVp.ne
  have hX1 : 1 ≤ X := by
    dsimp [X]
    rw [abs_div,one_le_div (show 0 < |p.2| from hv0),abs_of_neg hUp,abs_of_neg hVp]
    exact neg_le_neg hRG.2.2.1
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  have hlog : 0 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX1]
  have hmin : 0 ≤ min (r p*X^(c^2)) u := le_min (mul_nonneg (hdE.1 p hp).1 (by positivity)) hu0.le
  obtain ⟨h1,h2,h3,h4,h4r,h5,h5v,h6,h6v,h6vv,h6vvv,h7,h8,h9,h10a,h10b,h10c,h10d,h11a,h11b,h11c,h11d⟩ := hI
  exact ⟨h1.trans (by gcongr),h2.trans (by gcongr),h3.trans (by gcongr),h4.trans (by gcongr),
    h4r.trans (by gcongr),h5.trans (by gcongr),h5v.trans (by gcongr),h6.trans (by gcongr),
    h6v.trans (by gcongr),h6vv.trans (by gcongr),h6vvv.trans (by gcongr),h7.trans (by gcongr),
    h8.trans (by gcongr),h9.trans (by gcongr),h10a.trans (by gcongr),h10b.trans (by gcongr),
    h10c.trans (by gcongr),h10d.trans (by gcongr),h11a.trans (by gcongr),h11b.trans (by gcongr),
    h11c.trans (by gcongr),h11d.trans (by gcongr),hR.trans (by gcongr)⟩

end CriticalCollapse.RiEps
