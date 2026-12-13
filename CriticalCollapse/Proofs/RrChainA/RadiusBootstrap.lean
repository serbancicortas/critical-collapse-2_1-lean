module

public import CriticalCollapse.Proofs.RrChainA.AmendedSource
public import CriticalCollapse.Proofs.RrChainA.AmendedPointwise
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set NCData Elem MiscBGB GarfExact
open scoped ContDiff

/-- Graph node R63B-5 (RR-63B-STEPS L175–188).
The full R63B-3 source conclusion supplies the actual solution, including
its clipped energy, bootstrap, preliminary and improved bounds. U9-BG
provides the background radius at the paired point. The radius ratio is
restricted to off-centre points; the radius gap bounds hold on the centre
as well. -/
theorem r63b5_of_r63b3 {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hR63B3 :
      ∃ C > 0, ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n : ℝ)^2) ∧
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
      ∀ eps : ℝ, 0 < eps → eps < epsRR → uIn < uEps eps →
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        let G := regionIEps uIn (uEps eps) c Λ eps
        let ce := cEps c eps
        let f := fun q => φ q - GarfExact.phi ce q
        let δ := (1-ce^2)*(3+2*ce^2)/2
        let β := (2-alphaEps c eps)/2
        let γ := fun p => Ω p / partialV G r p
        let EΔ := fun p : ℝ × ℝ =>
          (∫ t in p.1..p.2, (partialV G f (p.1,t))^2) +
          ∫ s in p.1..min p.2 (uEps eps), (partialU G f (s,p.2))^2
        IsDoubleNullSolution 3 Λ G Ω r φ ∧
        HasCenterData G (phiCenterLog ce) Ω r φ ∧
        (∀ v, (uEps eps,v) ∈ G →
          r (uEps eps,v) = bgSourceRadius hn hΛ uIn (uEps eps,v) ∧
          φ (uEps eps,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (uEps eps,v))) ∧
        ∀ p ∈ G,
          let gap := p.2-p.1
          let x := |p.1|
          let X := x/|p.2|
          EΔ p ≤ gap*x^δ ∧
          |Real.log (γ p) - Real.log (gamma ce p)| ≤ x^β ∧
          |partialV G r p-1/2| ≤ x^β ∧
          (1/4 : ℝ) ≤ partialV G r p ∧ partialV G r p ≤ 3/4 ∧
          gap/4 ≤ r p ∧ r p ≤ 3*gap/4 ∧
          |r p-gap/2| ≤ x^β*gap ∧
          Ω p = γ p*partialV G r p ∧
          Real.exp (-1)*gamma ce p ≤ γ p ∧ γ p ≤ Real.exp 1*gamma ce p ∧
          |Real.log (2*partialV G r p)| ≤ C*(gap^2*X^(ce^2)) ∧
          |Real.log (2*partialV G r p)| ≤ C*x^(2-alphaEps c eps) ∧
          |partialV G r p-1/2| ≤ C*(gap^2*X^(ce^2)) ∧
          |partialV G r p-1/2| ≤ C*x^(2-alphaEps c eps) ∧
          |partialU G r p+1/2| ≤ C*min (gap^2*X^(ce^2)) (gap*x) ∧
          |r p-gap/2| ≤ C*min (gap^3*X^(ce^2)) (gap^2*x) ∧
          EΔ p ≤ C*(gap*x^(2*δ)) ∧
          |Real.log (γ p) - Real.log (gamma ce p)| ≤ C*x^(2-alphaEps c eps) ∧
          C⁻¹*X^(ce^2) ≤ Ω p ∧ Ω p ≤ C*X^(ce^2) ∧
          C⁻¹*X^(ce^2) ≤ γ p ∧ γ p ≤ C*X^(ce^2)) :
    ∃ C > 0, ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
      ∃ epsP4 > 0, ∃ epsRR > 0, epsRR ≤ epsP4 ∧ epsRR ≤ 1/(200*(n : ℝ)^2) ∧
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
      ∀ eps : ℝ, 0 < eps → eps < epsRR → uIn < uEps eps →
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        let G := regionIEps uIn (uEps eps) c Λ eps
        let ce := cEps c eps
        IsDoubleNullSolution 3 Λ G Ω r φ ∧ HasCenterData G (phiCenterLog ce) Ω r φ ∧
        (∀ v, (uEps eps,v) ∈ G →
          r (uEps eps,v) = bgSourceRadius hn hΛ uIn (uEps eps,v) ∧
          φ (uEps eps,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (uEps eps,v))) ∧
        ∀ p ∈ G,
          let rb := bgSourceRadius hn hΛ uIn p
          let X := |p.1|/|p.2|
          partialV G r p ∈ Icc (1/3) (3/4) ∧
          partialV G r p ∈ Icc (1/4) (3/4) ∧
          -partialU G r p ∈ Icc (1/4) (3/4) ∧
          (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 ∧
          (p.1 < p.2 → 0 < rb ∧ 0 < r p ∧ r p/rb ∈ Icc (1/3) 3) ∧
          |partialV G r p-1/2| ≤ C*(rb^2*X^(ce^2)) ∧
          C*(rb^2*X^(ce^2)) ≤ C*(rb^2*X^(c^2)) ∧
          |partialU G r p+1/2| ≤ C*min (rb^2*X^(ce^2)) (rb*|p.1|) := by
  obtain ⟨C,hC,U3,hU3,e3,he3,he3Margin,H3⟩ := hR63B3
  obtain ⟨UB,hUB,hUB1,hUBCap,e4,he4,he416,HB⟩ := r63b5_backgroundGap hn hΛ
  obtain ⟨US,hUS,_,HSmall⟩ := r63b5_uniformErrorSmallness hn hC
  let U := min U3 (min UB US)
  let epsRR := min e3 e4
  have hUbg : U ≤ UB := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨9*C,by positivity,U,lt_min hU3 (lt_min hUB hUS),hUbg.trans hUB1,hUbg.trans hUBCap,
    e4,he4,epsRR,lt_min he3 he4,min_le_right _ _,(min_le_left _ _).trans he3Margin,?_⟩
  intro c hcSource uIn huIn huCut eps heps hepsRR hInE
  have heps3 := hepsRR.trans_le (min_le_left e3 e4)
  have heps4 := hepsRR.le.trans (min_le_right e3 e4)
  have heps16 := heps4.trans he416
  have hu3 : |uIn| ≤ U3 := huCut.trans (min_le_left _ _)
  have huB : |uIn| ≤ UB := huCut.trans hUbg
  have huS : |uIn| ≤ US := huCut.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Ω,r,φ,hs,hd,hCone,H⟩ := H3 c hcSource uIn huIn hu3 eps heps heps3 hInE
  let G := regionIEps uIn (uEps eps) c Λ eps
  have hcc : c^2 = (b0c n)^2 := hcSource.trans (b0c_sq_eq n hn).symm
  have hG : G = regionIEps uIn (uEps eps) (b0c n) Λ eps := by
    simp only [G,regionIEps,vCurveEps,zEps,alphaEps,cEps,mul_pow,hcc]
  have hB (p : ℝ × ℝ) (hp : p ∈ G) :=
    HB eps uIn heps heps4 huIn huB p (hG ▸ hp)
  have hc : c^2 = 1-1/(2*(n : ℝ)) := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [hcSource]
    field_simp
  have hce : cEps c eps ≠ 0 := by
    have hp := Ria279.r63b3srcClipped_epsParameters8 hn hΛ hcSource heps.le heps16
    have hh := (Riabc272.riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hp
    exact sq_pos_iff.mp (by linarith only [hh.1])
  have hD (p : ℝ × ℝ) (hp : p ∈ G) :
      (p.2-p.1) ≤ |p.1| ∧ 1 ≤ |p.1|/|p.2| ∧
      C*|p.1|^(2-alphaEps c eps) ≤ (1/6 : ℝ) ∧
      C*|p.1|^2 ≤ (1/4 : ℝ) := by
    have hu := hp.2.1.trans_lt (uEps_neg heps)
    have hv := hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hce hu)
    have habs : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hu,abs_of_neg huIn]
      exact neg_le_neg hp.1
    have hs := HSmall c eps |p.1| hc heps.le heps16 (abs_pos.mpr hu.ne)
      (habs.trans huS)
    refine ⟨?_,?_,hs.1,hs.2⟩
    · rw [abs_of_neg hu]
      linarith only [hv]
    · apply (le_div_iff₀ (abs_pos.mpr hv.ne)).mpr
      rw [one_mul,abs_of_neg hu,abs_of_neg hv]
      exact neg_le_neg hp.2.2.1
  have hPoint (p : ℝ × ℝ) (hp : p ∈ G) := by
    obtain ⟨hdGap,hX,hSmallV,hSmallU⟩ := hD p hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hV,hVsmall,hU,_,_,_,_,_,_,_⟩ := H p hp
    exact r63b5_pointwiseConsequences_of_estimates (c := c) (eps := eps)
      hC.le (sub_nonneg.mpr hp.2.2.1) hdGap (abs_nonneg _)
      (hB p hp).1 hX heps.le (heps16.trans (by norm_num))
      (hVsmall.trans hSmallV) hV hU hSmallU
  refine ⟨Ω,r,φ,hs,hd,hCone,?_⟩
  intro p hp rb X
  have hpnt := hPoint p hp
  have hzero : r (p.1,p.1) = 0 := by
    have hcMem := r63b5_outgoingSegment hp p.1 ⟨le_rfl,hp.2.2.1⟩
    exact (hd.1 _ hcMem).2.mpr rfl
  have hRatio := r63b5_amendedClauseC_of_dv hp
    (hs.2.2.2.1.differentiableOn (by norm_num)) hzero
    (fun q hq => (hPoint q hq).1) (hB p hp)
  refine ⟨hpnt.1,hpnt.2.1,hpnt.2.2.1,hRatio.1,hRatio.2.1,?_,
    hpnt.2.2.2.1,hpnt.2.2.2.2.1,hpnt.2.2.2.2.2⟩
  intro hpOff
  have hOff := hRatio.2.2.2.2 hpOff
  exact ⟨hOff.1,hOff.2.1,hOff.2.2.2.2.1,hOff.2.2.2.2.2⟩

end CriticalCollapse.RrChainA
