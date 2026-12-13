module

public import CriticalCollapse.Proofs.Prio7.ClippedFirstScalarTransport
public import CriticalCollapse.Proofs.RrChainB.SourceEnergyGeometry

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData RiEps Elem GammaCe

/-- RR-63-DB §1.4: the clipped weighted scalar transport with its actual
zero outgoing datum, including transport ending at the regular centre. -/
theorem rr63Db_firstScalarOffCenter {c L eps uIn : ℝ}
    (S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L)
    (hD : S.domainEps = regionIEps uIn (uEps eps) c L eps)
    (hsub : S.domainEps ⊆ S.domain) (hce : cEps c eps ≠ 0)
    (hL : L < 0) (he : 0 < eps) {d δ A B E : ℝ}
    (hd : d ∈ Ico (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hcentre : HasCenterData S.domainEps (phiCenterLog ((1-eps)*c))
      S.OmegaEpsSq S.radiusEps S.phiEps)
    (hclosure : ∀ q ∈ S.domainEps, q ∈ closure (interior S.domainEps))
    (hgap : ∀ q ∈ S.domainEps, (q.2-q.1)/4 ≤ S.radiusEps q)
    (hjets : ∀ q ∈ S.domainEps,
      partialV S.domainEps S.radiusEps q ∈ Icc (1/4) (3/4) ∧
      -partialU S.domainEps S.radiusEps q ∈ Icc (1/4) (3/4)) :
    let D := S.domainEps
    let f := scalarDifference S.phi S.phiEps eps
    let w := fun q => Real.sqrt (S.radiusEps q)*f q
    (∀ q ∈ D, |f q| ≤ 2*E*S.radiusEps q*|q.1|^δ) →
    (∀ q ∈ D, q.1 < q.2 →
      |partialU D (partialV D w) q| ≤
        A*Real.sqrt (S.radiusEps q)*|q.1/q.2|^d+B*|q.1|^δ/Real.sqrt (S.radiusEps q)) →
    ∀ p ∈ D, p.1 < p.2 →
      |partialU D f p| ≤ A/(1-d)*|p.1|+(8*B+E)*|p.1|^δ ∧
      |partialV D f p| ≤ A*|p.1/p.2|^d*|p.1|+(8*B+E)*|p.1|^δ := by
  intro D f w hf hw p hp huv
  let u := p.1
  let v := p.2
  let b := min v (uEps eps)
  have hR : p ∈ regionIEps uIn (uEps eps) c L eps := hD ▸ hp
  have hv : v < 0 := hR.2.2.2.trans_lt
    (vCurveEps_neg c L eps u hL hce (hR.2.1.trans_lt (uEps_neg he)))
  have hub : u ≤ b := le_min huv.le hR.2.1
  have hbv : b ≤ v := min_le_left _ _
  have htri := rr63Dc2I2_triangleInRegion hce (uEps_neg he) hR
  have hsU (s : ℝ) (hs : s ∈ Icc u b) : (s,v) ∈ D := by
    change (s,v) ∈ S.domainEps
    rw [hD]
    exact htri ⟨hs.1,hs.2.trans (min_le_right _ _),hs.2.trans hbv,le_rfl⟩
  have hsV (s : ℝ) (hs : s ∈ Icc u v) : (u,s) ∈ D := by
    change (u,s) ∈ S.domainEps
    rw [hD]
    exact htri ⟨le_rfl,hR.2.1,hs.1,hs.2⟩
  have hcen := hsV u ⟨le_rfl,huv.le⟩
  have hreg := S.solutionEps.2.1
  have hr : ContDiffOn ℝ 2 S.radiusEps D := S.solutionEps.2.2.2.1.of_le (by norm_num)
  have hfreg : ContDiffOn ℝ 2 f D := (S.solutionEps.2.2.2.2.1.of_le (by norm_num)).sub
    (contDiffOn_const.mul ((S.solution.2.2.2.2.1.of_le (by norm_num)).mono hsub))
  have hr1 : ContDiffOn ℝ 1 S.radiusEps D := hr.of_le (by norm_num)
  have hf1 : ContDiffOn ℝ 1 f D := hfreg.of_le (by norm_num)
  have hrU (s : ℝ) (hs : s ∈ Icc u b) : S.radiusEps (s,v) ≤ S.radiusEps (u,v) := by
    have hseg (t : ℝ) (ht : t ∈ uIcc u s) : (t,v) ∈ D := by
      rw [uIcc_of_le hs.1] at ht
      exact hsU t ⟨ht.1,ht.2.trans hs.2⟩
    have h := Energy2.integral_partialU_segment hreg hr1 (V := v) hseg
    have hneg : (∫ t in u..s, partialU D S.radiusEps (t,v)) ≤ 0 := by
      apply neg_nonneg.mp
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg hs.1 (fun t ht => by
        have hjet := (hjets _ (hsU t ⟨ht.1,ht.2.trans hs.2⟩)).2.1
        linarith only [hjet])
    linarith
  have hrV (s : ℝ) (hs : s ∈ Icc u v) : S.radiusEps (u,s) ≤ S.radiusEps (u,v) := by
    have hseg (t : ℝ) (ht : t ∈ uIcc s v) : (u,t) ∈ D := by
      rw [uIcc_of_le hs.2] at ht
      exact hsV t ⟨hs.1.trans ht.1,ht.2⟩
    have h := Energy2.integral_partialV_segment hreg hr1 (u := u) hseg
    have hpos : 0 ≤ ∫ t in s..v, partialV D S.radiusEps (u,t) :=
      intervalIntegral.integral_nonneg hs.2 (fun t ht => by
        exact (by norm_num : (0:ℝ) ≤ 1/4).trans (hjets _ (hsV t ⟨hs.1.trans ht.1,ht.2⟩)).1.1)
    linarith
  have hpbd := hsU b ⟨hub,le_rfl⟩
  have hbd : partialV D w (b,v) = 0 := by
    have hzero : S.radiusEps (b,v) = 0 → f (b,v) = 0 := by
      intro hz
      exact abs_eq_zero.mp (le_antisymm (by simpa only [hz,mul_zero,zero_mul] using hf _ hpbd)
        (abs_nonneg _))
    have hj := Rij276.sqrtProduct_partialV hreg hr1 hf1 hpbd hzero
    change partialV D w (b,v) = _ at hj
    rw [hj]
    by_cases hvb : v ≤ uEps eps
    · have hb' : b = v := min_eq_left hvb
      have hz := (hcentre.1 _ hpbd).2.mpr (show (b,v).1 = (b,v).2 from hb')
      simp [hz, hzero hz]
    · have hb' : b = uEps eps := min_eq_right (le_of_not_ge hvb)
      have hregb : (uEps eps,v) ∈ regionIEps uIn (uEps eps) c L eps := by
        simpa only [hb'] using (hD ▸ hpbd : (b,v) ∈ regionIEps uIn (uEps eps) c L eps)
      obtain ⟨hfz,hdfz⟩ := rr63C_zeroCone S hsub v ⟨hregb.2.2.1,hregb.2.2.2⟩
      simp [hb', show f (uEps eps,v) = 0 from hfz,
        show partialV S.domainEps f (uEps eps,v) = 0 from hdfz]
  have H := Prio7.r63b4_clippedFirstScalarTransport hreg hr hfreg huv hv hub hbv
    hd hδ hA hB hE hsU hsV (fun t ht => hclosure _ (hsV t ⟨ht.1.le,ht.2.le⟩))
    hgap (fun q hq => (hcentre.1 q hq).1) hrU hrV
    (fun q hq => abs_le.mpr ⟨by linarith only [(hjets q hq).2.2],
      by linarith only [(hjets q hq).2.1]⟩)
    (fun q hq => abs_le.mpr ⟨by linarith only [(hjets q hq).1.1],(hjets q hq).1.2⟩)
    hf ((hcentre.1 _ hcen).2.mpr rfl)
    (fun q hq hlt => by simpa only [abs_div] using hw q hq hlt)
    (by rw [show partialV D (fun q => Real.sqrt (S.radiusEps q)*f q) (b,v) = 0 from hbd,
      abs_zero, mul_zero])
  simpa only [abs_div,add_zero,Prod.mk.eta,u,v] using H

end CriticalCollapse.RrChainB
