module

public import CriticalCollapse.Proofs.RrChainB.CBootstrapLog
public import CriticalCollapse.Proofs.RrChainB.FromFullC
public import CriticalCollapse.Proofs.Prio7.SourceDeltaContract

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- Graph node RR-63-C (P63-65-RERUNS §3.3, Step C3):
the actual logarithmic gamma difference, with the centre value derived
from the gauge, improves the I-d bootstrap from one to one half.
The input quantitative bounds are the outgoing energy and the radius
outputs of the other bootstrap steps. -/
theorem rr63C_sourceLogBootstrap {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))))
    (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ U > 0, ∃ eB > 0, ∀ c uIn eps : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      uIn ∈ Ico (-U) 0 → eps ∈ Ioo 0 (min eB (eps1 uIn)) →
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let g := fun q => S.OmegaSq q/partialV D S.radius q
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      let dl := logarithmicGammaDifference g ge eps
      let df := scalarDifference S.phi S.phiEps eps
      let dr := radiusDifference S.radius S.radiusEps
      ∀ p ∈ D,
        (∀ q ∈ deltaTriangle (uEps eps) p,
          |dr q| ≤ K*eps*(S.radius q)^2*|q.1| ∧
          |partialV D dr q| ≤ K*eps*(S.radius q)^2*|q.1/q.2|^(c^2+theta)) →
        deltaEnergy D df (uEps eps) p ≤ M*eps^2*S.radius p*|p.1|^(3-c^2-2*(c^2)^2-4*theta) →
        |dl p| ≤ (1/2)*eps*|p.1|^(2-c^2*(c^2+1)-4*theta) := by
  obtain ⟨B,hB,UB,hUB,hUB1,HB⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨k,hk,_,_,HC⟩ := Rrx294.rrP_uniformCurveCoefficient hn hL
  let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : 0 < d := div_pos (by linarith only [hnR]) (by positivity)
  have hdprod : d*(2*(n:ℝ)) = 2*(n:ℝ)-1 := by dsimp [d]; field_simp
  have htn := (le_div_iff₀ (show 0 < 40*(n:ℝ) by positivity)).mp ht.2
  have ha : d+theta < 1 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*(n:ℝ) by positivity)).mp
    nlinarith only [hdprod,htn]
  obtain ⟨UL,hUL,HL⟩ := rr63C_logBootstrapStep (s := d) (k := k)
    hd0 ht.1 ha hK (zero_le_one.trans hB) hM hk
  let U := min UB (min UL (1/(K+1)))
  let eB := min (1/16 : ℝ) (1/(16*(1+|Real.log (|L|)/Real.log 4|)))
  have hU1 : U ≤ 1 := (min_le_left _ _).trans hUB1
  have heB16 : eB ≤ 1/16 := min_le_left _ _
  have heBP : eB ≤ 1/(16*(1+|Real.log (|L|)/Real.log 4|)) := min_le_right _ _
  refine ⟨U,lt_min hUB (lt_min hUL (by positivity)),eB,
    lt_min (by norm_num) (by positivity),?_⟩
  intro c uIn eps hc hu he S hdomB hdomE hdB hdE D g ge dl df dr p hp hR hEnergy
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hTail' : U ≤ min UL (1/(K+1)) := min_le_right _ _
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have he16 : eps ≤ 1/16 := ((he.2.trans_le (min_le_left _ _)).le).trans heB16
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have heP := ((he.2.trans_le (min_le_left _ _)).le).trans heBP
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hsh := Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hsh.2.2.2.1])
  have hcommon : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1 heP
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hpB : p ∈ regionK (c^2) (curveCoeffEps c L 0/4) uIn := hdomB ▸ hcommon hp
  have hpu := hpR.2.1.trans_lt (uEps_neg he.1)
  have hpv := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hpu)
  have hUq : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hpu,abs_of_neg hu.2]
    exact neg_le_neg hpR.1
  have hp1 : |p.1| ≤ 1 := (hUq.trans hcut).trans hU1
  have hcurve : k*|p.1|^(c^2+2) ≤ |p.2| := by
    have H := hpR.2.2.2
    rw [RrChainA.rrP_curveFormula hce] at H
    rw [abs_of_neg hpv]
    have Hp := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hpu.ne) hp1
      (show (cEps c eps)^2+2 ≤ c^2+2 by linarith only [hsh.2.2.2.2.1])
    have Hk := mul_le_mul (HC c eps hc he.1.le he16).1 Hp
      (Real.rpow_nonneg (abs_nonneg _) _) (RrChainA.rrP_curveCoefficient_pos hL).le
    exact Hk.trans (by linarith only [H])
  have hTri : deltaTriangle (uEps eps) p ⊆ D := by
    change deltaTriangle (uEps eps) p ⊆ S.domainEps
    rw [hdomE]
    exact rr63Dc2I2_triangleInRegion hce (uEps_neg he.1) hpR
  have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D :=
    hTri ⟨le_rfl,hpR.2.1,ht'.1,ht'.2⟩
  have hsB := S.solution
  have hdB' := hdB
  rw [hdomB] at hsB hdB'
  have hs2 : IsDoubleNullSolution 2 L
      (regionK (c^2) (curveCoeffEps c L 0/4) uIn) S.OmegaSq S.radius S.phi :=
    ⟨le_rfl,hsB.2.1,hsB.2.2.1.of_le (by norm_num),hsB.2.2.2.1.of_le (by norm_num),
      hsB.2.2.2.2.1.of_le (by norm_num),hsB.2.2.2.2.2⟩
  have hKc : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have Hrad := rr63Dc2I2_backgroundRadiusGeometry (uE := uEps eps) hKc hL.le hs2 hdB'
  have hposE := rr63Dc2I2_epsilonRadiusLower hL.le hKc hce (uEps_neg he.1) S hdomB hdomE rfl hdB hdE
  have hBR := HB U eB (min_le_left _ _) heB16 heBP c hc uIn hu eps he S hdomB hdomE hdB
  let b := fun q => partialV D (fun z => (1-eps)*S.phi z) q
  have hRv (q : ℝ × ℝ) (hq : q ∈ D) : 1/4 ≤ partialV D S.radius q :=
    (by norm_num : (1/4 : ℝ) ≤ 1/2).trans (hBR q hq).2.2.2.2.2.2.1
  have hPhi := S.solutionEps.2.2.2.2.1
  have hPhiS : ContDiffOn ℝ 3 (fun q => (1-eps)*S.phi q) D :=
    contDiffOn_const.mul (S.solution.2.2.2.2.1.mono hcommon)
  have hdf : ContDiffOn ℝ 2 df D := (hPhi.sub hPhiS).of_le (by norm_num)
  have hdg : ContDiffOn ℝ 3 g D := (S.solution.2.2.1.mono hcommon).div
    (contDiffOn_partialV (S.solution.2.2.2.1.mono hcommon) S.solutionEps.2.1)
    (fun q hq => ne_of_gt (by linarith only [hRv q hq]))
  obtain ⟨hge,hge0⟩ := rr63E_actualGammaRegularity hL.le hce (uEps_neg he.1) S hdomE rfl hdE
  have hg0 (q : ℝ × ℝ) (hq : q ∈ D) : 0 < g q :=
    div_pos (S.solution.2.2.2.2.2.1 q (hcommon hq)) (by linarith only [hRv q hq])
  have hdl : ContDiffOn ℝ 2 dl D := by
    have hglog := hdg.log (fun q hq => (hg0 q hq).ne')
    have hgelog := hge.log (fun q hq => (hge0 q hq).ne')
    change ContDiffOn ℝ 2 (fun q => Real.log (ge q)-
      (eps*(2-eps)*Real.log 2+(1-eps)^2*Real.log (g q))) D
    exact (hgelog.sub (contDiffOn_const.add (contDiffOn_const.mul hglog))).of_le (by norm_num)
  have hz : dl (p.1,p.1) = 0 := by
    have hC := hseg p.1 ⟨le_rfl,hpR.2.2.1⟩
    have hb := hdB.2 (p.1,p.1) (hcommon hC) rfl
    have hec := hdE.2 (p.1,p.1) hC rfl
    have hg2 : g (p.1,p.1) = 2 := by
      dsimp only [g]
      rw [Model2.partialV_subset hcommon S.solutionEps.2.1 hC
        (S.solution.2.2.2.1.differentiableOn (by norm_num) _ (hcommon hC)),hb.1,hb.2.2.2.2.1]
      norm_num
    have hge2 : ge (p.1,p.1) = 2 := by dsimp only [ge]; rw [hec.1,hec.2.2.2.2.1]; norm_num
    dsimp only [dl,logarithmicGammaDifference]
    rw [hg2,hge2]
    ring
  have hδ := Prio7.rrF1D_sourceContract hn hL hc hU1 heB16 heBP
    uIn hu eps he S hdomB hdomE hdB hdE
  have hKsmall : K*|uIn| ≤ 1 := by
    have H := (hcut.trans (hTail'.trans (min_le_right _ _)))
    have HH := (le_div_iff₀ (show 0 < K+1 by positivity)).mp H
    nlinarith only [HH,abs_nonneg uIn]
  have hd_eq : d = c^2 := hc.symm
  have HL' := HL (D := D) (r := S.radius) (rE := S.radiusEps) (f := df) (ell := dl) (b := b)
    (u := p.1) (v := p.2) (uE := uEps eps) (eps := eps)
    S.solutionEps.2.1 hdf hdl hpR.2.2.1 hpv hpR.2.1 hp1
    ((hUq.trans hcut).trans (hTail'.trans (min_le_left _ _)))
    (by rw [hd_eq]; exact hcurve) ⟨he.1.le,he1⟩ hseg hz (Hrad p hpB).1
  rw [hd_eq] at HL'
  apply HL' ?_ ?_ hEnergy
  · intro t ht'
    let q := (p.1,t)
    have hqT : q ∈ deltaTriangle (uEps eps) p := ⟨le_rfl,hpR.2.1,ht'.1.le,ht'.2.le⟩
    have hqD := hTri hqT
    have hqB : q ∈ regionK (c^2) (curveCoeffEps c L 0/4) uIn := hdomB ▸ hcommon hqD
    have hqV := lt_trans ht'.2 hpv
    obtain ⟨hRq,hgap,_⟩ := Hrad q hqB
    have hRpos : 0 < S.radius q := by dsimp only [q,Prod.fst,Prod.snd] at hgap; linarith only [hgap,ht'.1]
    have hRtop := (Hrad p hpB).2.2 q hqT
    have hrU : S.radius q ≤ |p.1| := (hBR q hqD).2.2.2.2.2.1
    obtain ⟨hDr,hDrV⟩ := hR q hqT
    have hDr' := (le_abs_self (dr q)).trans hDr
    have hdrV : partialV D dr q = partialV D S.radiusEps q-partialV D S.radius q :=
      partialV_sub (S.solutionEps.2.1 q hqD)
        (S.solutionEps.2.2.2.1.differentiableOn (by norm_num) q hqD)
        ((S.solution.2.2.2.1.differentiableOn (by norm_num)).mono hcommon q hqD)
    have heqf : partialV D df q = partialV D S.phiEps q-b q :=
      partialV_sub (S.solutionEps.2.1 q hqD)
        (hPhi.differentiableOn (by norm_num) q hqD) (hPhiS.differentiableOn (by norm_num) q hqD)
    have hpE := (hposE q hqD).1
    have hrEp : S.radiusEps q ≤ 3*S.radius q := by
      have H₁ : K*S.radius q ≤ 1 :=
        (mul_le_mul_of_nonneg_left (hrU.trans hUq) hK).trans hKsmall
      have H₂ : eps*|p.1| ≤ 1 := by
        nlinarith only [mul_le_mul he1 hp1 (abs_nonneg p.1) (by norm_num : (0:ℝ) ≤ 1)]
      have H₃ := mul_le_mul H₁ H₂
        (mul_nonneg he.1.le (abs_nonneg p.1)) (by norm_num : (0:ℝ) ≤ 1)
      have H₄ := mul_le_mul_of_nonneg_right H₃ hRq
      change S.radiusEps q-S.radius q ≤ K*eps*(S.radius q)^2*|p.1| at hDr'
      nlinarith only [H₄,hDr',hRq]
    have hb : |b q| ≤ B*|p.1|^(-(1:ℝ)/2)*|t|^(-(1:ℝ)/2) := by
      have H := (hBR q hqD).2.1
      have hφ := (S.solution.2.2.2.2.1.mono hcommon).differentiableOn (by norm_num) q hqD
      dsimp only [b]
      rw [GT03.partialV_const_mul (1-eps) (S.solutionEps.2.1 q hqD) hφ,abs_mul,
        abs_of_nonneg (sub_nonneg.mpr he1)]
      calc
        _ ≤ 1*(B*|q.1*q.2|^(-1/2:ℝ)) :=
          mul_le_mul (by linarith only [he.1]) H (abs_nonneg _) (by norm_num)
        _ = _ := by
          dsimp only [q,Prod.fst,Prod.snd]
          rw [one_mul,abs_mul,Real.mul_rpow (abs_nonneg p.1) (abs_nonneg t),mul_assoc]
    refine ⟨hRq,hRtop,(hdE.1 q hqD).1,hrEp,hRv q hqD,by linarith only [hpE],
      hDr,by rw [← hdrV]; exact hDrV,hb,?_⟩
    have H := (hδ.1 q hqD).2.1
    change partialV D dl q = _ at H
    rw [H,heqf]
    change _ = (S.radiusEps q/partialV D S.radiusEps q)*(b q+(partialV D S.phiEps q-b q))^2-
      (S.radius q/partialV D S.radius q)*(b q)^2
    change (S.radiusEps q/partialV D S.radiusEps q-S.radius q/partialV D S.radius q)*
      (partialV D S.phiEps q)^2+
      (S.radius q/partialV D S.radius q)*(partialV D S.phiEps q-b q)*
        (partialV D S.phiEps q+b q) = _
    ring
  · exact (hBR p hp).2.2.2.2.2.1

end CriticalCollapse.RrChainB
