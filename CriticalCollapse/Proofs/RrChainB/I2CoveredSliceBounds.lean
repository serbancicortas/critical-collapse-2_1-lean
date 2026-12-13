module

public import CriticalCollapse.Proofs.RrChainB.CSourceLapse
public import CriticalCollapse.Proofs.RrChainB.I2SliceData
public import CriticalCollapse.Proofs.Riabc272.RegionRegular

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- RR-63-DC2-I2, the Region I continuation input (RR-63A-CLOSE §3,
P63-65-RERUNS §3.3): one finite lapse bound holds on every fully
covered incoming slice of a fixed mixed development. Compactness uses
only the fixed background majorant, not an unknown extension of the
perturbed fields. -/
theorem rr63Dc2I2_lapseOnCoveredSlices {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ U > 0, U ≤ 1/2 ∧ ∃ e > 0, e ≤ 1/16 ∧
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let b := vCurveEps c L eps a
      let BG := regionK (c^2) (curveCoeffEps c L 0/4) uIn
      ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L BG O r phi →
      HasCenterData BG (phiCenterLog c) O r phi →
      ∀ X : ℝ, b ≤ X → a < b →
      ∀ XL : ℝ → ℝ × ℝ × ℝ,
      (∀ v ∈ Icc a b, (XL v).1 = r (a,v) ∧ (XL v).2.2 = (1-eps)*phi (a,v)) →
      ∀ m : LocRi191.BackwardDevelopment 3 L (Geom.kM uIn a X) (Geom.dataM uIn a X)
        centerLine (phiCenterLog (cEps c eps))
        (fun p => Real.exp (Gcc258.mixedDatum a (phiCenterLog (cEps c eps)) XL p).2.1)
        (fun p => (Gcc258.mixedDatum a (phiCenterLog (cEps c eps)) XL p).1)
        (fun p => (Gcc258.mixedDatum a (phiCenterLog (cEps c eps)) XL p).2.2),
      HasCenterData m.domain (phiCenterLog (cEps c eps)) m.lapse m.radius m.scalar →
      ∃ M ≥ 1, ∀ t ∈ Ioo uIn a,
        regionIEps t a c L eps ⊆ m.domain →
        ∀ p ∈ regionIEps t a c L eps, m.lapse p ≤ M := by
  obtain ⟨C,hC,UL,hUL,hUL1,e,he,he16,heP,HL⟩ := rr63C_sourceLapseMajorant hn hL ht
  obtain ⟨_,_,Khi,hKhi,HK⟩ := Rrx294.rrP_uniformCurveCoefficient hn hL
  let UC := 1/(2*Khi+1)
  have hUC : 0 < UC := by dsimp [UC]; positivity
  have hUC1 : UC ≤ 1 := by
    dsimp [UC]
    rw [div_le_one (by positivity)]
    linarith only [hKhi]
  have hKUC : Khi*UC < 1 := by
    dsimp [UC]
    rw [mul_one_div,div_lt_iff₀ (by positivity)]
    linarith only [hKhi]
  let U := min UL UC
  refine ⟨U,lt_min hUL hUC,(min_le_left _ _).trans hUL1,e,he,he16,?_⟩
  intro c hc uIn hu eps heps a b BG O r phi hs hd X hbX hab XL htr m hm
  let D := regionIEps uIn a c L eps
  have huUL : uIn ∈ Ico (-UL) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have hu1 : -1 < uIn := by
    have H := (min_le_left UL UC).trans hUL1
    linarith only [hu.1,H]
  have hua : uIn < a := ((bn01_between_iff hu.2 hu1 heps.1).mpr
    (heps.2.trans_le (min_le_right _ _))).1
  have ha : a < 0 := uEps_neg heps.1
  have hE16 : eps ≤ 1/16 := heps.2.le.trans ((min_le_left _ _).trans he16)
  have hEP : eps ≤ 1/(16*(1+|Real.log (|L|)/Real.log 4|)) :=
    heps.2.le.trans ((min_le_left _ _).trans heP)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 heps.1.le hE16).2.2.2.1])
  have hK : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have hDBG : D ⊆ BG := RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1
    heps.1 hE16 hu1.le hEP
  obtain ⟨hDc,_⟩ := rr63Dc2I2_regionCompactPast ha hbX
  let rv := partialV BG r
  let g := fun p => O p/rv p
  let W := fun p : ℝ × ℝ =>
    Real.exp (C*eps*|p.1|^(2-c^2*(c^2+1)-4*theta)+
      |eps*(2-eps)*Real.log 2|+(1-eps)^2*|Real.log (g p)|)*
    (|rv p|+C*eps*(r p)^2*|p.1/p.2|^(c^2+theta))
  have hpu (p : ℝ × ℝ) (hp : p ∈ D) : p.1 < 0 := hp.2.1.trans_lt ha
  have hpv (p : ℝ × ℝ) (hp : p ∈ D) : p.2 < 0 :=
    hp.2.2.2.trans_lt (vCurveEps_neg c L eps _ hL hce (hpu p hp))
  have hRV : ContinuousOn rv D :=
    (contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1).continuousOn.mono hDBG
  have hg := (rr63E_backgroundGammaRegularity hK hL.le hs hd).2.1.continuousOn.mono hDBG
  have hW : ContinuousOn W D := by
    have hU : ContinuousOn (fun p : ℝ × ℝ => |p.1|^(2-c^2*(c^2+1)-4*theta)) D :=
      continuousOn_fst.abs.rpow_const (fun p hp => Or.inl (abs_pos.mpr (hpu p hp).ne).ne')
    have hX : ContinuousOn (fun p : ℝ × ℝ => |p.1/p.2|^(c^2+theta)) D :=
      (continuousOn_fst.div continuousOn_snd (fun p hp => (hpv p hp).ne)).abs.rpow_const
        (fun p hp => Or.inl (abs_pos.mpr (div_ne_zero (hpu p hp).ne (hpv p hp).ne)).ne')
    exact (Real.continuous_exp.comp_continuousOn (((continuousOn_const.mul hU).add continuousOn_const).add
      (continuousOn_const.mul hg.abs))).mul
      (hRV.abs.add ((continuousOn_const.mul ((hs.2.2.2.1.continuousOn.mono hDBG).pow 2)).mul hX))
  obtain ⟨M,hM⟩ := hDc.bddAbove_image hW
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro t ht hcov p hp
  have ht0 : t < 0 := ht.2.trans ha
  have ht1 : -1 < t := hu1.trans ht.1
  have huT : t ∈ Ico (-UL) 0 := ⟨huUL.1.trans ht.1.le,ht0⟩
  have heT : eps ∈ Ioo 0 (min e (eps1 t)) :=
    ⟨heps.1,lt_min (heps.2.trans_le (min_le_left _ _))
      ((bn01_between_iff ht0 ht1 heps.1).mp ⟨ht.2,ha⟩)⟩
  let BT := regionK (c^2) (curveCoeffEps c L 0/4) t
  have hBT : BT ⊆ BG := fun q hq => ⟨ht.1.le.trans hq.1,hq.2⟩
  have hP1 : (curveCoeffEps c L 0/4)*|t|^(c^2+1) < 1 := by
    have htUC : |t| ≤ UC := by
      rw [abs_of_neg ht0]
      have hU := min_le_right UL UC
      linarith only [ht.1,hu.1,hU]
    have hpw := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ht0.ne)
      (htUC.trans hUC1) (show (1:ℝ) ≤ c^2+1 by linarith only [sq_nonneg c])
    rw [Real.rpow_one] at hpw
    have hKB : curveCoeffEps c L 0/4 ≤ Khi := by
      have H := (HK c 0 hc le_rfl (by norm_num)).2
      linarith only [H,hK]
    exact (mul_le_mul hKB (hpw.trans htUC) (Real.rpow_nonneg (abs_nonneg t) _) hKhi.le).trans_lt hKUC
  have hBU : UniqueDiffOn ℝ BT := Riabc272.riaBc_region_uniqueDiff (sq_nonneg c) hK ht0 hP1
  have hsT := Model2.isDoubleNullSolution_mono hs hBT hBU
  have hdT := LocRi191.hasCenterData_restrict (LocRi191.gtContU_solution_two hs) hd hBT hBU
  have hDT : regionIEps t a c L eps ⊆ BT :=
    RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 heps.1 hE16 ht1.le hEP
  have hcone (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ BT ∧ 0 < partialV BT r (a,v) := by
    have hvT : (a,v) ∈ regionIEps t a c L eps := ⟨ht.2.le,le_rfl,hv.1,hv.2⟩
    exact ⟨hDT hvT,by linarith only [Prio7.rr63B_backgroundOutgoingLower hK hL.le hsT hdT _ (hDT hvT)]⟩
  obtain ⟨S,hS,hSE,hO,hr,hphi,hOE,hrE,hphiE,hcB,hcE⟩ :=
    rr63Dc2I2_restrictMixedSlice ht.2 ha hL hce rfl hab hbX hsT hdT hcone htr m hm hcov
  have hpS : p ∈ S.domainEps := hSE ▸ hp
  have H := HL c hc t huT eps heT S hS hSE hcB hcE p hpS
  have hJ : partialV S.domain S.radius p = rv p := by
    rw [hS,hr]
    exact Model2.partialV_subset hBT hBU (hDT hp)
      (hs.2.2.2.1.differentiableOn (by norm_num) p (hBT (hDT hp)))
  rw [hr] at hJ
  simp only [hOE,hO,hr] at H
  rw [hJ] at H
  have hpD : p ∈ D := ⟨ht.1.le.trans hp.1,hp.2⟩
  exact (H.trans (hM ⟨p,hpD,rfl⟩)).trans (le_max_right _ _)

end CriticalCollapse.RrChainB
