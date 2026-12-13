module

public import CriticalCollapse.Proofs.RiEps.ScalarThirdMixedWeightOnSource
public import CriticalCollapse.Proofs.RiEps.ThirdScalarWeightedCone
public import CriticalCollapse.Proofs.RiEps.ThirdScalarWeightedRectangle

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Filter DoubleNull NCData GammaCe Ri211 Elem RrChainB
open scoped Topology

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): the sharp third outgoing
scalar bound throughout the portion above the prescribed characteristic,
including the closed upper graph. -/
theorem rieBC3_thirdScalarWeighted_aboveCEps {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∃ U > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      ∀ p ∈ D, uEps eps < p.2 →
        |partialV D (partialV D (partialV D S.phiEps)) p| ≤
          C/(Real.sqrt |p.1| * Real.sqrt |p.2| * |p.2|^2) := by
  obtain ⟨N,hN,UN,hUN,e,he,HN⟩ := rieBC3_thirdScalarMixedWeight_onSource hn hL heta
  obtain ⟨J,hJ,UJ,hUJ,HJ⟩ := rieBC3_thirdScalarWeighted_onCEps hn hL
  obtain ⟨UT,hUT,HT⟩ := rieBC3_thirdScalarWeighted_aboveCharacteristic_of_rows hn hL
  obtain ⟨UB,hUB,_,HB⟩ := rr63Dc2I2_backgroundRadiusUpper hn hL
  let U := min UN (min UJ (min UT UB))
  let C := 4*J+16*N
  refine ⟨C,by dsimp [C]; positivity,U,lt_min hUN (lt_min hUJ (lt_min hUT.1 hUB)),e,he,?_⟩
  intro c hc uIn hu eps heps S hDB hDE hdB hdE D p hp hv
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have he' : eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)) :=
    ⟨heps.1,heps.2.trans_le (min_le_min_right _ he.2)⟩
  have he16 : eps ≤ 1/16 := he'.2.le.trans (min_le_left _ _)
  let b := uEps eps
  let E := regionIEps uIn b c L eps
  let z := vCurveEps c L eps p.1
  have hDE' : D = E := hDE
  have hE : p ∈ E := hDE' ▸ hp
  have huP : p.1 ∈ Icc uIn b := ⟨hE.1,hE.2.1⟩
  have hbz : b < z := hv.trans_le hE.2.2.2
  have hb0 : b < 0 := uEps_neg heps.1
  have hu0 : p.1 < 0 := huP.2.trans_lt hb0
  obtain ⟨hc0,_⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hz0 : z < 0 := vCurveEps_neg c L eps p.1 hL hce hu0
  have hK : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have hLower := epsilon_radiusLower_from_sourceData hL.le hK hce hb0 S hDB hDE rfl hdB hdE
  have hcutB : |uIn| ≤ UB := by
    rw [abs_of_neg hu.2]
    exact neg_le.mp (liftU (by simp [U,min_le_iff] : U ≤ UB)).1
  have hUpper := HB c uIn hc hu.2 hcutB S.OmegaSq S.radius S.phi
    (hDB ▸ LocRi191.gtContU_solution_two S.solution) (hDB ▸ hdB)
  rw [← hDB] at hUpper
  have hPow : 0 ≤ 1+alphaEps c eps/(cEps c eps)^2 := by unfold alphaEps; positivity
  have hcurve (s : ℝ) (hs : s ∈ Icc p.1 b) : z ≤ vCurveEps c L eps s := by
    have habs : |s| ≤ |p.1| := by
      rw [abs_of_neg (hs.2.trans_lt hb0),abs_of_neg hu0]
      exact neg_le_neg hs.1
    have hk' := (RrChainA.rrP_curveCoefficient_pos (c := c) (eps := eps) hL).le
    have hh := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) habs hPow) hk'
    simpa only [z,vCurveEps,curveCoeffEps,neg_mul] using neg_le_neg hh
  have hmap (s t : ℝ) (hs : s ∈ Icc p.1 b) (ht : t ∈ Icc b z) : (s,t) ∈ D :=
    hDE'.symm ▸ (show (s,t) ∈ E from
      ⟨huP.1.trans hs.1,hs.2,hs.2.trans ht.1,ht.2.trans (hcurve s hs)⟩)
  have hN' := HN c hc uIn (liftU (min_le_left _ _)) eps heps S hDB hDE hdB hdE
  have hJ' := HJ c hc uIn (liftU (by simp [U,min_le_iff])) eps ⟨heps.1,he16⟩ S hDB hDE hdB
  let F := fun t => |partialV D (partialV D (partialV D S.phiEps)) (p.1,t)|
  let W := fun t => C/(Real.sqrt |p.1| * Real.sqrt |t| * |t|^2)
  have bound (t : ℝ) (ht : t ∈ Ioo b z) : F t ≤ W t := by
    have ht0 := ht.2.trans hz0
    have cone : t ∈ Icc b (vCurveEps c L eps b) :=
      ⟨ht.1.le,ht.2.le.trans (hcurve b ⟨huP.2,le_rfl⟩)⟩
    have hBR := (hUpper (b,t) (S.cone t cone)).1
    have hRb := S.radius_data t cone
    have hTransport := HT c hc uIn (liftU (by simp [U,min_le_iff])) eps he'
      (O := S.OmegaEpsSq) (r := S.radiusEps) (phi := S.phiEps)
      (hDE ▸ S.solutionEps) (hDE ▸ hdE) huP ht.1 ht0 ht.2 (M := N) (C := J)
    rw [← hDE] at hTransport
    have h := hTransport hN.le hJ.le
      (fun s hs => (hLower (s,t) (hmap s t hs ⟨ht.1.le,ht.2.le⟩)).2)
      (by linarith only [hBR,hRb,sub_nonneg.mpr ht.1.le])
      (by simpa only [abs_of_neg (uEps_neg heps.1),abs_of_neg ht0] using hJ' t cone)
      (by
        intro s hs
        have hx := (hN' (s,t) (hmap s t hs ⟨ht.1.le,ht.2.le⟩) ht.1.le).2
        simpa only [abs_of_neg (hs.2.trans_lt hb0),abs_of_neg ht0] using hx)
    simpa only [F,W,C,abs_of_neg hu0,abs_of_neg ht0] using h
  have hcD := S.solutionEps.2.1
  have hF : ContinuousOn F (Icc b z) :=
    ((contDiffOn_partialV (n := 0)
      (contDiffOn_partialV (n := 1)
        (contDiffOn_partialV (n := 2) S.solutionEps.2.2.2.2.1 hcD) hcD) hcD).continuousOn.abs.comp
        (by fun_prop) (fun t ht => hmap p.1 t ⟨le_rfl,huP.2⟩ ht))
  have hW : ContinuousOn W (Icc b z) := continuousOn_const.div (by fun_prop) (by
    intro t ht
    have ht0 := ht.2.trans_lt hz0
    exact ne_of_gt (by positivity [abs_pos.mpr hu0.ne,abs_pos.mpr ht0.ne]))
  have hvcl : p.2 ∈ closure (Ioo b z) := by
    rw [closure_Ioo hbz.ne]
    exact ⟨hv.le,hE.2.2.2⟩
  let : NeBot (𝓝[Ioo b z] p.2) := mem_closure_iff_nhdsWithin_neBot.mp hvcl
  have hF' := (hF p.2 ⟨hv.le,hE.2.2.2⟩).mono Ioo_subset_Icc_self
  have hW' := (hW p.2 ⟨hv.le,hE.2.2.2⟩).mono Ioo_subset_Icc_self
  have hh := le_of_tendsto_of_tendsto hF' hW' (eventually_mem_nhdsWithin.mono bound)
  simpa only [F,W,Prod.eta] using hh

end CriticalCollapse.RiEps
