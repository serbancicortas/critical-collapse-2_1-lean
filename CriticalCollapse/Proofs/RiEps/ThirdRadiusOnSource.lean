module

public import CriticalCollapse.Proofs.RiEps.ThirdRadiusAboveOnSource
public import CriticalCollapse.Proofs.RiEps.ThirdRadiusBeforeCharacteristic

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Filter DoubleNull NCData GammaCe Ri211 Elem
open scoped Topology

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2): the sharp third outgoing
radius weight on the whole epsilon region within the common
difference range. The shifted centre supplies the lower piece,
transport supplies the upper piece, and continuity includes the
closed centre. -/
theorem rieBC3_thirdRadius_onSource {n : ℕ} {L eta : ℝ}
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
      ∀ p ∈ D, |partialV D (partialV D (partialV D S.radiusEps)) p| ≤ C/|p.2|^2 := by
  obtain ⟨A,hA,UA,hUA,e,he,HA⟩ := rieBC3_thirdRadius_aboveCEps_onSource hn hL heta
  obtain ⟨UB,hUB,B,hB,HB⟩ := rieBC3_thirdRadius_beforeCEps hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  let U := min UA (min UB UO)
  let C := A+B
  refine ⟨C,by dsimp [C]; positivity,U,lt_min hUA (lt_min hUB.1 hUO.1),e,he,?_⟩
  intro c hc uIn hu eps heps S hDB hDE hdB hdE D p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have he16 : eps ≤ 1/16 := heps.2.le.trans ((min_le_left _ _).trans he.2)
  have ho := HO c hc uIn (liftU (by simp [U,min_le_iff])) eps
    ⟨heps.1,heps.2.trans_le (min_le_min_right _ he.2)⟩
  let a := uEps eps
  let E := regionIEps uIn a c L eps
  have hDE' : S.domainEps = E := hDE
  have hpE : p ∈ E := hDE' ▸ hp
  rcases le_or_gt a p.2 with hpAbove | hpBelow
  · exact (HA c hc uIn (liftU (min_le_left _ _)) eps heps S hDB hDE hdB hdE p hp hpAbove).trans
      (div_le_div_of_nonneg_right (by dsimp [C]; linarith only [hB]) (sq_nonneg _))
  · have H := HB c hc uIn (liftU (by simp [U,min_le_iff])) eps ⟨heps.1,he16⟩
      (hDE ▸ S.solutionEps) (hDE ▸ hdE)
    rw [← hDE] at H
    have hBC : B ≤ C := by dsimp [C]; linarith only [hA]
    have below (q : ℝ × ℝ) (hq : q ∈ D) (hs : q.1 < q.2) (hb : q.2 ≤ a) :
        |partialV D (partialV D (partialV D S.radiusEps)) q| ≤ C/|q.2|^2 :=
      (H q hq hs hb).trans (div_le_div_of_nonneg_right hBC (sq_nonneg _))
    rcases eq_or_lt_of_le hpE.2.2.1 with hpEqual | hpLt
    · let b := min a (vCurveEps c L eps p.1)
      have hpb : p.1 < b := lt_min (by linarith only [hpEqual,hpBelow]) (ho.2.1 p.1 ⟨hpE.1,hpE.2.1⟩)
      have hMap (t : ℝ) (ht : t ∈ Icc p.1 b) : (p.1,t) ∈ D := by
        change (p.1,t) ∈ S.domainEps
        rw [hDE']
        exact ⟨hpE.1,hpE.2.1,ht.1,ht.2.trans (min_le_right _ _)⟩
      let F := fun t => |partialV D (partialV D (partialV D S.radiusEps)) (p.1,t)|
      let K := fun t => C/|t|^2
      have hD := S.solutionEps.2.1
      have hf : ContinuousOn F (Icc p.1 b) :=
        (contDiffOn_partialV (n := 1)
          (contDiffOn_partialV (n := 2)
            (contDiffOn_partialV (n := 3) S.solutionEps.2.2.2.1 hD) hD) hD).continuousOn.abs.comp
          (by fun_prop) hMap
      have hpNeg : p.1 < 0 := hpE.2.1.trans_lt (uEps_neg heps.1)
      have hK : ContinuousAt K p.1 := by
        exact continuousAt_const.div (continuous_abs.continuousAt.pow 2)
          (pow_ne_zero _ (abs_pos.mpr hpNeg.ne).ne')
      have hpcl : p.1 ∈ closure (Ioo p.1 b) := by rw [closure_Ioo hpb.ne]; exact ⟨le_rfl,hpb.le⟩
      letI : NeBot (𝓝[Ioo p.1 b] p.1) := mem_closure_iff_nhdsWithin_neBot.mp hpcl
      have hBound : F p.1 ≤ K p.1 :=
        le_of_tendsto_of_tendsto ((hf p.1 ⟨le_rfl,hpb.le⟩).mono Ioo_subset_Icc_self)
          hK.continuousWithinAt (eventually_mem_nhdsWithin.mono (fun t ht =>
            below (p.1,t) (hMap t ⟨ht.1.le,ht.2.le⟩) ht.1 (ht.2.le.trans (min_le_left _ _))))
      have eP : (p.1,p.1) = p := Prod.ext rfl hpEqual
      change |partialV D (partialV D (partialV D S.radiusEps)) (p.1,p.1)| ≤ C/|p.1|^2 at hBound
      rw [eP,hpEqual] at hBound
      exact hBound
    · exact below p hp hpLt hpBelow.le

end CriticalCollapse.RiEps
