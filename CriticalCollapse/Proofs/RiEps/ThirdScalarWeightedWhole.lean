module

public import CriticalCollapse.Proofs.RiEps.ThirdScalarWeightedAbove
public import CriticalCollapse.Proofs.RiEps.ThirdScalarWeightedBelow

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Filter DoubleNull NCData GammaCe Ri211 Elem RrChainB
open scoped Topology

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): the sharp third outgoing
scalar bound on the whole epsilon development, including the centre
and the closed upper graph. -/
theorem rieBC3_thirdScalarWeighted_onSource {n : ℕ} {L eta : ℝ}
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
      ∀ p ∈ D,
        |partialV D (partialV D (partialV D S.phiEps)) p| ≤
          C/(Real.sqrt |p.1| * Real.sqrt |p.2| * |p.2|^2) := by
  obtain ⟨A,hA,UA,hUA,e,he,HA⟩ := rieBC3_thirdScalarWeighted_aboveCEps hn hL heta
  obtain ⟨UB,hUB,B,hB,HB⟩ := rieBC3_thirdScalarWeighted_beforeCEps hn hL
  obtain ⟨J,hJ,UJ,hUJ,HJ⟩ := rieBC3_thirdScalarWeighted_onCEps hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  let U := min UA (min UB (min UJ UO))
  let C := A+B+J
  refine ⟨C,by dsimp [C]; positivity,U,lt_min hUA (lt_min hUB.1 (lt_min hUJ hUO.1)),e,he,?_⟩
  intro c hc uIn hu eps heps S hDB hDE hdB hdE D p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have he' : eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)) :=
    ⟨heps.1,heps.2.trans_le (min_le_min_right _ he.2)⟩
  have he16 : eps ≤ 1/16 := he'.2.le.trans (min_le_left _ _)
  let b := uEps eps
  let E := regionIEps uIn b c L eps
  have hDE' : D = E := hDE
  have hpE : p ∈ E := hDE' ▸ hp
  rcases lt_or_ge b p.2 with habove | hbelow
  · exact (HA c hc uIn (liftU (min_le_left _ _)) eps heps S hDB hDE hdB hdE p hp habove).trans
      (div_le_div_of_nonneg_right (by dsimp [C]; linarith only [hB,hJ]) (by positivity))
  have hB' := HB c hc uIn (liftU (by simp [U,min_le_iff])) eps ⟨heps.1,he16⟩
    (hDE ▸ S.solutionEps) (hDE ▸ hdE)
  rw [← hDE] at hB'
  have bnd (q : ℝ × ℝ) (hq : q ∈ D) (hs : q.1 < q.2) (hb : q.2 ≤ b) :
      |partialV D (partialV D (partialV D S.phiEps)) q| ≤
        C/(Real.sqrt |q.1| * Real.sqrt |q.2| * |q.2|^2) :=
    (hB' q hq hs hb).trans
      (div_le_div_of_nonneg_right (by dsimp [C]; linarith only [hA,hJ]) (by positivity))
  rcases eq_or_lt_of_le hpE.2.2.1 with heq | hlt
  · have ho := (HO c hc uIn (liftU (by simp [U,min_le_iff])) eps he').2.1 p.1 ⟨hpE.1,hpE.2.1⟩
    rcases lt_or_ge p.1 b with hstrict | hdiag
    · let z := min b (vCurveEps c L eps p.1)
      have hPz : p.1 < z := lt_min hstrict ho
      have hmap (t : ℝ) (ht : t ∈ Icc p.1 z) : (p.1,t) ∈ D :=
        hDE'.symm ▸ (show (p.1,t) ∈ E from
          ⟨hpE.1,hpE.2.1,ht.1,ht.2.trans (min_le_right _ _)⟩)
      let F := fun t => |partialV D (partialV D (partialV D S.phiEps)) (p.1,t)|
      let W := fun t => C/(Real.sqrt |p.1| * Real.sqrt |t| * |t|^2)
      have hdc := S.solutionEps.2.1
      have hF : ContinuousOn F (Icc p.1 z) :=
        ((contDiffOn_partialV (n := 0) (contDiffOn_partialV (n := 1)
          (contDiffOn_partialV (n := 2) S.solutionEps.2.2.2.2.1 hdc) hdc) hdc).continuousOn.abs.comp
          (by fun_prop) hmap)
      have hneg : z < 0 := (min_le_left _ _).trans_lt (uEps_neg heps.1)
      have hW : ContinuousOn W (Icc p.1 z) := continuousOn_const.div (by fun_prop) (by
        intro t ht
        have ha := abs_pos.mpr (hPz.trans hneg).ne
        have ht' := abs_pos.mpr (ht.2.trans_lt hneg).ne
        exact ne_of_gt (by positivity))
      have hcl : p.1 ∈ closure (Ioo p.1 z) := by
        rw [closure_Ioo hPz.ne]
        exact ⟨le_rfl,hPz.le⟩
      let : NeBot (𝓝[Ioo p.1 z] p.1) := mem_closure_iff_nhdsWithin_neBot.mp hcl
      have hBound : ∀ t ∈ Ioo p.1 z, F t ≤ W t :=
        fun t ht => bnd (p.1,t) (hmap t ⟨ht.1.le,ht.2.le⟩) ht.1 (ht.2.le.trans (min_le_left _ _))
      have hh := le_of_tendsto_of_tendsto
        ((hF p.1 ⟨le_rfl,hPz.le⟩).mono Ioo_subset_Icc_self)
        ((hW p.1 ⟨le_rfl,hPz.le⟩).mono Ioo_subset_Icc_self)
        (eventually_mem_nhdsWithin.mono hBound)
      have ep : (p.1,p.1) = p := Prod.ext rfl heq
      change |partialV D (partialV D (partialV D S.phiEps)) (p.1,p.1)| ≤
        C/(Real.sqrt |p.1| * Real.sqrt |p.1| * |p.1|^2) at hh
      rw [ep] at hh
      simpa only [heq] using hh
    · have hb : p.1 = b := le_antisymm hpE.2.1 hdiag
      have ep : (b,b) = p := Prod.ext hb.symm (hb.symm.trans heq)
      have hcone : b ∈ Icc b (vCurveEps c L eps b) := ⟨le_rfl,by simpa only [hb] using ho.le⟩
      have h := HJ c hc uIn (liftU (by simp [U,min_le_iff])) eps ⟨heps.1,he16⟩ S
        hDB hDE hdB b hcone
      rw [ep] at h
      have h' := h.trans (div_le_div_of_nonneg_right
        (show J ≤ C by dsimp [C]; linarith only [hA,hB])
        (show 0 ≤ Real.sqrt |b| * Real.sqrt |b| * |b|^2 by positivity))
      simpa only [hb,← heq] using h'
  · exact bnd p hp hlt hbelow

end CriticalCollapse.RiEps
