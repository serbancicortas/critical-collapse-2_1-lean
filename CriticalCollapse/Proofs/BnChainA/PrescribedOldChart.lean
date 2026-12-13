module

public import CriticalCollapse.Proofs.BnChainA.SourceChartContinuation
public import CriticalCollapse.Proofs.BnChainA.CoordinateInverse

@[expose] public section

namespace CriticalCollapse.BnChainA

open Set Filter Topology B0 BnChainB DoubleNull GammaCe Geom

private theorem spliceOutgoingCharts {A L C B : ℝ} (hAL : A < L) (hLC : L < C)
    (hCB : C < B) {H K : ℝ → ℝ}
    (hH : ContDiffOn ℝ 4 H (Icc A C)) (hK : ContDiffOn ℝ 4 K (Icc L B))
    (hpH : ∀ x ∈ Icc A C, 0 < derivWithin H (Icc A C) x)
    (hpK : ∀ x ∈ Icc L B, 0 < derivWithin K (Icc L B) x)
    (hEq : EqOn K H (Icc L C)) :
    let G := fun x => if x ≤ L then H x else K x
    EqOn G H (Icc A C) ∧ EqOn G K (Icc L B) ∧
    IsIncrDiffeoOn 4 G (Function.invFunOn G (Icc A B)) (Icc A B) (Icc (H A) (K B)) := by
  intro G
  let S := Icc A B
  have hL (x : ℝ) (hx : x ∈ Icc A C) : G x = H x := by
    by_cases hxL : x ≤ L
    · exact ite_eq_left hxL
    · exact (ite_eq_right hxL).trans (hEq ⟨le_of_not_ge hxL,hx.2⟩)
  have hR (x : ℝ) (hx : x ∈ Icc L B) : G x = K x := by
    by_cases hxL : x ≤ L
    · exact (ite_eq_left hxL).trans (hEq ⟨hx.1,hxL.trans hLC.le⟩).symm
    · exact ite_eq_right hxL
  have hDiff : ContDiffOn ℝ 4 G S := by
    intro x hx
    by_cases hxC : x < C
    · have hMem : Icc A C ∈ 𝓝[S] x := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hxC)] with y hy hyC
        exact ⟨hy.1,hyC.le⟩
      have hG := (hH x ⟨hx.1,hxC.le⟩).mono_of_mem_nhdsWithin hMem
      exact hG.congr_of_eventuallyEq (Filter.mem_of_superset hMem fun y hy => hL y hy) (hL x ⟨hx.1,hxC.le⟩)
    · have hxL : L < x := hLC.trans_le (le_of_not_gt hxC)
      have hMem : Icc L B ∈ 𝓝[S] x := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hxL)] with y hy hyL
        exact ⟨hyL.le,hy.2⟩
      have hG := (hK x ⟨hxL.le,hx.2⟩).mono_of_mem_nhdsWithin hMem
      exact hG.congr_of_eventuallyEq (Filter.mem_of_superset hMem fun y hy => hR y hy) (hR x ⟨hxL.le,hx.2⟩)
  have hPos (x : ℝ) (hx : x ∈ S) : 0 < derivWithin G S x := by
    have hd := hDiff.differentiableOn (by norm_num) x hx
    by_cases hxC : x ≤ C
    · have hxs : x ∈ Icc A C := ⟨hx.1,hxC⟩
      rw [← derivWithin_subset (Icc_subset_Icc le_rfl hCB.le)
        (uniqueDiffOn_Icc (hAL.trans hLC) x hxs) hd,derivWithin_congr hL (hL x hxs)]
      exact hpH x hxs
    · have hxs : x ∈ Icc L B := ⟨hLC.le.trans (le_of_not_ge hxC),hx.2⟩
      rw [← derivWithin_subset (Icc_subset_Icc hAL.le le_rfl)
        (uniqueDiffOn_Icc (hLC.trans hCB) x hxs) hd,derivWithin_congr hR (hR x hxs)]
      exact hpK x hxs
  have hG := (bnc01_compact_diffeomorphism (hAL.trans (hLC.trans hCB)) hDiff hPos).1
  rw [hL A ⟨le_rfl,(hAL.trans hLC).le⟩,hR B ⟨(hLC.trans hCB).le,le_rfl⟩] at hG
  exact ⟨hL,hR,hG⟩

/-- The attained whole-cone chart extends to the centre endpoint of the
fixed initial cone. On the overlap both formulas are the same negative
power chart. This gives a single C4 coordinate across the two interfaces
for the source polygon of BND-O1 (BNC-D-BOUNDS L.303–317). -/
theorem bndO1_extended_prescribed_chart {n : ℕ} (hn : 1 ≤ n)
    {uIn t b V₀ : ℝ} (hu : uIn < t) (htb : t < b) (hb : b < 0) (hV₀ : 0 < V₀)
    {K Ki : ℝ → ℝ}
    (hK : IsIncrDiffeoOn 4 K Ki (Icc (b0VGamma n t) V₀) (Icc t (K V₀)))
    (hEq : EqOn K (inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VGamma n b))) :
    let A := b0VGamma n uIn
    let L := b0VGamma n t
    let Y := K V₀
    ∃ G : ℝ → ℝ,
      EqOn G K (Icc L V₀) ∧
      (∀ u ∈ Icc uIn t, G (b0VGamma n u) = u) ∧
      IsIncrDiffeoOn 4 G (Function.invFunOn G (Icc A V₀)) (Icc A V₀) (Icc uIn Y) ∧
      paperChartDomain (Icc uIn t) (Icc A V₀) G (kM uIn t Y) = bndRetainedOldV n uIn t V₀ ∧
      IsNullReparam 4 id id G (Function.invFunOn G (Icc A V₀)) (Icc uIn t) (Icc uIn t)
        (Icc A V₀) (Icc uIn Y) (bndRetainedOldV n uIn t V₀) (kM uIn t Y) := by
  intro A L Y
  let C := b0VGamma n b
  let H := bnc01CommonCoordinate n b
  let G := fun x => if x ≤ L then H x else K x
  have ht := htb.trans hb
  have hIn := hu.trans ht
  have hAL : A < L := (b0Vchart_lt_iff hn hIn ht).2 hu
  have hLC : L < C := (b0Vchart_lt_iff hn ht hb).2 htb
  have hCB : C < V₀ := (b0Vchart_neg hb).trans hV₀
  have hH := (bnc01_common_compact_charts hn hb (hAL.trans hLC)).1
  have hHC (u : ℝ) (hu' : u ≤ b) : H (b0VGamma n u) = u := bnc01_common_centre hn hb hu'
  have hCommon (x : ℝ) (hx : x ∈ Icc L C) : K x = H x := by
    have hx0 : x < 0 := hx.2.trans_lt (b0Vchart_neg hb)
    have hid := b0Vchart_b0vOfV hn hx0
    have hu' : b0vOfV n x ≤ b := (b0Vchart_le_iff hn (b0vOfV_neg hx0) hb).1 (hid.symm ▸ hx.2)
    have hh := hHC _ hu'
    change H (b0Vchart n (b0vOfV n x)) = _ at hh
    rw [hid] at hh
    exact (hEq hx).trans ((inverseOutgoingChart_eq_b0vOfV n x).trans hh.symm)
  obtain ⟨hLeft,hRight,hG⟩ := spliceOutgoingCharts hAL hLC hCB hH.contDiffOn hK.contDiffOn
    (fun x hx => hH.derivWithin_pos (by norm_num) hx)
    (fun x hx => hK.derivWithin_pos (by norm_num) hx) hCommon
  have hGA : H A = uIn := hHC _ (hu.trans htb).le
  have hG' : IsIncrDiffeoOn 4 G (Function.invFunOn G (Icc A V₀)) (Icc A V₀) (Icc uIn Y) := by
    change IsIncrDiffeoOn 4 G (Function.invFunOn G (Icc A V₀)) (Icc A V₀) (Icc (H A) Y) at hG
    rwa [hGA] at hG
  have hc (u : ℝ) (hu' : u ∈ Icc uIn t) : G (b0VGamma n u) = u := by
    have hu0 := hu'.2.trans_lt ht
    have huL : b0VGamma n u ≤ L := (b0Vchart_le_iff hn hu0 ht).2 hu'.2
    exact (ite_eq_left huL).trans (hHC _ (hu'.2.trans htb.le))
  have hcentre (u : ℝ) (hu' : u ∈ Icc uIn t) : b0VGamma n u ∈ Icc A V₀ := by
    have hu0 := hu'.2.trans_lt ht
    exact ⟨(b0Vchart_le_iff hn hIn hu0).2 hu'.1,(b0Vchart_neg hu0).le.trans hV₀.le⟩

  have hInto : kM uIn t Y ⊆ Icc uIn t ×ˢ Icc uIn Y :=
    fun _ hp => ⟨⟨hp.1,hp.2.1⟩,hp.1.trans hp.2.2.1,hp.2.2.2⟩
  have hDom : paperChartDomain (Icc uIn t) (Icc A V₀) G (kM uIn t Y) =
      bndRetainedOldV n uIn t V₀ := by
    ext p
    constructor
    · intro hp
      have hu' := hp.1.1
      have hc' := hc p.1 hu'
      refine ⟨hu'.1,hu'.2,?_,hp.1.2.2⟩
      by_contra! hh
      have hm := hG'.strictMonoOn hp.1.2 (hcentre p.1 hu') hh
      rw [hc'] at hm
      exact hm.not_ge hp.2.2.2.1
    · intro hp
      have hu' : p.1 ∈ Icc uIn t := ⟨hp.1,hp.2.1⟩
      have hC' := hcentre p.1 hu'
      have hp' : p.2 ∈ Icc A V₀ := ⟨hC'.1.trans hp.2.2.1,hp.2.2.2⟩
      have hm := hG'.strictMonoOn.monotoneOn hC' hp' hp.2.2.1
      rw [hc p.1 hu'] at hm
      exact ⟨⟨hu',hp'⟩,hu'.1,hu'.2,hm,(hG'.mapsTo hp').2⟩
  refine ⟨G,hRight,hc,hG',hDom,?_⟩
  rw [← hDom]
  exact bn05_chart_from_diffeo ordConnected_Icc
    (show (Icc uIn t).Nontrivial from ⟨uIn,⟨le_rfl,hu.le⟩,t,⟨hu.le,le_rfl⟩,hu.ne⟩)
    hG' hInto

end CriticalCollapse.BnChainA
