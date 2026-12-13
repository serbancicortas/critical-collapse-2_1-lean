module

public import CriticalCollapse.Proofs.BnChainA.EpsilonCoordinate

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology RiiEps
open scoped ContDiff

/-- Graph node BNC-01, uniform C4 transitions V-epsilon <-> xi
(manuscript L.2585). The source common chart
and its inverse are composed with the actual epsilon power chart.
Both inverse identities, both C4 regularities and one bound for all
eight derivative rows are proved on a compact negative range. The
constant is chosen before epsilon, and includes the moving image range. -/
theorem bnc01_uniform_first_charts {n : ℕ} (hn : 4 ≤ n)
    {vStar a b A B : ℝ} (hvStar : vStar < 0) (ha : 0 < a)
    (hab : a ≤ b) (hb : b < 1) (hAB : A < B) (hB : B < 0) :
    let H := bnc01CommonCoordinate n vStar
    let G := Function.invFunOn H (Icc A B)
    ∃ C > 0, ∀ ε ∈ Icc a b,
      DoubleNull.IsIncrDiffeoOn 4 (firstChartCoordinate n ε ∘ G)
        (H ∘ bnc01FirstInverse n ε) (Icc (H A) (H B))
          (Icc (firstChartCoordinate n ε A) (firstChartCoordinate n ε B)) ∧
      ∀ j : ℕ, j ≤ 4 →
        (∀ ξ ∈ Icc (H A) (H B),
          |iteratedDerivWithin j (firstChartCoordinate n ε ∘ G) (Icc (H A) (H B)) ξ| ≤ C) ∧
        (∀ W ∈ Icc (firstChartCoordinate n ε A) (firstChartCoordinate n ε B),
          |iteratedDerivWithin j (H ∘ bnc01FirstInverse n ε)
            (Icc (firstChartCoordinate n ε A) (firstChartCoordinate n ε B)) W| ≤ C) := by
  intro H G
  have hn1 : 1 ≤ n := by omega
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hcH,hmH,hpH⟩ := bnc01_common_smooth hn1 hvStar
  have hdH := (bnc01_common_compact_charts hn1 hvStar hAB).1
  have hξ : H A < H B := hmH hAB
  let D := Ioo (0:ℝ) 1 ×ˢ Icc (H A) (H B)
  let F := fun p : ℝ × ℝ => firstChartCoordinate n p.1 (G p.2)
  have hG : ContDiffOn ℝ 4 (fun p : ℝ × ℝ => G p.2) D :=
    hdH.contDiffOn_inv.comp (by fun_prop) (fun _ hp => hp.2)
  have hF : ContDiffOn ℝ 4 F D := by
    have hq : ContDiffOn ℝ 4 (fun p : ℝ × ℝ =>
        1+(2*(n:ℝ)-1)*p.1*(2-p.1)) D := by fun_prop
    exact ((hG.neg).rpow hq (fun p hp =>
      (neg_pos.mpr ((hdH.mapsTo_inv hp.2).2.trans_lt hB)).ne')).neg
  have hJ : Icc a b ⊆ Ioo (0:ℝ) 1 := fun ε hε => ⟨ha.trans_le hε.1,hε.2.trans_lt hb⟩
  obtain ⟨CF,hCF,hFb⟩ := bnc01_uniform_slice_jets hξ
    ((uniqueDiffOn_Ioo 0 1).prod (uniqueDiffOn_Icc hξ))
    (isCompact_Icc.prod isCompact_Icc) (fun p hp => ⟨hJ hp.1,hp.2⟩) hF
  obtain ⟨L,R,hLR,hR,hRange⟩ := bnc01_first_common_range hnR ha hab hb hAB hB
  let E := Ioo (0:ℝ) 1 ×ˢ Iio (0:ℝ)
  let Q := fun p : ℝ × ℝ => H (bnc01FirstInverse n p.1 p.2)
  have hQ : ContDiffOn ℝ ∞ Q E :=
    hcH.comp_contDiffOn (bnc01_first_joint_smooth hnR).2
  obtain ⟨CQ,hCQ,hQb⟩ := bnc01_uniform_slice_jets hLR
    ((uniqueDiffOn_Ioo 0 1).prod (uniqueDiffOn_Iio 0))
    (isCompact_Icc.prod isCompact_Icc)
    (fun p hp => ⟨hJ hp.1,hp.2.2.trans_lt hR⟩) (hQ.of_le (by simp) : ContDiffOn ℝ 4 Q E)
  refine ⟨max CF CQ,hCF.trans_le (le_max_left _ _),?_⟩
  intro ε hε
  have hdF := bnc01_first_diffeomorphism hnR (hJ hε).1.le (hJ hε).2.le hAB hB
  have hd := bnc01_diffeomorphism_comp hdH.symm hdF
  refine ⟨hd,?_⟩
  intro j hj
  refine ⟨fun ξ hξ => (hFb ε hε j hj ξ hξ).trans (le_max_left _ _),?_⟩
  intro W hW
  have hLeft := hRange ε hε A ⟨le_rfl,hAB.le⟩
  have hRight := hRange ε hε B ⟨hAB.le,le_rfl⟩
  have hsub : Icc (firstChartCoordinate n ε A) (firstChartCoordinate n ε B) ⊆ Icc L R :=
    fun x hx => ⟨hLeft.1.trans hx.1,hx.2.trans hRight.2⟩
  have hWA : firstChartCoordinate n ε A < firstChartCoordinate n ε B :=
    hdF.strictMonoOn ⟨le_rfl,hAB.le⟩ ⟨hAB.le,le_rfl⟩ hAB
  have hAt (x : ℝ) (hx : x ∈ Icc L R) :
      ContDiffAt ℝ 4 (fun z => Q (ε,z)) x := by
    have hp : (ε,x) ∈ E := ⟨hJ hε,hx.2.trans_lt hR⟩
    have he : IsOpen E := isOpen_Ioo.prod isOpen_Iio
    exact ((hQ.of_le (by simp) : ContDiffOn ℝ 4 Q E).contDiffAt
      (he.mem_nhds hp)).comp x (by fun_prop)
  change |iteratedDerivWithin j (fun z => Q (ε,z))
    (Icc (firstChartCoordinate n ε A) (firstChartCoordinate n ε B)) W| ≤ max CF CQ
  rw [bnc01_interval_jets_restrict hLR hWA hsub hj hAt W hW]
  exact (hQb ε hε j hj W (hsub hW)).trans (le_max_right _ _)

end CriticalCollapse.BnChainA
