module

public import CriticalCollapse.Proofs.EpsChainA.SourceDataAssembly
public import CriticalCollapse.Proofs.B0ChainB.Chain

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set Filter Topology B0 B0x287 Elem DoubleNull
open scoped ContDiff

section
variable {n : ℕ} {Λ κ uIn V0 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
variable
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))


include hn hΛ huIn hV0 hB0SOL hB0EXTPOS

/-- Graph node P:non-collapsing-data-on-uepsilon-definition (L2303–2328):
the actual background supplies every trace hypothesis of the characteristic
construction. The complete B0-SOL and B0-EXTPOS conclusions are retained;
MONO, one-sided derivative positivity, centre vanishing and overlap identities
are derived internally. C4/C3 regularity includes the point V=0. -/
theorem nonCollapsingData_backgroundTraces_of_fullInputs
    {a VC : ℝ} (ha : a ∈ Ico uIn 0) (hVC : VC < 0)
    (hstart : a < GammaCe.inverseOutgoingChart n VC) :
    ContDiffOn ℝ ∞ (fun v => r (a,b0Vchart n v)) (Ico a 0) ∧
    ContDiffOn ℝ ∞ (fun v => φ (a,b0Vchart n v)) (Ico a 0) ∧
    ContDiffOn ℝ 4 (fun V => r (a,V)) (Icc VC V0) ∧
    ContDiffOn ℝ 3 (fun V => φ (a,V)) (Icc VC V0) ∧
    (∀ v ∈ Ico a 0, 0 < derivWithin (fun t => r (a,b0Vchart n t)) (Ico a 0) v) ∧
    (∀ V ∈ Icc VC V0, 0 < derivWithin (fun t => r (a,t)) (Icc VC V0) V) ∧
    (∀ V ∈ Ico VC 0, r (a,V) = r (a,b0Vchart n (GammaCe.inverseOutgoingChart n V))) ∧
    (∀ V ∈ Ico VC 0, φ (a,V) = φ (a,b0Vchart n (GammaCe.inverseOutgoingChart n V))) ∧
    r (a,b0Vchart n a) = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hm := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hB0SOL
  have hPaper := B0ChainB.paperChart_solutionAndPartialV hn huIn hV0 hB0SOL.1
  have hmap : MapsTo (fun v : ℝ => (a,v)) (Ico a 0) (b0D uIn) :=
    fun v hv => ⟨ha.1,hv.1,hv.2⟩
  have hR : ContDiffOn ℝ ∞ (fun p => r (toUV n p)) (b0D uIn) := by
    apply contDiffOn_infty.mpr
    exact fun k => (hB0SOL.2.1 k).2.1
  have hP : ContDiffOn ℝ ∞ (fun p => φ (toUV n p)) (b0D uIn) := by
    apply contDiffOn_infty.mpr
    exact fun k => (hB0SOL.2.1 k).2.2
  have hLVC : b0VGamma n a < VC := by
    have hi : b0vOfV n VC < 0 := b0vOfV_neg hVC
    have hs : a < b0vOfV n VC := by
      simpa only [← GammaCe.inverseOutgoingChart_eq_b0vOfV] using hstart
    have hh := (b0Vchart_lt_iff hn1 ha.2 hi).mpr hs
    simpa only [b0VGamma,b0Vchart_b0vOfV hn1 hVC] using hh
  have hmapV : MapsTo (fun V : ℝ => (a,V)) (Icc VC V0) (b0P n uIn V0) :=
    fun V hV => ⟨ha.1,ha.2,hLVC.le.trans hV.1,hV.2⟩
  have hRV := hB0SOL.1.2.2.2.1
  refine ⟨hR.comp (contDiffOn_const.prodMk contDiffOn_id) hmap,
    hP.comp (contDiffOn_const.prodMk contDiffOn_id) hmap,
    hRV.comp (contDiffOn_const.prodMk contDiffOn_id) hmapV,
    hB0SOL.1.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmapV,
    ?_,?_,?_,?_,(hB0SOL.2.2 a ha).1⟩
  · intro v hv
    have hd := (B0.hasDerivWithinAt_vslice
      (hR.differentiableOn (by simp) _ (hmap hv)) hmap).derivWithin
        (uniqueDiffOn_Ico a 0 v hv)
    change derivWithin (fun t => r (a,b0Vchart n t)) (Ico a 0) v = _ at hd
    rw [hd]
    linarith only [(hm (a,v) (hmap hv)).2.1]
  · intro V hV
    have hd := (B0.hasDerivWithinAt_vslice
      (hRV.differentiableOn (by norm_num) _ (hmapV hV)) hmapV).derivWithin
        (uniqueDiffOn_Icc (hVC.trans hV0) V hV)
    rw [hd]
    by_cases hneg : V < 0
    · let v := b0vOfV n V
      have hv : v ∈ Ico a 0 := by
        refine ⟨?_,b0vOfV_neg hneg⟩
        apply (b0Vchart_le_iff hn1 ha.2 (b0vOfV_neg hneg)).mp
        simpa only [b0Vchart_b0vOfV hn1 hneg,b0VGamma] using
          hLVC.le.trans hV.1
      have hh := hPaper.2 (a,v) (hmap hv)
      have hpos : 0 < partialV (b0D uIn) (fun q => r (toUV n q)) (a,v) := by
        linarith only [(hm (a,v) (hmap hv)).2.1]
      rw [hh] at hpos
      have hJ : 0 < 2*(n : ℝ)*|b0VGamma n v|^(2*(n : ℝ)-1) := by
        have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        exact mul_pos (by positivity)
          (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg hv.2).ne) _)
      have hnum : 0 < partialV (b0P n uIn V0) r (toUV n (a,v)) := by
        rcases div_pos_iff.mp hpos with h | h
        · exact h.1
        · linarith only [h.2,hJ]
      simpa only [toUV,v,b0Vchart_b0vOfV hn1 hneg] using hnum
    · have hpE : (a,V) ∈ regionExt uIn V0 := ⟨ha.1,ha.2,le_of_not_gt hneg,hV.2⟩
      have hsub : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
        ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
      rw [← Model2.partialV_subset hsub (CovRootA.uniqueDiffOn_regionExt hV0) hpE
        (hRV.differentiableOn (by norm_num) _ (hmapV hV))]
      exact (hB0EXTPOS (a,V) hpE).2.trans_le (hB0EXTPOS (a,V) hpE).1
  · intro V hV
    rw [GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hV.2]
  · intro V hV
    rw [GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hV.2]

end
end CriticalCollapse.EpsChainA
