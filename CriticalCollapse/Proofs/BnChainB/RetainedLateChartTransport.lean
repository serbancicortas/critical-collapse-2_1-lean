module

public import CriticalCollapse.Proofs.BnChainB.RetainedChartTransport
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function B0 B0x287 BnChainA DoubleNull Elem Geom RrChainD Rrx294

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, P₅/P₆).
The actual common and normalized integral charts transfer the retained
solution's pure and mixed jets on both native late rectangles. The
physical zero edge and the right cutoff are included in their proper
within-domain derivative sets. -/
theorem bncdCH_on_retained_late_pieces {n : ℕ} {Λ M : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hM : 0 ≤ M) :
    ∃ U > 0, ∃ e > 0, ∀ uIn ∈ Ico (-U) 0, ∀ {V0 κ : ℝ}, 0 < V0 →
    ∀ {Ω r φ : ℝ × ℝ → ℝ},
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
    (∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2)) →
    ∀ {εa εb vStar : ℝ}, 0 < εa → vStar < 0 →
    (∀ ε ∈ Icc εa εb, ε ≤ e ∧ ε < eps1 uIn ∧ uEps ε ≤ vStar) →
    ∃ C > 0, ∀ ε ∈ Icc εa εb, ∀ left : Bool, ∀ cut ∈ Ioc (0 : ℝ) V0,
      let t := uEps ε
      let a := b0VGamma n t
      let z := epsilonVSeam n (b0c n) Λ ε
      let l := if left then z else 0
      let b := if left then 0 else cut
      let I := Icc uIn t
      let H := bnc01CommonCoordinate n vStar
      let S := Icc (H a) (H V0)
      let F := fun V => ∫ s in (0:ℝ)..V,
        (2*|t|^(b0c n^2)/(Ω (t,s)/partialV (b0P n uIn V0) r (t,s)))^(ε*(2-ε))
      let T := Icc (F a) (F V0)
      let xi := H ∘ invFunOn F (Icc a V0)
      let P := kM uIn t (H cut)
      let Q := I ×ˢ Icc (H l) (H b)
      let D := I ×ˢ Icc (F l) (F b)
      ∀ Ωe re φe : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ P Ωe re φe →
      let Ωw := paperChartLapse T xi Ωe
      let rw := paperChartField xi re
      let φw := paperChartField xi φe
      let ellw := fun p => Real.log (Ωw p)
      let ell := fun p => Real.log (Ωe p)
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ D,
        |((partialV D)^[j] rw) p| + |((partialV D)^[j] φw) p| +
        |((partialV D)^[j] ellw) p| ≤ M) →
      (∀ j : ℕ, j ≤ 2 → ∀ p ∈ D,
        |partialU D ((partialV D)^[j] rw) p| +
        |partialU D ((partialV D)^[j] φw) p| +
        |partialU D ((partialV D)^[j] ellw) p| ≤ M) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ Q,
        |((partialV Q)^[j] re) p| + |((partialV Q)^[j] φe) p| +
        |((partialV Q)^[j] ell) p| ≤ C) ∧
      ∀ j : ℕ, j ≤ 2 → ∀ p ∈ Q,
        |partialU Q ((partialV Q)^[j] re) p| +
        |partialU Q ((partialV Q)^[j] φe) p| +
        |partialU Q ((partialV Q)^[j] ell) p| ≤ C := by
  obtain ⟨U,hU,e,he,_,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  let U' := min U (1/2)
  refine ⟨U',lt_min hU (by norm_num),e,he,?_⟩
  intro uIn hu V0 κ hV0 Ω r φ hSol hExt εa εb vStar hεa hStar hE
  have huAbs : |uIn| ≤ U' := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have hu₁ : -1 < uIn := by
    have hh := huAbs.trans (min_le_right U (1/2))
    rw [abs_of_neg hu.2] at hh
    linarith only [hh]
  have hTime (ε : ℝ) (he : ε ∈ Icc εa εb) : uEps ε ∈ Ioo uIn 0 :=
    (bn01_between_iff hu.2 hu₁ (hεa.trans_le he.1)).2 (hE ε he).2.1
  obtain ⟨K,hK,_,_,hCharts⟩ := bncdCH_compact_common_to_late_chart hn hΛ hu.2 hV0
    hSol hExt hu₁ hεa hStar (fun ε he => ⟨(hTime ε he).1.le,(hTime ε he).2⟩)
  obtain ⟨C,hC,hTransfer⟩ := bncdCH_on_retained_piece K M hK hM
  refine ⟨C,hC,?_⟩
  intro ε hε left cut hCut t a z l b I H S F T xi P Q D Ωe re φe hSolE Ωw rw φw ellw ell hPure hMixed
  have ht := hTime ε hε
  obtain ⟨_,_,_,haz,hzV⟩ := hSeam uIn hu.2 (huAbs.trans (min_le_left _ _))
    ε (hεa.trans_le hε.1) (hE ε hε).1 ht.1
  have hz0 : z < 0 := hzV.trans (b0Vchart_neg (b0vC_neg n hΛ ht.2))
  have ha0 : a < 0 := haz.trans hz0
  have hal : a ≤ l := by
    cases left
    · exact ha0.le
    · exact haz.le
  have hlb : l < b := by
    cases left
    · exact hCut.1
    · exact hz0
  have hbCut : b ≤ cut := by
    cases left
    · exact le_rfl
    · exact hCut.1.le
  have hl : l ∈ Icc a V0 := ⟨hal,hlb.le.trans (hbCut.trans hCut.2)⟩
  have hb : b ∈ Icc a V0 := ⟨hal.trans hlb.le,hbCut.trans hCut.2⟩
  have hn₁ : 1 ≤ n := by omega
  have hH := (bnc01_common_smooth hn₁ hStar).2.1
  have hHa : H a = t := bnc01_common_centre hn₁ hStar (hE ε hε).2.2
  let x := F ∘ invFunOn H (Icc a V0)
  obtain ⟨hChart,hAt,_,hLow,hJets,_,_⟩ := hCharts ε hε
  have hQBox : Q ⊆ I ×ˢ S := fun p hp =>
    ⟨hp.1,(hH.monotone hal).trans hp.2.1,hp.2.2.trans (hH.monotone hb.2)⟩
  have hQSub : Q ⊆ P := fun p hp =>
    ⟨hp.1.1,hp.1.2,hp.1.2.trans (hHa ▸ (hH.monotone hal).trans hp.2.1),
      hp.2.2.trans (hH.monotone hbCut)⟩
  have hI : (I : Set ℝ).Nontrivial := ⟨uIn,⟨le_rfl,ht.1.le⟩,t,⟨ht.1.le,le_rfl⟩,ht.1.ne⟩
  have hQUD : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc ht.1).prod (uniqueDiffOn_Icc (hH hlb))
  have hQCl : Q ⊆ closure (interior Q) := by
    change Icc uIn t ×ˢ Icc (H l) (H b) ⊆ closure (interior (Icc uIn t ×ˢ Icc (H l) (H b)))
    rw [interior_prod_eq,closure_prod_eq,interior_Icc,interior_Icc,closure_Ioo ht.1.ne,
      closure_Ioo (hH hlb).ne]
  have hNative : paperChartDomain I T xi Q = D := by
    have hxl : x (H l) = F l := hAt l hl
    have hxb : x (H b) = F b := hAt b hb
    have hS₁ : H l ∈ S := ⟨hH.monotone hl.1,hH.monotone hl.2⟩
    have hS₂ : H b ∈ S := ⟨hH.monotone hb.1,hH.monotone hb.2⟩
    have hT₁ : F l ∈ T := hxl ▸ hChart.mapsTo hS₁
    have hT₂ : F b ∈ T := hxb ▸ hChart.mapsTo hS₂
    ext p
    constructor
    · intro hp
      have hpQ : (p.1,xi p.2) ∈ Q := hp.2
      have hx := hChart.rightInvOn hp.1.2
      exact ⟨hpQ.1,by
        rw [← hxl,← hxb,← hx]
        exact ⟨hChart.strictMonoOn.monotoneOn hS₁ (hChart.mapsTo_inv hp.1.2) hpQ.2.1,
          hChart.strictMonoOn.monotoneOn (hChart.mapsTo_inv hp.1.2) hS₂ hpQ.2.2⟩⟩
    · intro hp
      have hpT : p.2 ∈ T := ⟨hT₁.1.trans hp.2.1,hp.2.2.trans hT₂.2⟩
      have hlInv : xi (F l) = H l := hxl ▸ hChart.leftInvOn hS₁
      have hbInv : xi (F b) = H b := hxb ▸ hChart.leftInvOn hS₂
      exact ⟨⟨hp.1,hpT⟩,hp.1,
        hlInv ▸ hChart.symm.strictMonoOn.monotoneOn hT₁ hpT hp.2.1,
        hbInv ▸ hChart.symm.strictMonoOn.monotoneOn hpT hT₂ hp.2.2⟩
  have hTransfer' := hTransfer Λ I S T x xi Q P Ωe re φe ordConnected_Icc hI
    hChart hQBox hQSub hQUD hQCl hSolE hLow (fun j hj hj4 => (hJets j hj hj4).1)
  rw [hNative] at hTransfer'
  exact hTransfer' hPure hMixed

end CriticalCollapse.BnChainB
