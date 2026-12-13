module

public import CriticalCollapse.Proofs.Rrx294.ApproximateFields
public import CriticalCollapse.Proofs.Rrx294.StripPointwise

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2714-2727): approximate scalar regularity, including V=0, follows
from Ck data on the two characteristic intervals alone. -/
theorem approximateSolutionStrip_scalarRegularity {uIn uEnd VEnd : ℝ}
    {φ : ℝ × ℝ → ℝ} {k : ℕ} (huEnd : uEnd < 0)
    (hU : ContDiffOn ℝ k (fun u => φ (u, VEnd)) (Icc uIn uEnd))
    (hV : ContDiffOn ℝ k (fun V => φ (uEnd, V)) (Icc VEnd 0)) :
    ContDiffOn ℝ k (stripPhiA uEnd VEnd φ) (strip2 uIn uEnd VEnd) := by
  let D := strip2 uIn uEnd VEnd
  have hneg : ∀ p ∈ D, p.1 < 0 := fun p hp => hp.2.1.trans_lt huEnd
  have hcf : ContDiffOn ℝ k (fun p : ℝ × ℝ => |uEnd| / (-p.1)) D :=
    contDiffOn_const.div contDiffOn_fst.neg (fun p hp => (neg_pos.mpr (hneg p hp)).ne')
  have hcoeff : ContDiffOn ℝ k (fun p : ℝ × ℝ => Real.sqrt (|uEnd| / (-p.1))) D :=
    hcf.sqrt (fun p hp => (div_pos (abs_pos.mpr huEnd.ne) (neg_pos.mpr (hneg p hp))).ne')
  have hUi : ContDiffOn ℝ k (fun p : ℝ × ℝ => φ (p.1, VEnd)) D :=
    hU.comp contDiffOn_fst (fun _ hp => ⟨hp.1, hp.2.1⟩)
  have hVi : ContDiffOn ℝ k (fun p : ℝ × ℝ => φ (uEnd, p.2)) D :=
    hV.comp contDiffOn_snd (fun _ hp => ⟨hp.2.2.1, hp.2.2.2⟩)
  apply (hUi.add (hcoeff.mul (hVi.sub contDiffOn_const))).congr
  intro p hp
  dsimp [stripPhiA]
  rw [abs_of_neg (hneg p hp)]

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2714-2718): the three explicit geometric quantities are Ck on the
closed strip from Ck outgoing data, with no global ContDiff assumption. -/
theorem approximateSolutionStrip_geometricRegularity {Λ a uIn uEnd VEnd : ℝ}
    {gEnd rVEnd : ℝ → ℝ} {k : ℕ} (ha : 0 ≤ a) (huEnd : uEnd < 0)
    (hG : ContDiffOn ℝ k gEnd (Icc VEnd 0))
    (hR : ContDiffOn ℝ k rVEnd (Icc VEnd 0))
    (hGp : ∀ V ∈ Icc VEnd 0, 0 < gEnd V) :
    ContDiffOn ℝ k (stripInvGammaWeight Λ a uEnd gEnd) (strip2 uIn uEnd VEnd) ∧
    ContDiffOn ℝ k (stripGammaA Λ a uEnd gEnd) (strip2 uIn uEnd VEnd) ∧
    ContDiffOn ℝ k (stripDvRA Λ a uEnd gEnd rVEnd) (strip2 uIn uEnd VEnd) := by
  let D := strip2 uIn uEnd VEnd
  have hneg : ∀ p ∈ D, p.1 < 0 := fun p hp => hp.2.1.trans_lt huEnd
  have hVi : MapsTo (fun p : ℝ × ℝ => p.2) D (Icc VEnd 0) :=
    fun _ hp => ⟨hp.2.2.1, hp.2.2.2⟩
  have hGk : ContDiffOn ℝ k (fun p : ℝ × ℝ => gEnd p.2) D :=
    hG.comp contDiffOn_snd hVi
  have hRk : ContDiffOn ℝ k (fun p : ℝ × ℝ => rVEnd p.2) D :=
    hR.comp contDiffOn_snd hVi
  have hpow : ∀ q : ℝ, ContDiffOn ℝ k (fun p : ℝ × ℝ => |p.1| ^ q) D := by
    intro q
    apply (contDiffOn_fst.neg.rpow_const_of_ne (fun p hp => (neg_pos.mpr (hneg p hp)).ne')).congr
    intro p hp
    rw [abs_of_neg (hneg p hp)]
  have hD0 : ContDiffOn ℝ k (fun p : ℝ × ℝ => |uEnd| ^ a / gEnd p.2) D :=
    contDiffOn_const.div hGk (fun p hp => (hGp p.2 (hVi hp)).ne')
  have hInv : ContDiffOn ℝ k (stripInvGammaWeight Λ a uEnd gEnd) D := by
    exact hD0.add (contDiffOn_const.mul ((hpow (a+2)).sub contDiffOn_const))
  have hInvPos : ∀ p ∈ D, 0 < stripInvGammaWeight Λ a uEnd gEnd p := by
    intro p hp
    exact (approximateSolutionStrip_gamma_pos (Λ := Λ) ha hp.2.1 huEnd (hGp p.2 (hVi hp))).1
  have hD0Pos : ∀ p ∈ D, 0 < |uEnd| ^ a / gEnd p.2 := by
    intro p hp
    exact div_pos (Real.rpow_pos_of_pos (abs_pos.mpr huEnd.ne) _) (hGp p.2 (hVi hp))
  refine ⟨hInv, (hpow a).div hInv (fun p hp => (hInvPos p hp).ne'), ?_⟩
  exact hRk.mul (hInv.div hD0 (fun p hp => (hD0Pos p hp).ne'))

end CriticalCollapse.Rrx294
