module

public import CriticalCollapse.Proofs.Geom.BPast
public import CriticalCollapse.Proofs.Rrx294.StripPointwise

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Geom Rrx294

/-- Graph node STRIP2-B (GT-CONT §2.9, P₂ and P₃):
the known and test sets are compact backward-past sets. The closure of
their difference is exactly the closed second strip in the global chart,
including its seam and both corners on the outgoing cone. -/
theorem strip2B_mixedPastGeometry {uIn uEnd X2 seam top : ℝ}
    (hseam : uEnd ≤ seam) (hwidth : seam < top) (htop : top ≤ X2) :
    let K := kM uIn uEnd X2
    let P0 := K ∩ {p : ℝ × ℝ | p.2 ≤ seam}
    let P := K ∩ {p : ℝ × ℝ | p.2 ≤ top}
    IsCompact P0 ∧ IsBPast K P0 ∧ IsCompact P ∧ IsBPast K P ∧ P0 ⊆ P ∧
      closure (P \ P0) = Icc uIn uEnd ×ˢ Icc seam top := by
  intro K P0 P
  have hcompact (t : ℝ) : IsCompact (K ∩ {p : ℝ × ℝ | p.2 ≤ t}) :=
    (isCompact_kM uIn uEnd X2).inter_right (isClosed_le continuous_snd continuous_const)
  have hpast (t : ℝ) : IsBPast K (K ∩ {p : ℝ × ℝ | p.2 ≤ t}) :=
    ⟨inter_subset_left, fun _ hp _ hq hqp => ⟨hq,hqp.2.trans hp.2⟩⟩
  refine ⟨hcompact seam,hpast seam,hcompact top,hpast top,
    fun _ hp => ⟨hp.1,hp.2.trans hwidth.le⟩,?_⟩
  have hd : P \ P0 = Icc uIn uEnd ×ˢ Ioc seam top := by
    ext p
    change (p ∈ K ∧ p.2 ≤ top) ∧ ¬ (p ∈ K ∧ p.2 ≤ seam) ↔
      (uIn ≤ p.1 ∧ p.1 ≤ uEnd) ∧ seam < p.2 ∧ p.2 ≤ top
    constructor
    · rintro ⟨⟨hk,ht⟩,hn⟩
      exact ⟨⟨hk.1,hk.2.1⟩,lt_of_not_ge (fun hs => hn ⟨hk,hs⟩),ht⟩
    · rintro ⟨⟨hu,he⟩,hs,ht⟩
      exact ⟨⟨⟨hu,he,he.trans (hseam.trans hs.le),ht.trans htop⟩,ht⟩,
        fun hn => hs.not_ge hn.2⟩
  rw [hd,closure_prod_eq,isClosed_Icc.closure_eq,closure_Ioc hwidth.ne]

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.10): every backward-past
set in the global chart contains the full characteristic rectangle
after pulling back by the increasing coordinate on the strip. The
proof applies in the interpolation part of the global chart as well
as in its translated V-coordinate part. -/
theorem strip2B_mixedPastRectangle {G : Set (ℝ × ℝ)}
    {uIn uEnd VEnd X2 : ℝ} {χ : ℝ → ℝ}
    (hχ : MonotoneOn χ (Icc VEnd 0)) (hseam : uEnd ≤ χ VEnd)
    (hG : IsBPast (kM uIn uEnd X2) G) :
    let S := {p ∈ strip2 uIn uEnd VEnd | (p.1,χ p.2) ∈ G}
    ∀ p ∈ S, Icc p.1 uEnd ×ˢ Icc VEnd p.2 ⊆ S := by
  intro S p hp q hq
  obtain ⟨hpStrip,hpG⟩ := hp
  obtain ⟨hqU,hqV⟩ := hq
  have hpV : p.2 ∈ Icc VEnd 0 := hpStrip.2.2
  have hqV' : q.2 ∈ Icc VEnd 0 := ⟨hqV.1,hqV.2.trans hpV.2⟩
  have hsV : VEnd ∈ Icc VEnd 0 := ⟨le_rfl,hpV.1.trans hpV.2⟩
  have hχq : χ q.2 ≤ χ p.2 := hχ hqV' hpV hqV.2
  have hqK : (q.1,χ q.2) ∈ kM uIn uEnd X2 :=
    ⟨hpStrip.1.trans hqU.1,hqU.2,
      hqU.2.trans (hseam.trans (hχ hsV hqV' hqV.1)), hχq.trans (hG.1 hpG).2.2.2⟩
  exact ⟨⟨hpStrip.1.trans hqU.1,hqU.2,hqV'⟩,
    hG.2 (p.1,χ p.2) hpG (q.1,χ q.2) hqK ⟨hqU.1,hχq⟩⟩

end CriticalCollapse.RrChainC
