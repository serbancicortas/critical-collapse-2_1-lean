module

public import CriticalCollapse.Proofs.RrChainC.WeightGeometry
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.RrChainA.CurveComparison

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Filter Elem NCData Rrx294 RrChainA RrChainC
open scoped Topology

/-- RR-F1-FA, interior scope ( R3):
a strict failure at the terminal edge, with the incoming coordinate
strictly between its endpoints, extends to a point in the open first
strip with the same incoming coordinate. Continuity is only needed
from the strip side of the outgoing edge. -/
theorem rrF1FA_strictFailureInInterior {c Λ uIn eps u M : ℝ} {Q : ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (he : 0 < eps)
    (huIn : uIn < u) (hu : u < uEps eps)
    (hQ : ContinuousWithinAt Q (Icc (vCurveEps c Λ eps u) (epsilonSeam c Λ eps))
      (epsilonSeam c Λ eps)) (hFail : M < Q (epsilonSeam c Λ eps)) :
    ∃ v, (u,v) ∈ interior (firstStrip c Λ uIn eps) ∧ M < Q v := by
  let b := epsilonSeam c Λ eps
  let a := vCurveEps c Λ eps u
  have huEnd := uEps_neg he
  have hb : b < 0 := vCurveEps_neg c Λ eps _ hΛ hc huEnd
  have hab : a < b :=
    rr64bW_curveStrictMono hΛ hc (hu.trans huEnd).le huEnd.le hu
  have hmem : b ∈ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact ⟨hab.le,le_rfl⟩
  let : NeBot (𝓝[Ioo a b] b) := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have hQ' : Tendsto Q (𝓝[Ioo a b] b) (𝓝 (Q b)) := hQ.mono Ioo_subset_Icc_self
  have hwithin : ∀ᶠ y in 𝓝[Ioo a b] b, y ∈ Ioo a b := self_mem_nhdsWithin
  obtain ⟨v,hv,hFailv⟩ := (hwithin.and (hQ'.eventually_const_lt hFail)).exists
  have hcurve : Continuous (vCurveEps c Λ eps) := by
    have hpow : Continuous (fun x : ℝ => |x|^((cEps c eps)^2+2)) :=
      continuous_abs.rpow_const (fun _ => Or.inr (by positivity))
    apply (hpow.const_mul (-curveCoeffEps c Λ eps)).congr
    intro x
    rw [rrP_curveFormula hc x]
    ring
  let O : Set (ℝ × ℝ) :=
    {p | uIn < p.1 ∧ p.1 < uEps eps ∧ vCurveEps c Λ eps p.1 < p.2 ∧ p.2 < b}
  have hopen : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt (hcurve.comp continuous_fst) continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)))
  have hsub : O ⊆ firstStrip c Λ uIn eps := by
    intro p hp
    exact ⟨⟨hp.1.le,hp.2.1.le,hp.2.2.1.le,(hp.2.2.2.trans hb).le⟩,hp.2.2.2.le⟩
  exact ⟨v,interior_maximal hsub hopen ⟨huIn,hu,hv.1,hv.2⟩,hFailv⟩

end CriticalCollapse.RrChainE
