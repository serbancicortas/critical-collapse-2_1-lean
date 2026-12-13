module

public import CriticalCollapse.Proofs.RiEps.EpsilonOrder
public import CriticalCollapse.Proofs.Riasm275.MetricCentreLimits
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry
public import CriticalCollapse.Proofs.RrChainA.CurveComparison

@[expose] public section

namespace CriticalCollapse.FrontierSeam
open Set Filter NCData Ri211 RrChainA
open scoped Topology

/-- Graph node SEAM-C3-RI (RR64B-CLOSE §2.1): both closed physical sides
of the Region I ray have unique within-domain derivatives, including at
the intersection of the ray with the matching curve. -/
theorem seamC3RI_sideGeometry {uIn a c Λ eps : ℝ}
    (hi : uIn < a) (ha : a < 0) (hΛ : Λ < 0) (hc : cEps c eps ≠ 0)
    (hwidth : ∀ u ∈ Icc uIn a, u < vCurveEps c Λ eps u) :
    let G := regionIEps uIn a c Λ eps
    UniqueDiffOn ℝ (G ∩ {p : ℝ × ℝ | p.2 ≤ a}) ∧
      UniqueDiffOn ℝ (G ∩ {p : ℝ × ℝ | a ≤ p.2}) := by
  intro G
  let K := curveCoeffEps c Λ eps
  let d := (cEps c eps)^2
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hEq : G = regionK d K uIn ∩ {p : ℝ × ℝ | p.1 ≤ a} := by
    ext p
    change (uIn ≤ p.1 ∧ p.1 ≤ a ∧ p.1 ≤ p.2 ∧ p.2 ≤ vCurveEps c Λ eps p.1) ↔
      (uIn ≤ p.1 ∧ p.1 < 0 ∧ p.1 ≤ p.2 ∧ p.2 ≤ -(K*|p.1|^(d+2))) ∧ p.1 ≤ a
    rw [rrP_curveFormula hc]
    exact ⟨fun hp => ⟨⟨hp.1,hp.2.1.trans_lt ha,hp.2.2.1,hp.2.2.2⟩,hp.2.1⟩,
      fun hp => ⟨hp.1.1,hp.2,hp.1.2.2.1,hp.1.2.2.2⟩⟩
  have hconv : Convex ℝ G := by
    rw [hEq]
    exact (Riasm275.MetricBridge.convex_region (sq_nonneg _) hK.le).inter
      (convex_halfSpace_le ⟨fun _ _ => rfl,fun _ _ => rfl⟩ a)
  have hcl := RiEps.epsilonRegion_subset_closure_interior hi hwidth
  have interiorSide {A : Set (ℝ × ℝ)} (hA : IsOpen A)
      (hp : ∃ p ∈ G, p ∈ A) {B : Set (ℝ × ℝ)} (hAB : A ⊆ B) :
      (interior (G ∩ B)).Nonempty := by
    obtain ⟨p,hpG,hpA⟩ := hp
    have hpCl : p ∈ closure (interior G) := hcl hpG
    have hNB : NeBot (𝓝[interior G] p) := mem_closure_iff_nhdsWithin_neBot.mp hpCl
    have hMem : ∀ᶠ q in 𝓝[interior G] p, q ∈ interior G := self_mem_nhdsWithin
    have hEv : ∀ᶠ q in 𝓝[interior G] p, q ∈ interior G ∧ q ∈ A :=
      hMem.and
        (mem_nhdsWithin_of_mem_nhds (hA.mem_nhds hpA))
    obtain ⟨q,hq⟩ := hEv.exists
    have hSub : interior G ∩ A ⊆ G ∩ B :=
      fun _ hz => ⟨interior_subset hz.1,hAB hz.2⟩
    exact ⟨q,interior_maximal hSub (isOpen_interior.inter hA) hq⟩
  have hL : (interior (G ∩ {p : ℝ × ℝ | p.2 ≤ a})).Nonempty :=
    interiorSide (isOpen_lt continuous_snd continuous_const)
      ⟨(uIn,uIn),⟨le_rfl,hi.le,le_rfl,(hwidth uIn ⟨le_rfl,hi.le⟩).le⟩,hi⟩
      (fun _ h => le_of_lt h)
  have hright := hwidth a ⟨hi.le,le_rfl⟩
  let v := (a+vCurveEps c Λ eps a)/2
  have hav : a < v := by dsimp [v]; linarith only [hright]
  have hvC : v ≤ vCurveEps c Λ eps a := by dsimp [v]; linarith only [hright]
  have hR : (interior (G ∩ {p : ℝ × ℝ | a ≤ p.2})).Nonempty :=
    interiorSide (isOpen_lt continuous_const continuous_snd)
      ⟨(a,v),⟨hi.le,le_rfl,hav.le,hvC⟩,hav⟩ (fun _ h => le_of_lt h)
  exact ⟨uniqueDiffOn_convex
      (hconv.inter (convex_halfSpace_le ⟨fun _ _ => rfl,fun _ _ => rfl⟩ a)) hL,
    uniqueDiffOn_convex
      (hconv.inter (convex_halfSpace_ge ⟨fun _ _ => rfl,fun _ _ => rfl⟩ a)) hR⟩

end CriticalCollapse.FrontierSeam
