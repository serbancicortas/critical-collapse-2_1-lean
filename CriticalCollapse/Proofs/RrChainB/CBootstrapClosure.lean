module

public import CriticalCollapse.Proofs.RrChainB.DeltaTriangle
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- Graph node RR-63-C (P63-65-RERUNS §3.3, bootstrap closure):
a continuous normalized quantity on a closed characteristic triangle
obeys the half estimate if each subtriangle improves the unit bound.
The first crossing is attained by compactness at the least outgoing
coordinate. At that crossing all points in its past subtriangle still
obey the unit bound. -/
theorem rr63C_triangleBootstrapClosure {f : ℝ × ℝ → ℝ} {uE : ℝ} {p : ℝ × ℝ}
    (hf : ContinuousOn f (deltaTriangle uE p))
    (hcentre : ∀ q ∈ deltaTriangle uE p, f (q.1,q.1) < 1)
    (hstep : ∀ q ∈ deltaTriangle uE p,
      (∀ z ∈ deltaTriangle uE q, f z ≤ 1) → f q ≤ 1/2) :
    ∀ q ∈ deltaTriangle uE p, f q ≤ 1/2 := by
  let T := deltaTriangle uE p
  let B := T ∩ f ⁻¹' Ici 1
  have hB : IsCompact B :=
    hf.upperSemicontinuousOn.isCompact_inter_preimage_Ici (rr63Dc2I2_triangleCompact uE p) 1
  have hnone : ¬ B.Nonempty := by
    intro hn
    obtain ⟨q,hq,hmin⟩ := hB.exists_isMinOn hn continuous_snd.continuousOn
    have hqT : q ∈ T := hq.1
    have hclaim : ∀ z ∈ deltaTriangle uE q, f z ≤ 1 := by
      intro z hz
      by_contra! hlt
      have hzT := rr63Dc2I2_triangleNested hqT hz
      have hseg (t : ℝ) (ht : t ∈ Icc z.1 z.2) : (z.1,t) ∈ T :=
        rr63Dc2I2_triangleVertical hzT ht
      have hcont : ContinuousOn (fun t => f (z.1,t)) (Icc z.1 z.2) :=
        hf.comp (by fun_prop) hseg
      have hval : 1 ∈ Icc (f (z.1,z.1)) (f (z.1,z.2)) :=
        ⟨(hcentre z hzT).le,hlt.le⟩
      obtain ⟨t,ht,htval⟩ := intermediate_value_Icc hz.2.2.1 hcont hval
      have htz : t < z.2 := lt_of_le_of_ne ht.2 (by
        intro e
        exact (ne_of_gt hlt) ((Prod.mk.eta (p := z)) ▸ (e ▸ htval)))
      have htB : (z.1,t) ∈ B := ⟨hseg t ht,le_of_eq htval.symm⟩
      have hlo : q.2 ≤ t := hmin htB
      exact (not_lt_of_ge hlo) (htz.trans_le hz.2.2.2)
    have hgood := hstep q hqT hclaim
    have hbad : 1 ≤ f q := hq.2
    linarith only [hgood,hbad]
  intro q hq
  apply hstep q hq
  intro z hz
  by_contra! hlt
  exact hnone ⟨z,rr63Dc2I2_triangleNested hq hz,hlt.le⟩

end CriticalCollapse.RrChainB
