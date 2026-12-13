module

public import CriticalCollapse.Proofs.BnChainD.ExhaustionLocality
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181

/-- Graph node BNC-05#extension:
all four centre conditions extend along Gamma to the top vertex.
The outgoing slope is first transferred from K0-minus to the closed
polygon; its value at the vertex is then obtained by continuity. -/
theorem bnc05_centre_on_closed_polygon {a u X : ℝ} (hu : a < u) (hX : u < X)
    {Ω r φ : ℝ × ℝ → ℝ} {datum : ℝ → ℝ}
    (hΩ : ContDiffOn ℝ 2 Ω (bnc04Domain a u X))
    (hr : ContDiffOn ℝ 2 r (bnc04Domain a u X))
    (hφ : ContDiffOn ℝ 2 φ (bnc04Domain a u X))
    (hdatum : ContinuousOn datum (Icc a u))
    (hcentre : ∀ t ∈ Ico a u,
      r (t,t) = 0 ∧ partialV (bnc05OpenPolygon a u X) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = datum t) :
    ∀ p ∈ bnc04Domain a u X ∩ centerLine,
      r p = 0 ∧ partialV (bnc04Domain a u X) r p = 1/2 ∧
        Ω p = 1 ∧ φ p = datum p.1 := by
  let T := bnc04Domain a u X
  let s := bnc05OpenPolygon a u X
  have hs : s ⊆ T := fun p hp => ⟨hp.1,hp.2.1.le,hp.2.2.1,hp.2.2.2.le⟩
  have hline : MapsTo (fun t : ℝ => (t,t)) (Icc a u) T :=
    fun t ht => ⟨ht.1,ht.2,le_rfl,ht.2.trans hX.le⟩
  have hc : ContinuousOn (fun t : ℝ => (t,t)) (Icc a u) := by fun_prop
  have hdV := (Calc.contDiffOn_partialV (Cext206.bn17_uniqueDiff hu hX) hr).continuousOn
  have he (t : ℝ) (ht : t ∈ Ico a u) :
      partialV s r (t,t) = partialV T r (t,t) := by
    have hp : (t,t) ∈ s := ⟨ht.1,ht.2,le_rfl,ht.2.trans hX⟩
    exact Model2.partialV_subset hs (bnc05_open_polygon_uniqueDiff hu hX).2 hp
      (hr.differentiableOn (by norm_num) (t,t) (hs hp))
  have hcl : Icc a u ⊆ closure (Ico a u) := by rw [closure_Ico hu.ne]
  have hvalues : ∀ t ∈ Icc a u,
      r (t,t) = 0 ∧ partialV T r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧ φ (t,t) = datum t := by
    intro t ht
    refine ⟨?_,?_,?_,?_⟩
    · exact (show EqOn (fun t => r (t,t)) (fun _ => 0) (Ico a u) from
        fun q hq => (hcentre q hq).1).of_subset_closure
        (hr.continuousOn.comp hc hline) continuousOn_const Ico_subset_Icc_self hcl ht
    · exact (show EqOn (fun t => partialV T r (t,t)) (fun _ => (1:ℝ)/2) (Ico a u) from
        fun q hq => (he q hq).symm.trans (hcentre q hq).2.1).of_subset_closure
        (hdV.comp hc hline) continuousOn_const Ico_subset_Icc_self hcl ht
    · exact (show EqOn (fun t => Ω (t,t)) (fun _ => 1) (Ico a u) from
        fun q hq => (hcentre q hq).2.2.1).of_subset_closure
        (hΩ.continuousOn.comp hc hline) continuousOn_const Ico_subset_Icc_self hcl ht
    · exact (show EqOn (fun t => φ (t,t)) datum (Ico a u) from
        fun q hq => (hcentre q hq).2.2.2).of_subset_closure
        (hφ.continuousOn.comp hc hline) hdatum Ico_subset_Icc_self hcl ht
  rintro ⟨v,w⟩ ⟨hp,hpw⟩
  have heq : v=w := hpw
  subst w
  exact hvalues v ⟨hp.1,hp.2.1⟩

/-- Graph node BNC-05#extension:
the C2 extension has exactly the same Lipschitz constant for its full
second Frechet derivative on the closed polygon. This is a classical
C2,1 conclusion; no extension modulus is assumed. -/
theorem bnc05_second_jet_on_closed_polygon {a u X : ℝ} (hu : a < u) (hX : u < X)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (bnc04Domain a u X)) {L : NNReal}
    (hLip : LipschitzOnWith L
      (iteratedFDerivWithin ℝ 2 f (bnc05OpenPolygon a u X)) (bnc05OpenPolygon a u X)) :
    LipschitzOnWith L (iteratedFDerivWithin ℝ 2 f (bnc04Domain a u X))
      (bnc04Domain a u X) := by
  let s := bnc05OpenPolygon a u X
  let T := bnc04Domain a u X
  have hsT : s ⊆ T := fun p hp => ⟨hp.1,hp.2.1.le,hp.2.2.1,hp.2.2.2.le⟩
  have hEq (p : ℝ × ℝ) (hp : p ∈ s) :
      iteratedFDerivWithin ℝ 2 f s p = iteratedFDerivWithin ℝ 2 f T p :=
    iteratedFDerivWithin_subset hsT (bnc05_open_polygon_uniqueDiff hu hX).2
      (Cext206.bn17_uniqueDiff hu hX) hf hp
  have hLip' : LipschitzOnWith L (iteratedFDerivWithin ℝ 2 f T) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [← hEq p hp,← hEq q hq]
    exact hLip.dist_le_mul p hp q hq
  have hcont : ContinuousOn (iteratedFDerivWithin ℝ 2 f T) (closure s) := by
    rw [(bnc05_polygon_dense hu hX).2]
    exact hf.continuousOn_iteratedFDerivWithin le_rfl (Cext206.bn17_uniqueDiff hu hX)
  have hTs : T ⊆ closure s := by rw [(bnc05_polygon_dense hu hX).2]
  exact (hLip'.closure hcont).mono hTs

end CriticalCollapse.BnChainD
