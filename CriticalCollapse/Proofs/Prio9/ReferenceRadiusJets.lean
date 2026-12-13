module

public import CriticalCollapse.Proofs.Prio9.ReferencePreparation
public import CriticalCollapse.Proofs.Ode4.BNC0902Centre
public import CriticalCollapse.Proofs.Ode4.BNC0902Third

@[expose] public section
namespace CriticalCollapse.Prio9
open Set CentreExt Ode4 Loc4b

/-- Graph node BN-07, general radius compatibility table
: every normalized C3 reference has
outgoing radius jets 0, 1/2, 0, -Lambda/4, 0. The fourth-order value
is derived by twice differentiating wave-r and differentiating its
constant third-order centre trace. Only radius C4 is used. -/
theorem bn07_referenceRadiusJets {b d Λ : ℝ} (hbd : b < d)
    {W r φ : ℝ × ℝ → ℝ} {A : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (centreTriangle b d) W r φ)
    (hd : HasCenterData (centreTriangle b d) A W r φ) :
    ∀ t ∈ Icc b d,
      r (t,t)=0 ∧ partialV (centreTriangle b d) r (t,t)=1/2 ∧
      partialV (centreTriangle b d) (partialV (centreTriangle b d) r) (t,t)=0 ∧
      partialV (centreTriangle b d) (partialV (centreTriangle b d)
        (partialV (centreTriangle b d) r)) (t,t)=-(Λ/4) ∧
      partialV (centreTriangle b d) (partialV (centreTriangle b d)
        (partialV (centreTriangle b d) (partialV (centreTriangle b d) r))) (t,t)=0 := by
  let D := centreTriangle b d
  have centre : CenterRegularity D W r := by
    intro t ht
    have hh := hd.2 (t,t) ht rfl
    exact ⟨(hd.1 (t,t) ht).2.2 rfl,hh.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2⟩
  have hc (t : ℝ) (ht : t ∈ Icc b d) : (t,t) ∈ D := ⟨ht.1,le_rfl,ht.2⟩
  have hcl : D ⊆ closure (interior D) := fun _ hp => mem_closure_interior_centreTriangle hbd hp
  have diag (t : ℝ) (ht : t ∈ Icc b d) : UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ D} t := by
    have he : {s : ℝ | (s,s) ∈ D}=Icc b d := by ext s; simp [D,centreTriangle]
    rw [he]
    exact uniqueDiffOn_Icc hbd t ht
  have rad (t : ℝ) (ht : t ∈ Icc b d) :=
    bnc0902_regularCentre_radius hs (le_refl 3) centre (hc t ht) (hcl (hc t ht)) (diag t ht)
  have cr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have cw2 : ContDiffOn ℝ 2 W D := hs.2.2.1.of_le (by norm_num)
  have crv : ContDiffOn ℝ 3 (partialV D r) D := DoubleNull.contDiffOn_partialV hs.2.2.2.1 hs.2.1
  have crvv : ContDiffOn ℝ 2 (partialV D (partialV D r)) D := DoubleNull.contDiffOn_partialV crv hs.2.1
  have crvvv : ContDiffOn ℝ 1 (partialV D (partialV D (partialV D r))) D :=
    DoubleNull.contDiffOn_partialV crvv hs.2.1
  have eq : EqOn (partialU D (partialV D r)) (fun p => (Λ/2)*(W p*r p)) D := by
    intro p hp
    have hh := (hs.2.2.2.2.2.2 p hp).2.1
    linarith
  intro t ht
  have hp := hc t ht
  have hh := centre t hp
  have rr := rad t ht
  have tan := LocexFrozen208.trace_sum_eq_deriv hbd ht
    (crvvv.differentiableOn (by norm_num) _ hp)
    (fun s hs => (rad s hs).2.2.2.2) (differentiableAt_const (-(Λ/4)))
  simp only [deriv_const] at tan
  have hj := jetPartial_congr (fun q hq => jetPartial_congr eq hq (0,1)) hp (0,1)
  have hprod := cw2.mul cr2
  rw [jetPartial_second_const_mul (b := (0,1))
    (hprod.differentiableOn (by norm_num))
    ((contDiffOn_jetPartial (n := 1) hprod hs.2.1 (0,1)).differentiableOn (by norm_num) _ hp)
    hs.2.1 hp (0,1) (Λ/2),jetPartial_second_mul cw2 cr2 hs.2.1 hp (0,1) (0,1)] at hj
  change partialV D (partialV D (partialU D (partialV D r))) (t,t)=
    (Λ/2)*(partialV D (partialV D W) (t,t)*r (t,t)+
      partialV D W (t,t)*partialV D r (t,t)+
      partialV D W (t,t)*partialV D r (t,t)+W (t,t)*partialV D (partialV D r) (t,t)) at hj
  rw [hh.1,hh.2.2.2.2,rr.2.2.1] at hj
  simp only [mul_zero,zero_mul,zero_add] at hj
  have comm := iterV_partialU_comm hs.2.1 hcl 2 crv hp
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at comm
  refine ⟨hh.1,hh.2.1,rr.2.2.1,rr.2.2.2.2,?_⟩
  linarith

end CriticalCollapse.Prio9
