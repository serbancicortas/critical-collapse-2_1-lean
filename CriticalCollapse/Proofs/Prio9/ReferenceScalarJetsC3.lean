module

public import CriticalCollapse.Proofs.Prio9.ReferencePreparation
public import CriticalCollapse.Proofs.Ode4.BNC0902Centre
public import CriticalCollapse.Proofs.Ode4.BNC0902Third

@[expose] public section
namespace CriticalCollapse.Prio9
open Set CentreExt Ode4

/-- Graph node BN-07, general scalar compatibility table
: every normalized C3 reference has
outgoing scalar jets a, a'/2, 3a''/8, 5a'''/16. This uses only the
available finite regularity, the C3 corner identities and diagonal traces;
no all-orders solution or prescribed jet table is assumed. -/
theorem bn07_referenceScalarJets_c3 {b d Λ : ℝ} (hbd : b < d)
    {W r φ : ℝ × ℝ → ℝ} {A : ℝ → ℝ} (hA : ContDiff ℝ 3 A)
    (hs : IsDoubleNullSolution 3 Λ (centreTriangle b d) W r φ)
    (hd : HasCenterData (centreTriangle b d) A W r φ) :
    ∀ t ∈ Icc b d,
      φ (t,t)=A t ∧ partialV (centreTriangle b d) φ (t,t)=deriv A t/2 ∧
      partialV (centreTriangle b d) (partialV (centreTriangle b d) φ) (t,t)=
        (3/8:ℝ)*iteratedDeriv 2 A t ∧
      partialV (centreTriangle b d) (partialV (centreTriangle b d)
        (partialV (centreTriangle b d) φ)) (t,t)=(5/16:ℝ)*iteratedDeriv 3 A t := by
  let D := centreTriangle b d
  have centre : CenterRegularity D W r := by
    intro t ht
    have hh := hd.2 (t,t) ht rfl
    exact ⟨(hd.1 (t,t) ht).2.2 rfl,hh.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2⟩
  have diag (t : ℝ) (ht : t ∈ Icc b d) : UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ D} t := by
    have he : {s : ℝ | (s,s) ∈ D}=Icc b d := by ext s; simp [D,centreTriangle]
    rw [he]
    exact uniqueDiffOn_Icc hbd t ht
  have hc (t : ℝ) (ht : t ∈ Icc b d) : (t,t) ∈ D := ⟨ht.1,le_rfl,ht.2⟩
  have hcl (t : ℝ) (ht : t ∈ Icc b d) := mem_closure_interior_centreTriangle hbd (hc t ht)
  have rad (t : ℝ) (ht : t ∈ Icc b d) :=
    bnc0902_regularCentre_radius hs (le_refl 3) centre (hc t ht) (hcl t ht) (diag t ht)
  have cv : ContDiffOn ℝ 2 (partialV D φ) D :=
    DoubleNull.contDiffOn_partialV hs.2.2.2.2.1 hs.2.1
  have cvv : ContDiffOn ℝ 1 (partialV D (partialV D φ)) D :=
    DoubleNull.contDiffOn_partialV cv hs.2.1
  have da (t : ℝ) : HasDerivAt (deriv A) (iteratedDeriv 2 A t) t := by
    have hh := ((hA.of_le (by norm_num)).differentiable_deriv_two t).hasDerivAt
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hh
  have dda (t : ℝ) : HasDerivAt (iteratedDeriv 2 A) (iteratedDeriv 3 A t) t := by
    have hh := (ContDiff.differentiable_iteratedDeriv 2 hA (by norm_num) t).hasDerivAt
    simpa only [iteratedDeriv_succ] using hh
  have second : ∀ t ∈ Icc b d,
      partialV D (partialV D φ) (t,t)=(3/8:ℝ)*iteratedDeriv 2 A t := by
    intro t ht
    have htan := LocexFrozen208.trace_sum_eq_deriv hbd ht
      (cv.differentiableOn (by norm_num) _ (hc t ht))
      (fun s hs => (hd.2 (s,s) (hc s hs) rfl).2.2.2.1)
      ((da t).div_const 2).differentiableAt
    rw [((da t).div_const 2).deriv] at htan
    have hJ := Ode.bnc0902_J1_J2 hs (le_refl 3) (hc t ht) (hcl t ht)
      (by norm_num : (1/2:ℝ) ≠ 0) ((centre t (hc t ht)).1)
      (rad t ht).1 ((centre t (hc t ht)).2.1)
    have hu := hJ.2.1
    have hv := hJ.2.2
    simp only [(rad t ht).2.1,(rad t ht).2.2.1] at hu hv
    linarith
  intro t ht
  have htan := LocexFrozen208.trace_sum_eq_deriv hbd ht
    (cvv.differentiableOn (by norm_num) _ (hc t ht)) second
    ((dda t).const_mul (3/8:ℝ)).differentiableAt
  rw [((dda t).const_mul (3/8:ℝ)).deriv] at htan
  have hJ := bnc0902_regularCentre hs (le_refl 3) centre (hc t ht) (hcl t ht) (diag t ht)
  have hh := hd.2 (t,t) (hc t ht) rfl
  refine ⟨hh.2.1,hh.2.2.2.1,second t ht,?_⟩
  linarith [hJ.1,hJ.2.2]

end CriticalCollapse.Prio9
