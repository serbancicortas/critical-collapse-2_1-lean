module

public import CriticalCollapse.Proofs.H4Glue.CurvePower
public import CriticalCollapse.Proofs.SmallB151.RegionIIGeom
public import CriticalCollapse.Proofs.Reg41b.Geometry

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set

/-- Graph node H4-RII#exponent-bookkeeping, source curve identification
(arXiv v1 L.1360,1418; BRANCH-ZERO L20): the frozen curve and the landed
background curve are the same function. -/
theorem h4Rii_vCurve_eq_b0vC {n : ℕ} (hn : 4 ≤ n) (Λ u : ℝ) :
    vCurve (Elem.b0c n) Λ u = Elem.b0vC n Λ u := by
  have he := (Elem.b0Par_c_sq_add_alpha n hn).2
  change 1 + alphaC (Elem.b0c n) / Elem.b0c n ^ 2 = Elem.b0c n ^ 2 + 2 at he
  unfold vCurve Elem.b0vC Elem.b0K
  rw [he, neg_mul]
  rfl

/-- Graph nodes H4-RII and H4-RII#exponent-bookkeeping, source
geometry (arXiv v1 L.1361–1362,1418; H4-CHECK L165–173): the actual
matching endpoint lies in [u,0), the full integration ray lies in
Region II, and that region is the closure of its interior at its
boundary points. No ray or endpoint inclusion is a proof premise. -/
theorem h4Rii_source_geometry {n : ℕ} (hn : 4 ≤ n) {Λ uin u : ℝ}
    (hΛ : Λ < 0) (hu : u ∈ Ico uin 0) :
    (B0.toUV n '' B0.regionII n Λ uin ⊆
      closure (interior (B0.toUV n '' B0.regionII n Λ uin))) ∧
    ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      u ≤ uCurve (Elem.b0c n) Λ (-|V|^(2*n)) ∧
      uCurve (Elem.b0c n) Λ (-|V|^(2*n)) < 0 ∧
      ∀ t ∈ Icc u (uCurve (Elem.b0c n) Λ (-|V|^(2*n))),
        (t,V) ∈ B0.toUV n '' B0.regionII n Λ uin := by
  have hn1 : 1 ≤ n := by omega
  have hc : Elem.b0c n ^ 2 ≠ 0 := by
    have := Elem.b0Par_c_pos n hn
    positivity
  refine ⟨B0.reg41_subset_closure_interior hn1 hΛ, ?_⟩
  intro V hV
  let endpoint := uCurve (Elem.b0c n) Λ (-|V|^(2*n))
  have hvneg : -|V|^(2*n) < 0 :=
    neg_neg_of_pos (pow_pos (abs_pos.mpr hV.2.ne) _)
  have hend : endpoint < 0 := SmallB151.uCurve_neg hΛ.ne hvneg.ne
  have hinverse : B0.b0VC n Λ endpoint = V := by
    have h := SmallB151.VC_uC n hn1 hc hΛ.ne hV.2.le
    rw [h4Rii_vCurve_eq_b0vC hn] at h
    exact h
  have hstart : u ≤ endpoint := by
    by_contra! h
    have hmono := B0.b0VC_strictMonoOn hn1 hΛ hend hu.2 h
    rw [hinverse] at hmono
    exact (not_lt_of_ge hV.1) hmono
  refine ⟨hstart, hend, ?_⟩
  intro t ht
  apply (B0.reg41_region_iff hn1 hΛ).2
  refine ⟨hu.1.trans ht.1, ht.2.trans_lt hend, ?_, hV.2⟩
  rw [← hinverse]
  exact (B0.b0VC_strictMonoOn hn1 hΛ).monotoneOn (ht.2.trans_lt hend) hend ht.2

end CriticalCollapse.H4Glue
