module

public import CriticalCollapse.Proofs.H4Glue.DomainTransport
public import CriticalCollapse.Proofs.Remainder.Init

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set

/-- Graph node H4-RII, boundary-jet comparison (H4-CHECK L169;
REGION-I-FOURTH L296–306): restricting a smooth field to a domain
with unique within derivatives preserves all outgoing jets. -/
theorem h4Rii_iterateV_subset {D S : Set (ℝ × ℝ)}
    (hSD : S ⊆ D) (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    {f : ℝ × ℝ → ℝ} {k : ℕ} (hf : ContDiffOn ℝ k f D) :
    EqOn ((partialV S)^[k] f) ((partialV D)^[k] f) S := by
  induction k with
  | zero => intro p hp; rfl
  | succ k ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [DoubleNull.partialV_congr (ih (hf.of_le (by norm_cast; omega))) hp]
    exact Model2.partialV_subset hSD hS hp
      ((Calc.contDiffOn_iterate_partialV hD k 1
        (by simpa only [Nat.add_comm] using hf)).differentiableOn one_ne_zero p (hSD hp))

/-- Graph node H4-RII, boundary-jet comparison (H4-CHECK L169):
the scalar transport product has the same outgoing jets on either
side of a smooth matching curve. Localization excludes radius zero,
so no differentiability of the square root at the centre is assumed. -/
theorem h4Rii_productV_subset {D S O : Set (ℝ × ℝ)}
    (hSD : S ⊆ D) (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    (hO : IsOpen O)
    {r φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r D)
    (hφ : ContDiffOn ℝ 4 φ D) (hpos : ∀ q ∈ D ∩ O, 0 < r q)
    {p : ℝ × ℝ} (hp : p ∈ S) (hpO : p ∈ O)
    (k : ℕ) (hk : k ≤ 3) :
    ((partialV S)^[k] (fun q => Real.sqrt (r q)*partialV S φ q)) p =
      ((partialV D)^[k] (fun q => Real.sqrt (r q)*partialV D φ q)) p := by
  have he : EqOn (fun q => Real.sqrt (r q)*partialV S φ q)
      (fun q => Real.sqrt (r q)*partialV D φ q) S := by
    intro q hq
    dsimp only
    rw [Model2.partialV_subset hSD hS hq
      (hφ.differentiableOn (by norm_num) q (hSD hq))]
  rw [Calc.iterate_partialV_congr k he hp]
  have hlocal : ContDiffOn ℝ 3 (fun q => Real.sqrt (r q)*partialV D φ q)
      (D ∩ O) :=
    ((hr.mono inter_subset_left).sqrt (fun q hq => (hpos q hq).ne')).mul
      ((Calc.contDiffOn_partialV hD hφ).mono inter_subset_left)
  rw [← Ria279.iteratedV_inter_open6 hO _ k ⟨hp,hpO⟩,
    ← Ria279.iteratedV_inter_open6 hO _ k ⟨hSD hp,hpO⟩]
  exact h4Rii_iterateV_subset (S := S ∩ O) (D := D ∩ O)
    (fun q hq => ⟨hSD hq.1,hq.2⟩) (hS.inter hO) (hD.inter hO)
    (hlocal.of_le (by exact_mod_cast hk)) ⟨hp,hpO⟩

/-- Graph node H4-RII, matching trace (H4-CHECK L169): a closed
one-sided scalar-product jet agrees with its ordinary jet when the
same scalar and positive radius are smooth on a surrounding open interval. -/
theorem h4Rii_product_slice_eq {O J : Set ℝ} (hO : IsOpen O)
    (hJO : J ⊆ O) (hJ : UniqueDiffOn ℝ J) {r φ : ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r O) (hφ : ContDiffOn ℝ 4 φ O)
    (hpos : ∀ x ∈ O, 0 < r x) {x : ℝ} (hx : x ∈ J) :
    iteratedDerivWithin 3 (fun t => Real.sqrt (r t)*derivWithin φ J t) J x =
      iteratedDeriv 3 (fun t => Real.sqrt (r t)*deriv φ t) x := by
  have he : EqOn (fun t => Real.sqrt (r t)*derivWithin φ J t)
      (fun t => Real.sqrt (r t)*deriv φ t) J := by
    intro t ht
    dsimp only
    rw [DifferentiableAt.derivWithin
      ((hφ.contDiffAt (hO.mem_nhds (hJO ht))).differentiableAt (by norm_num))
      (hJ t ht)]
  rw [iteratedDerivWithin_congr he hx]
  exact iteratedDerivWithin_eq_iteratedDeriv hJ
    (((hr.sqrt (fun t ht => (hpos t ht).ne')).mul
      (hφ.deriv_of_isOpen hO (by norm_num))).contDiffAt (hO.mem_nhds (hJO hx))) hx

end CriticalCollapse.H4Glue
