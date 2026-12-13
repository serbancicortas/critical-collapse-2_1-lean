module

public import CriticalCollapse.Proofs.Prio17.Chart

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.Prio17
open Set Bpx292

/-- Graph node BP-PERT-LOC#exact-representations, source chart domain
: the restricted bar image is exactly the
image of the part of the actual development on which the source f(u) is
defined. The lower endpoint u=0 and incoming edge v=vStar are included. -/
theorem barD_before_eq_chart_image {Λ R vStar : ℝ}
    {datum : ℝ → ℝ} {D : Set (ℝ × ℝ)} {O r phi r0 : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 3 Λ R datum D O r phi) :
    barD r0 vStar (D ∩ {q | q.1 < vStar}) =
      barMap r0 vStar '' {q ∈ D | q.1 ∈ Ico 0 vStar ∧ vStar ≤ q.2} := by
  apply congrArg (Set.image (barMap r0 vStar))
  ext q
  constructor
  · rintro ⟨⟨hq,hu⟩,hv⟩
    exact ⟨hq,⟨(hd.2.1 hq).1,hu⟩,hv⟩
  · rintro ⟨hq,hu,hv⟩
    exact ⟨⟨hq,hu.2⟩,hv⟩

/-- Graph node BP-PERT-LOC#exact-representations, carrier identification
: when the entire development is contained
in the source coordinate interval, its chart image is literally the usual
barD. This is equality of domains, so all frozen within-domain derivatives
and all representation integrals are unchanged under this identification. -/
theorem barD_before_eq_of_source_domain {vStar : ℝ}
    {D : Set (ℝ × ℝ)} {r0 : ℝ × ℝ → ℝ}
    (hDu : ∀ q ∈ D, q.1 < vStar) :
    barD r0 vStar (D ∩ {q | q.1 < vStar}) = barD r0 vStar D := by
  have he : D ∩ {q | q.1 < vStar} = D :=
    inter_eq_left.mpr (fun q hq => hDu q hq)
  rw [he]

end CriticalCollapse.Prio17
