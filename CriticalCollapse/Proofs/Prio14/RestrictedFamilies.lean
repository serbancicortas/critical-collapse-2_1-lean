module

public import CriticalCollapse.Proofs.Prio14.ChartCovariance

@[expose] public section
namespace CriticalCollapse.Prio14
open Set Gt36 BdBondi MiscBGB DoubleNull

/-- Graph node S2-K20, within-domain matching helper
(BDFAM-CLOSE section 2.6). All eight Bondi families agree on a
unique-derivative subdomain with their values formed using the full
source solution domain. This includes all iterated radial derivatives. -/
theorem kFamily_value_restrict {D S : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0)
    (hS : UniqueDiffOn ℝ S) (hSD : S ⊆ D) (q : KFamily) :
    EqOn (q.value S O r phi) (q.value D O r phi) S := by
  have hh := kFamily_outgoing_pullback (D := S) (E := D) (O := O) (r := r) (phi := phi)
    (I := univ) (chi := id) (jac := fun _ => 1)
    hS (fun _ _ => mem_univ _) (fun p hp => by simpa using hSD hp)
    (fun p _ => hasDerivWithinAt_id p.2 univ)
    (fun _ _ => one_ne_zero) hs hv
    (fun _ _ => by simp) (fun _ _ => rfl) (fun _ _ => rfl) q
  intro p hp
  exact (hh hp).symm

/-- Graph node S2-K20, within-domain matching helper
(BDFAM-CLOSE section 2.6). The outgoing slopes of all eight families
agree under restriction to any unique-derivative source subdomain.
The proof transfers the family before differentiating; it does not
identify derivatives on arbitrary subsets. -/
theorem kFamily_slope_restrict {D S : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0)
    (hS : UniqueDiffOn ℝ S) (hSD : S ⊆ D) (q : KFamily) :
    EqOn (partialV S (q.value S O r phi))
      (partialV D (q.value D O r phi)) S := by
  have hh := kFamily_slope_outgoing_pullback (D := S) (E := D) (O := O) (r := r) (phi := phi)
    (I := univ) (chi := id) (jac := fun _ => 1)
    hS (fun _ _ => mem_univ _) (fun p hp => by simpa using hSD hp)
    (fun p _ => hasDerivWithinAt_id p.2 univ)
    (fun _ _ => one_ne_zero) hs hv
    (fun _ _ => by simp) (fun _ _ => rfl) (fun _ _ => rfl) q
  intro p hp
  simpa only [id_eq, Prod.mk.eta, one_mul] using hh p hp

end CriticalCollapse.Prio14
