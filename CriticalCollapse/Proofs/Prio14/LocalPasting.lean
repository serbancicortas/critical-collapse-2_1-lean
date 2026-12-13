module

public import CriticalCollapse.Proofs.B0ChainA.SolutionPasting
public import CriticalCollapse.Proofs.Prio14.RestrictedFamilies

@[expose] public section
namespace CriticalCollapse.Prio14
open Set Filter Topology

/-- Graph node S2-K20, source-chart overlap calculus (arXiv v1 L.1301).
Local coverage by either source domain preserves classical regularity
on their union without assuming derivative agreement or union regularity. -/
theorem contDiffOn_union_of_local_cover {D E : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {k : ℕ}
    (hfD : ContDiffOn ℝ k f D) (hfE : ContDiffOn ℝ k f E)
    (hcover : ∀ p ∈ D ∪ E,
      (p ∈ D ∧ D ∈ 𝓝[D ∪ E] p) ∨ (p ∈ E ∧ E ∈ 𝓝[D ∪ E] p)) :
    ContDiffOn ℝ k f (D ∪ E) := by
  intro p hp
  rcases hcover p hp with h | h
  · exact (hfD p h.1).mono_of_mem_nhdsWithin h.2
  · exact (hfE p h.1).mono_of_mem_nhdsWithin h.2

/-- Graph node S2-K20, actual-chart pasting calculus (arXiv v1 L.1301).
Solutions agreeing on an overlap glue on a locally covered source union.
All five equations and C3/C4/C3 regularity are proved on that union;
no derivative identities on the overlap are extra premises. -/
theorem solution_union_of_local_cover {D E : Set (ℝ × ℝ)} {Lambda : ℝ}
    {OD rD phiD OE rE phiE : ℝ × ℝ → ℝ}
    (hsD : IsDoubleNullSolution 3 Lambda D OD rD phiD)
    (hsE : IsDoubleNullSolution 3 Lambda E OE rE phiE)
    (hcover : ∀ p ∈ D ∪ E,
      (p ∈ D ∧ D ∈ 𝓝[D ∪ E] p) ∨ (p ∈ E ∧ E ∈ 𝓝[D ∪ E] p))
    (heq : EqOn OD OE (D ∩ E) ∧ EqOn rD rE (D ∩ E) ∧ EqOn phiD phiE (D ∩ E)) :
    ∃ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda (D ∪ E) O r phi ∧
      (EqOn O OD D ∧ EqOn r rD D ∧ EqOn phi phiD D) ∧
      (EqOn O OE E ∧ EqOn r rE E ∧ EqOn phi phiE E) := by
  classical
  let O := D.piecewise OD OE
  let r := D.piecewise rD rE
  let phi := D.piecewise phiD phiE
  have eqD : EqOn O OD D ∧ EqOn r rD D ∧ EqOn phi phiD D := by
    exact ⟨fun p hp => piecewise_eq_of_mem D OD OE hp,
      fun p hp => piecewise_eq_of_mem D rD rE hp,
      fun p hp => piecewise_eq_of_mem D phiD phiE hp⟩
  have eqE : EqOn O OE E ∧ EqOn r rE E ∧ EqOn phi phiE E := by
    have agree {f g : ℝ × ℝ → ℝ} (hh : EqOn f g (D ∩ E)) :
        EqOn (D.piecewise f g) g E := by
      intro p hp
      by_cases hd : p ∈ D
      · rw [piecewise_eq_of_mem D f g hd]
        exact hh ⟨hd,hp⟩
      · exact piecewise_eq_of_notMem D f g hd
    exact ⟨agree heq.1,agree heq.2.1,agree heq.2.2⟩
  have hO := contDiffOn_union_of_local_cover
    (hsD.2.2.1.congr eqD.1) (hsE.2.2.1.congr eqE.1) hcover
  have hr := contDiffOn_union_of_local_cover
    (hsD.2.2.2.1.congr eqD.2.1) (hsE.2.2.2.1.congr eqE.2.1) hcover
  have hp := contDiffOn_union_of_local_cover
    (hsD.2.2.2.2.1.congr eqD.2.2) (hsE.2.2.2.2.1.congr eqE.2.2) hcover
  exact ⟨O,r,phi,B0ChainA.glue_solution_of_field_agreement hsD hsE eqD eqE hO hr hp,eqD,eqE⟩

/-- Graph node S2-K20, outgoing derivative under field identification
(arXiv v1 L.954-957). All family slopes transfer from a source subdomain
to a larger actual solution domain; the fields need agree only there. -/
theorem kFamily_slope_of_field_agreement {D E : Set (ℝ × ℝ)}
    {OD rD phiD OE rE phiE : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hD : UniqueDiffOn ℝ D) (hDE : D ⊆ E)
    (hsE : IsDoubleNullSolution 3 Lambda E OE rE phiE)
    (hvE : ∀ p ∈ E, partialV E rE p ≠ 0)
    (heq : EqOn OD OE D ∧ EqOn rD rE D ∧ EqOn phiD phiE D)
    (q : MiscBGB.KFamily) :
    EqOn (partialV D (q.value D OD rD phiD))
      (partialV E (q.value E OE rE phiE)) D := by
  have hh := kFamily_slope_outgoing_pullback (D := D) (E := E)
    (I := univ) (chi := id) (jac := fun _ => 1) hD
    (fun _ _ => mem_univ _) (fun p hp => by simpa using hDE hp)
    (fun p _ => hasDerivWithinAt_id p.2 univ) (fun _ _ => one_ne_zero)
    hsE hvE (fun p hp => by simpa using heq.1 hp)
    (fun p hp => by simpa using (heq.2.1 hp).symm)
    (fun p hp => by simpa using (heq.2.2 hp).symm) q
  intro p hp
  simpa only [id_eq,Prod.mk.eta,one_mul] using hh p hp

end CriticalCollapse.Prio14
