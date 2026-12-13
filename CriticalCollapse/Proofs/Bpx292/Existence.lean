module

public import CriticalCollapse.Proofs.Gt21Fix188.Main
public import CriticalCollapse.Proofs.Bpx292.Family

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set GtChain176

/-- Graph node BP-EXIST-lam, final step: after
the explicit glued development has been constructed, the landed GT-21 export
gives a unique maximal development, with equality of all fields on its domain.
This is an intermediate lemma, not an existence claim for arbitrary C³ data. -/
theorem bpExistLam_maximal_of_development {Λ rIn : ℝ} {φd : ℝ → ℝ}
    (hdev : ∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsDevelopment 3 Λ rIn φd D Ω2 r φ) :
    ∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn φd D Ω2 r φ ∧
      ∀ (D' : Set (ℝ × ℝ)) (Ω2' r' φ' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn φd D' Ω2' r' φ' →
        D' = D ∧ EqOn Ω2' Ω2 D ∧ EqOn r' r D ∧ EqOn φ' φ D := by
  classical
  let D := unionDomain 3 Λ rIn φd
  let F : ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    if hp : p ∈ D then Gt21Fix188.unionFields' 3 Λ rIn φd p hp else (0, 0, 0)
  have hF : ∀ (p : ℝ × ℝ) (hp : p ∈ D), F p =
      Gt21Fix188.unionFields' 3 Λ rIn φd p hp := by
    intro p hp
    simp only [F, dite_eq_left hp]
  have H := Gt21Fix188.gt21 hdev
  have hmax := H.2.1.1 (fun p => (F p).1) (fun p => (F p).2.1)
    (fun p => (F p).2.2) (fun p hp => by simpa using hF p hp)
  refine ⟨D, (fun p => (F p).1), (fun p => (F p).2.1), (fun p => (F p).2.2), hmax, ?_⟩
  intro D' Ω2' r' φ' hm
  obtain ⟨he, hfields⟩ := H.2.1.2 D' Ω2' r' φ' hm
  refine ⟨he, ?_, ?_, ?_⟩
  · intro p hp
    have hh := (hfields p hp).trans (hF p hp).symm
    exact congrArg Prod.fst hh
  · intro p hp
    have hh := (hfields p hp).trans (hF p hp).symm
    exact congrArg (fun a => a.2.1) hh
  · intro p hp
    have hh := (hfields p hp).trans (hF p hp).symm
    exact congrArg (fun a => a.2.2) hh

end CriticalCollapse.Bpx292
