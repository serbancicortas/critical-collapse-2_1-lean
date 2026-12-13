module

public import CriticalCollapse.Proofs.B0ChainA.GluePasting
public import CriticalCollapse.Proofs.B0ChainA.SolutionPasting
public import CriticalCollapse.Proofs.Goursat.GT17

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology

/-- Graph node BNC09-Rp-LOC#marching, actual overlap uniqueness
. Two source solutions on larger domains agree
on a contained nondegenerate characteristic rectangle when their two
incoming data edges agree and both radii have the source positive margin.
All derivatives are restricted inside the proof. -/
theorem bnc09RpLoc_overlap_agreement {Λ r₀ u₀ u₁ v₀ v₁ : ℝ}
    (hr₀ : 0 < r₀) (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    {D₁ D₂ : Set (ℝ × ℝ)} {r₁ ω₁ φ₁ r₂ ω₂ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 3 Λ D₁ (fun p => Real.exp (ω₁ p)) r₁ φ₁)
    (h₂ : IsDoubleNullSolution 3 Λ D₂ (fun p => Real.exp (ω₂ p)) r₂ φ₂)
    (sub₁ : uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ ⊆ D₁)
    (sub₂ : uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ ⊆ D₂)
    (hr₁ : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ r₁ p)
    (hr₂ : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ r₂ p)
    (heV : ∀ v ∈ uIcc v₀ v₁, r₁ (u₀,v)=r₂ (u₀,v) ∧
      ω₁ (u₀,v)=ω₂ (u₀,v) ∧ φ₁ (u₀,v)=φ₂ (u₀,v))
    (heU : ∀ u ∈ uIcc u₀ u₁, r₁ (u,v₀)=r₂ (u,v₀) ∧
      ω₁ (u,v₀)=ω₂ (u,v₀) ∧ φ₁ (u,v₀)=φ₂ (u,v₀)) :
    ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      r₁ p=r₂ p ∧ ω₁ p=ω₂ p ∧ φ₁ p=φ₂ p := by
  have hQ := (Goursat.uniqueDiffOn_uIcc_of_ne hu).prod (Goursat.uniqueDiffOn_uIcc_of_ne hv)
  have sol₁ := Model2.isDoubleNullSolution_mono h₁ sub₁ hQ
  have sol₂ := Model2.isDoubleNullSolution_mono h₂ sub₂ hQ
  have he := Goursat.gt17_uniqueness_doubleNull hr₀ sol₁ sol₂ hr₁ hr₂
    (fun v hv' => ⟨congrArg Real.exp (heV v hv').2.1,(heV v hv').1,(heV v hv').2.2⟩)
    (fun u hu' => ⟨congrArg Real.exp (heU u hu').2.1,(heU u hu').1,(heU u hu').2.2⟩)
  intro p hp
  exact ⟨(he p hp).2.1,Real.exp_injective (he p hp).1,(he p hp).2.2⟩

/-- Graph node BNC09-Rp-LOC#marching, classical overlap pasting
. Agreement on a full-dimensional overlap
derives every needed multilinear-jet equality, hence a full C3
solution with C4 radius on the closed union. Neither derivative
matching nor equations on the union are assumed. -/
theorem bnc09RpLoc_glue_overlapping_solutions {Λ : ℝ}
    {D₁ D₂ : Set (ℝ × ℝ)} (closed₁ : IsClosed D₁) (closed₂ : IsClosed D₂)
    (hI : UniqueDiffOn ℝ (D₁ ∩ D₂))
    {r₁ ω₁ φ₁ r₂ ω₂ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 3 Λ D₁ (fun p => Real.exp (ω₁ p)) r₁ φ₁)
    (h₂ : IsDoubleNullSolution 3 Λ D₂ (fun p => Real.exp (ω₂ p)) r₂ φ₂)
    (he : ∀ p ∈ D₁ ∩ D₂, r₁ p=r₂ p ∧ ω₁ p=ω₂ p ∧ φ₁ p=φ₂ p) :
    let R := fun p => @ite ℝ (p ∈ D₁) (Classical.propDecidable _) (r₁ p) (r₂ p)
    let W := fun p => @ite ℝ (p ∈ D₁) (Classical.propDecidable _) (ω₁ p) (ω₂ p)
    let F := fun p => @ite ℝ (p ∈ D₁) (Classical.propDecidable _) (φ₁ p) (φ₂ p)
    IsDoubleNullSolution 3 Λ (D₁ ∪ D₂) (fun p => Real.exp (W p)) R F ∧
    ContDiffOn ℝ 3 W (D₁ ∪ D₂) ∧
    (EqOn R r₁ D₁ ∧ EqOn W ω₁ D₁ ∧ EqOn F φ₁ D₁) ∧
    (EqOn R r₂ D₂ ∧ EqOn W ω₂ D₂ ∧ EqOn F φ₂ D₂) := by
  classical
  intro R W F
  have eq₁ : EqOn R r₁ D₁ ∧ EqOn W ω₁ D₁ ∧ EqOn F φ₁ D₁ :=
    ⟨fun p hp => ite_eq_left hp,fun p hp => ite_eq_left hp,fun p hp => ite_eq_left hp⟩
  have eq₂ : EqOn R r₂ D₂ ∧ EqOn W ω₂ D₂ ∧ EqOn F φ₂ D₂ := by
    have agree {f g : ℝ × ℝ → ℝ} (h : EqOn f g (D₁ ∩ D₂)) :
        EqOn (fun p => if p ∈ D₁ then f p else g p) g D₂ := by
      intro p hp
      change (if p ∈ D₁ then f p else g p)=g p
      by_cases hi : p ∈ D₁
      · rw [ite_eq_left hi]
        exact h ⟨hi,hp⟩
      · exact ite_eq_right hi
    exact ⟨agree (fun p hp => (he p hp).1),agree (fun p hp => (he p hp).2.1),
      agree (fun p hp => (he p hp).2.2)⟩
  have glue {k : ℕ} {f : ℝ × ℝ → ℝ}
      (cf₁ : ContDiffOn ℝ k f D₁) (cf₂ : ContDiffOn ℝ k f D₂) :
      ContDiffOn ℝ k f (D₁ ∪ D₂) := by
    apply B0ChainA.glue_contDiffOn_union h₁.2.1 h₂.2.1
      (fun p _ hn => by simpa only [closed₂.closure_eq] using hn)
      (fun p _ hn => by simpa only [closed₁.closure_eq] using hn) k cf₁ cf₂
    intro p hp₁ hp₂ j hj
    exact (iteratedFDerivWithin_subset inter_subset_left hI h₁.2.1
      (cf₁.of_le (by exact_mod_cast hj)) ⟨hp₁,hp₂⟩).symm.trans
      (iteratedFDerivWithin_subset inter_subset_right hI h₂.2.1
        (cf₂.of_le (by exact_mod_cast hj)) ⟨hp₁,hp₂⟩)
  have cw₁ : ContDiffOn ℝ 3 ω₁ D₁ := by
    have hh := h₁.2.2.1.log (fun p _ => (Real.exp_pos (ω₁ p)).ne')
    have hx : (fun p => Real.log (Real.exp (ω₁ p)))=ω₁ := funext (fun _ => Real.log_exp _)
    rwa [hx] at hh
  have cw₂ : ContDiffOn ℝ 3 ω₂ D₂ := by
    have hh := h₂.2.2.1.log (fun p _ => (Real.exp_pos (ω₂ p)).ne')
    have hx : (fun p => Real.log (Real.exp (ω₂ p)))=ω₂ := funext (fun _ => Real.log_exp _)
    rwa [hx] at hh
  have cr := glue (h₁.2.2.2.1.congr eq₁.1) (h₂.2.2.2.1.congr eq₂.1)
  have cw := glue (cw₁.congr eq₁.2.1) (cw₂.congr eq₂.2.1)
  have cp := glue (h₁.2.2.2.2.1.congr eq₁.2.2) (h₂.2.2.2.2.1.congr eq₂.2.2)
  exact ⟨B0ChainA.glue_solution_of_field_agreement h₁ h₂
    ⟨fun p hp => congrArg Real.exp (eq₁.2.1 hp),eq₁.1,eq₁.2.2⟩
    ⟨fun p hp => congrArg Real.exp (eq₂.2.1 hp),eq₂.1,eq₂.2.2⟩ cw.exp cr cp,cw,eq₁,eq₂⟩

end CriticalCollapse.BnChainA
