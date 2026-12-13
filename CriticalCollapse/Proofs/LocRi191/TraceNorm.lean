module

public import CriticalCollapse.Proofs.LocRi191.StepBounds
public import CriticalCollapse.Proofs.LocRi191.EdgeData

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set DoubleNull GGGou2

/-- Graph node GT-23#stepping-bootstrap:
first null-jet controls are exactly the tangential C¹ controls of every
outgoing characteristic trace, with within-interval derivatives. -/
theorem gt23_traceV_norms {u₀ u₁ v₀ v₁ C : ℝ} (hv : v₀ ≠ v₁)
    {r ω φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hω : ContDiffOn ℝ 2 ω (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hφ : ContDiffOn ℝ 2 φ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hval : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, |r p| ≤ C ∧ |ω p| ≤ C ∧ |φ p| ≤ C)
    (hder : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      |partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) r p| ≤ C ∧
      |partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ω p| ≤ C ∧
      |partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) φ p| ≤ C)
    {u : ℝ} (hu : u ∈ uIcc u₀ u₁) :
    ∀ v ∈ uIcc v₀ v₁, ‖(r (u,v),ω (u,v),φ (u,v))‖ ≤ C ∧
      ‖derivWithin (fun t => (r (u,t),ω (u,t),φ (u,t))) (uIcc v₀ v₁) v‖ ≤ C := by
  intro v hvI
  have hp : (u,v) ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ := ⟨hu,hvI⟩
  have hd := (Calc.hasDerivWithinAt_slice_partialV hu
    (hr.differentiableOn (by norm_num) (u,v) hp)).prodMk
    ((Calc.hasDerivWithinAt_slice_partialV hu
      (hω.differentiableOn (by norm_num) (u,v) hp)).prodMk
      (Calc.hasDerivWithinAt_slice_partialV hu
        (hφ.differentiableOn (by norm_num) (u,v) hp)))
  have he := hd.derivWithin (Goursat.uniqueDiffOn_uIcc_of_ne hv v hvI)
  constructor
  · simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using hval (u,v) hp
  · rw [he]
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using hder (u,v) hp

/-- Graph node GT-23#stepping-bootstrap:
one numerical constant bounds the actual outgoing data and its tangential
within derivative for every trace of every admissible stepped solution.
The constant precedes the step, the fields, and the chosen trace. -/
theorem gt23_stepping_outgoing_trace_control {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ rIn φd D Ω r φ) (hΛ : Λ < 0)
    (hu : u₁ < u₂) (hv : v₁ < v₂)
    (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hL : {u₁} ×ˢ Icc v₁ v₂ ⊆ D) (hB : Icc u₁ u₂ ×ˢ {v₁} ⊆ D)
    (hgap : 0 < sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) :
    ∃ C > 0, ∀ s : ℝ, u₁ < s → s ≤ u₂ →
    ∀ X : RectangleStep k Λ u₁ s v₁ v₂
      (sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) Ω r φ,
    ∀ a ∈ Icc u₁ s, ∀ v ∈ Icc v₁ v₂,
      ‖(X.radius (a,v),Real.log (X.lapse (a,v)),X.scalar (a,v))‖ ≤ C ∧
      ‖derivWithin (fun t => (X.radius (a,t),Real.log (X.lapse (a,t)),X.scalar (a,t)))
        (Icc v₁ v₂) v‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := gt23_stepping_uniform_firstOrder hmax hΛ hu hv hRT hL hB hgap
  refine ⟨C,hC,?_⟩
  intro s hus hsu X a ha
  let S := Icc u₁ s ×ˢ Icc v₁ v₂
  have hk2 : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast X.solution.1
  have hkr2 : (2 : WithTop ℕ∞) ≤ (k+1:ℕ) := by
    exact_mod_cast (show 2 ≤ k+1 by have := X.solution.1; omega)
  have hr2 : ContDiffOn ℝ 2 X.radius S := X.solution.2.2.2.1.of_le hkr2
  have hω2 : ContDiffOn ℝ 2 (fun p => Real.log (X.lapse p)) S :=
    (X.solution.2.2.1.of_le hk2).log (fun p hp => (X.solution.2.2.2.2.2.1 p hp).ne')
  have hφ2 : ContDiffOn ℝ 2 X.scalar S := X.solution.2.2.2.2.1.of_le hk2
  have h0 : ∀ p ∈ S, |X.radius p| ≤ C ∧ |Real.log (X.lapse p)| ≤ C ∧ |X.scalar p| ≤ C := by
    intro p hp
    have hh := hbound s hus hsu X [] (by simp) p hp
    exact ⟨hh.2.2,hh.2.1,hh.1⟩
  have h1 : ∀ p ∈ S, |partialV S X.radius p| ≤ C ∧
      |partialV S (fun p => Real.log (X.lapse p)) p| ≤ C ∧ |partialV S X.scalar p| ≤ C := by
    intro p hp
    have hh := hbound s hus hsu X [false] (by simp) p hp
    exact ⟨hh.2.2,hh.2.1,hh.1⟩
  have hh := gt23_traceV_norms (u₀ := u₁) (u₁ := s) (v₀ := v₁) (v₁ := v₂) hv.ne
    (by simpa only [uIcc_of_le hus.le,uIcc_of_le hv.le] using hr2)
    (by simpa only [uIcc_of_le hus.le,uIcc_of_le hv.le] using hω2)
    (by simpa only [uIcc_of_le hus.le,uIcc_of_le hv.le] using hφ2)
    (by simpa only [uIcc_of_le hus.le,uIcc_of_le hv.le] using h0)
    (by simpa only [uIcc_of_le hus.le,uIcc_of_le hv.le] using h1)
    (by simpa only [uIcc_of_le hus.le] using ha)
  simpa only [uIcc_of_le hv.le] using hh

end CriticalCollapse.LocRi191
