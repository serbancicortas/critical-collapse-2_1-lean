module

public import CriticalCollapse.Proofs.CextO3.Geometry
public import CriticalCollapse.Proofs.CextO3.HolderGlue
public import CriticalCollapse.Proofs.ZClass.Z4

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO2 CextO3 ZClass
open scoped ENNReal

/--: the cone segment {u} × [u,b], written
in the existing rho-t chart. It carries no new derivative convention. -/
def coneSegment (u b : ℝ) : Set (ℝ × ℝ) :=
  rhoTDomain ({u} ×ˢ Icc u b)

/-- Graph node CTX-NEAR: every point of the
cone segment belongs to the old triangle or the far band. -/
theorem ctxNear_segment_cover {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 3*ε ≤ τ) :
    coneSegment (τ-3*ε) τ ⊆
      rhoTDomain (centreTriangle 0 (τ-ε)) ∪ rhoTDomain (farBand ε τ) := by
  intro p hp
  change (p.2-p.1 ∈ ({τ-3*ε}:Set ℝ)) ∧ p.2+p.1 ∈ Icc (τ-3*ε) τ at hp
  have hu : p.2-p.1 = τ-3*ε := hp.1
  by_cases hv : p.2+p.1 ≤ τ-ε
  · apply Or.inl
    change 0 ≤ p.2-p.1 ∧ p.2-p.1 ≤ p.2+p.1 ∧ p.2+p.1 ≤ τ-ε
    exact ⟨by linarith, by linarith [hp.2.1], hv⟩
  · apply Or.inr
    change (p.2-p.1 ∈ Icc 0 (τ-3*ε)) ∧ p.2+p.1 ∈ Icc (τ-2*ε) τ
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,hp.2.2⟩⟩

/-- Graph node CTX-NEAR: field seminorms glue
on the one-dimensional cone segment, with the source C3X-Z4 coefficient. -/
theorem ctxNear_segment_zSemi {ε τ α : ℝ} (hε : 0 ≤ ε) (hτ : 3*ε ≤ τ)
    (hα : 1/2 < α) (g : ℝ × ℝ → ℝ) :
    zSemi α (coneSegment (τ-3*ε) τ) g ≤
      6 * (zSemi α (rhoTDomain (centreTriangle 0 (τ-ε))) g +
        zSemi α (rhoTDomain (farBand ε τ)) g) := by
  let S := coneSegment (τ-3*ε) τ
  let A := rhoTDomain (centreTriangle 0 (τ-ε))
  let B := rhoTDomain (farBand ε τ)
  have hS : IsClosed S := rhoTDomain_isClosed (isClosed_singleton.prod isClosed_Icc)
  have cS : Convex ℝ S := rhoTDomain_convex ((convex_singleton _).prod (convex_Icc _ _))
  have hA : IsClosed A := rhoTDomain_isClosed (centreTriangle_isClosed _ _)
  have hB : IsClosed B := rhoTDomain_isClosed (farBand_isClosed _ _)
  have cA : Convex ℝ A := rhoTDomain_convex (convex_centreTriangle _ _)
  have cB : Convex ℝ B := rhoTDomain_convex (farBand_convex _ _)
  have hcov : (S ∩ A) ∪ (S ∩ B) ∪ (S ∩ A) = S := by
    ext p
    constructor
    · rintro ((hp | hp) | hp) <;> exact hp.1
    · intro hp
      rcases ctxNear_segment_cover hε hτ hp with ha | hb
      · exact Or.inl (Or.inl ⟨hp,ha⟩)
      · exact Or.inl (Or.inr ⟨hp,hb⟩)
  have hh := c3xZ4_gluing_of_convex α hα (S ∩ A) (S ∩ B) (S ∩ A)
    (hS.inter hA) (hS.inter hB) (hS.inter hA) (cS.inter cA) (cS.inter cB) (cS.inter cA)
    (by rw [hcov]; exact cS) g
  rw [hcov] at hh
  apply hh.trans
  apply mul_le_mul_right
  apply max_le
  · exact (CextO2.zSemi_mono_congr inter_subset_right (fun _ _ => rfl) α).trans le_self_add
  · apply max_le
    · exact (CextO2.zSemi_mono_congr inter_subset_right (fun _ _ => rfl) α).trans le_add_self
    · exact (CextO2.zSemi_mono_congr inter_subset_right (fun _ _ => rfl) α).trans le_self_add

/-- Graph node CTX-NEAR: the unweighted
radius seminorm glues on the same segment, with coefficient three. -/
theorem ctxNear_segment_holder {ε τ β : ℝ} (hε : 0 ≤ ε) (hτ : 3*ε ≤ τ)
    (hβ : 0 ≤ β) (g : ℝ × ℝ → ℝ) :
    holderSemi β (coneSegment (τ-3*ε) τ) g ≤
      3 * (holderSemi β (rhoTDomain (centreTriangle 0 (τ-ε))) g +
        holderSemi β (rhoTDomain (farBand ε τ)) g) := by
  let S := coneSegment (τ-3*ε) τ
  let A := rhoTDomain (centreTriangle 0 (τ-ε))
  let B := rhoTDomain (farBand ε τ)
  have hS : IsClosed S := rhoTDomain_isClosed (isClosed_singleton.prod isClosed_Icc)
  have cS : Convex ℝ S := rhoTDomain_convex ((convex_singleton _).prod (convex_Icc _ _))
  have hA : IsClosed A := rhoTDomain_isClosed (centreTriangle_isClosed _ _)
  have hB : IsClosed B := rhoTDomain_isClosed (farBand_isClosed _ _)
  have cA : Convex ℝ A := rhoTDomain_convex (convex_centreTriangle _ _)
  have cB : Convex ℝ B := rhoTDomain_convex (farBand_convex _ _)
  have hcov : (S ∩ A) ∪ (S ∩ B) ∪ (S ∩ A) = S := by
    ext p
    constructor
    · rintro ((hp | hp) | hp) <;> exact hp.1
    · intro hp
      rcases ctxNear_segment_cover hε hτ hp with ha | hb
      · exact Or.inl (Or.inl ⟨hp,ha⟩)
      · exact Or.inl (Or.inr ⟨hp,hb⟩)
  have hh := holderSemi_threePiece hβ (S ∩ A) (S ∩ B) (S ∩ A)
    (hS.inter hA) (hS.inter hB) (hS.inter hA) (cS.inter cA) (cS.inter cB) (cS.inter cA)
    (by rw [hcov]; exact cS) g
  rw [hcov] at hh
  apply hh.trans
  apply mul_le_mul_right
  apply max_le
  · exact (holderSemi_mono_congr inter_subset_right (fun _ _ => rfl) β).trans le_self_add
  · apply max_le
    · exact (holderSemi_mono_congr inter_subset_right (fun _ _ => rfl) β).trans le_add_self
    · exact (holderSemi_mono_congr inter_subset_right (fun _ _ => rfl) β).trans le_self_add

end CriticalCollapse.Near256
