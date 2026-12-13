module

public import CriticalCollapse.Proofs.GtChain176.Bounds
public import CriticalCollapse.Proofs.GtChain176.Union
public import CriticalCollapse.Proofs.GtCore148.GT19
public import CriticalCollapse.Model.IsMaximalDevelopment

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set

/-- Graph node GT-23#stepping-bootstrap:
any development of the original data is contained in the maximal one and
agrees with its fields. This proves the maximality step without assuming
that the candidate already agrees on its overlap. -/
theorem gt23_stepping_candidate_subset {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D E : Set (ℝ × ℝ)} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ rIn φd D Ω r φ)
    (he : IsDevelopment k Λ rIn φd E Ω' r' φ') :
    E ⊆ D ∧ EqOn Ω Ω' E ∧ EqOn r r' E ∧ EqOn φ φ' E := by
  obtain ⟨_, hM, hcontains⟩ := GtChain176.gt21 (k := k) (Λ := Λ) (rIn := rIn)
    (φd := φd) ⟨D, Ω, r, φ, hmax.1⟩
  have hD := hM.2 D Ω r φ hmax
  have hE := hcontains E Ω' r' φ' he
  have hsub : E ⊆ D := by rw [hD.1]; exact hE.1
  have heq := GtCore148.gt19_sameData hmax.1 he
  refine ⟨hsub, ?_, ?_, ?_⟩
  · intro p hp
    exact congrArg (fun x => x.2.1) (heq ⟨hsub hp, hp⟩)
  · intro p hp
    exact congrArg Prod.fst (heq ⟨hsub hp, hp⟩)
  · intro p hp
    exact congrArg (fun x => x.2.2) (heq ⟨hsub hp, hp⟩)

/-- Graph node GT-23#stepping-bootstrap:
the radius lower bound of the maximal development improves the stepped
candidate's radius bound on every part of R it reaches. -/
theorem gt23_stepping_radius_transfer {k : ℕ} {Λ rIn r₀ : ℝ} {φd : ℝ → ℝ}
    {D E R : Set (ℝ × ℝ)} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ rIn φd D Ω r φ)
    (he : IsDevelopment k Λ rIn φd E Ω' r' φ')
    (hr : ∀ p ∈ R ∩ D, r₀ ≤ r p) :
    ∀ p ∈ R ∩ E, r₀ ≤ r' p := by
  have hh := gt23_stepping_candidate_subset hmax he
  intro p hp
  rw [← hh.2.2.1 hp.2]
  exact hr p ⟨hp.1, hh.1 hp.2⟩

/-- Graph node GT-23#stepping-bootstrap:
the elementary uniform-step supremum argument. This is only the real-order
step: the PDE construction must supply membership after a uniform advance. -/
theorem gt23_stepping_supremum {S : Set ℝ} {u₁ u₂ h : ℝ}
    (hS : S.Nonempty) (hsub : S ⊆ Icc u₁ u₂) (hh : 0 < h)
    (hstep : ∀ s ∈ S, min u₂ (s+h) ∈ S) : sSup S = u₂ := by
  have hb : BddAbove S := ⟨u₂, fun s hs => (hsub hs).2⟩
  apply le_antisymm (csSup_le hS (fun s hs => (hsub hs).2))
  by_contra hnot
  have hlt : sSup S < u₂ := lt_of_not_ge hnot
  obtain ⟨s, hs, hclose⟩ := exists_lt_of_lt_csSup hS
    (show sSup S - h < sSup S by linarith)
  have hle := le_csSup hb (hstep s hs)
  have hmin : sSup S < min u₂ (s+h) := lt_min hlt (by linarith)
  exact (not_lt_of_ge hle) hmin

/-- Graph node GT-23#stepping-bootstrap:
the radius gap forces strict separation of the rectangle from Gamma.
Here r0 is exactly the infimum in the source contract. -/
theorem gt23_rectangle_offCentre {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ)
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hB : Icc u₁ u₂ ×ˢ {v₁} ⊆ D)
    (hgap : 0 < sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) : u₂ < v₁ := by
  have hcR : (u₂,v₁) ∈ Icc u₁ u₂ ×ˢ Icc v₁ v₂ := ⟨⟨hu,le_rfl⟩,le_rfl,hv⟩
  have hcD : (u₂,v₁) ∈ D := hB ⟨⟨hu,le_rfl⟩,rfl⟩
  have hle : u₂ ≤ v₁ := (hRT hcR).2.1
  apply lt_of_le_of_ne hle
  intro he
  have hr0 : r (u₂,v₁) = 0 := (hdev.2.2.2.2.2.2.1 _ hcD).2.mpr he
  have hb : BddBelow (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D)) := by
    refine ⟨0,?_⟩
    rintro x ⟨p,hp,rfl⟩
    exact (hdev.2.2.2.2.2.2.1 p hp.2).1
  have hi := csInf_le hb (show r (u₂,v₁) ∈ r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D) from
    ⟨(u₂,v₁),⟨hcR,hcD⟩,rfl⟩)
  rw [hr0] at hi
  linarith

/-- Graph node GT-23#stepping-bootstrap:
GT-22 supplies a single a priori bound on the entire known portion R intersect D.
The radius input is exactly the positive infimum from the node contract. -/
theorem gt23_stepping_apriori {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ rIn φd D Ω r φ) (hΛ : Λ < 0)
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hL : {u₁} ×ˢ Icc v₁ v₂ ⊆ D) (hB : Icc u₁ u₂ ×ˢ {v₁} ⊆ D)
    (hgap : 0 < sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) :
    ∃ C > 0,
      (∀ w : List Bool, w.length ≤ k → ∀ p ∈ (Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D,
        |GGGou2.wordPartial D w φ p| ≤ C) ∧
      (∀ w : List Bool, w.length ≤ k → ∀ p ∈ (Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D,
        |GGGou2.wordPartial D w (fun q => Real.log (Ω q)) p| ≤ C) ∧
      (∀ w : List Bool, w.length ≤ k+1 → ∀ p ∈ (Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D,
        |GGGou2.wordPartial D w r p| ≤ C) ∧
      (∀ p ∈ (Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D, Ω p ≤ C ∧ (Ω p)⁻¹ ≤ C) := by
  let R := Icc u₁ u₂ ×ˢ Icc v₁ v₂
  have H : GtMisc.RectanglePast D (R ∩ D) u₁ u₂ v₁ v₂ := {
    subset := Subset.rfl,
    past := by
      intro p hp q hq huq hvq
      exact ⟨hq,hmax.1.2.2.2.1 p hp.2 q (hRT hq) huq hvq⟩,
    left := by
      intro p hp
      have he : p.1 = u₁ := hp.1
      exact ⟨⟨⟨he.symm.le,he.trans_le hu⟩,hp.2⟩,hL hp⟩,
    bottom := by
      intro p hp
      have he : p.2 = v₁ := hp.2
      exact ⟨⟨hp.1,he.symm.le,he.trans_le hv⟩,hB hp⟩ }
  have hb : BddBelow (r '' (R ∩ D)) := by
    refine ⟨0,?_⟩
    rintro x ⟨p,hp,rfl⟩
    exact (hmax.1.2.2.2.2.2.2.1 p hp.2).1
  exact GtChain176.gt22 hmax.1 hΛ H hu hv hgap
    (fun p hp => csInf_le hb ⟨p,hp,rfl⟩)

end CriticalCollapse.LocRi191
