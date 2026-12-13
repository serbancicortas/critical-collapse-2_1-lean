module

public import CriticalCollapse.Proofs.P52gData.StripTriangle
public import CriticalCollapse.Proofs.P52gData.Restriction

@[expose] public section

namespace CriticalCollapse.P52gData

open Set CentreExt DoubleNull

/--: every point contains its whole closed
centre triangle. This is purely set-theoretic, including degenerate triangles. -/
def CentreSaturated (D : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ D, centreTriangle p.1 p.2 ⊆ D

/--, K1–K4, and DEPGRAPH STRIP-UNIQ:
the exact classical C² centre class on D in the centre-normalized (u,v) gauge.
The centre datum and its derivative are taken within the centre trace of D.
Radius positivity and C³ radius regularity are consequences, not fields. -/
structure ClassGamma (Λ : ℝ) (D : Set (ℝ × ℝ)) (F : ℝ → ℝ)
    (Ω r φ : ℝ × ℝ → ℝ) : Prop where
  system : ClassicalSystem Λ D Ω r φ
  datumRegular : ContDiffOn ℝ 2 F {t | (t,t) ∈ D}
  centre : ∀ t, (t,t) ∈ D →
    r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
    partialU D Ω (t,t) = 0 ∧ partialV D Ω (t,t) = 0 ∧ φ (t,t) = F t ∧
    partialU D φ (t,t) = derivWithin F {s | (s,s) ∈ D} t / 2 ∧
    partialV D φ (t,t) = derivWithin F {s | (s,s) ∈ D} t / 2

/-- Graph node STRIP-UNIQ: a member of KΓ(D;F)
restricts to the precise C² triangle class. Boundary equations are obtained
by the proved interior-density restriction lemma. -/
theorem ClassGamma.toTriangle {Λ a b : ℝ} {D : Set (ℝ × ℝ)} {F : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (h : ClassGamma Λ D F Ω r φ)
    (hab : a < b) (hsub : centreTriangle a b ⊆ D) :
    TriangleClass Λ a b F Ω r φ := by
  have hE := uniqueDiffOn_centreTriangle hab
  have hs := h.system.restrict hsub hE
    (fun _ hp => mem_closure_interior_centreTriangle hab hp)
  refine ⟨hs.lapseRegular,hs.radiusRegular,hs.scalarRegular,hs.lapsePositive,
    hs.equations,?_,?_,?_,?_⟩
  · intro t ht
    exact (h.centre t (hsub ⟨ht.1,le_rfl,ht.2⟩)).1
  · intro t ht
    have hp : (t,t) ∈ centreTriangle a b := ⟨ht.1,le_rfl,ht.2⟩
    rw [Model2.partialV_subset hsub hE hp
      (h.system.radiusRegular.differentiableOn (by norm_num) _ (hsub hp))]
    exact (h.centre t (hsub hp)).2.1
  · intro t ht
    exact (h.centre t (hsub ⟨ht.1,le_rfl,ht.2⟩)).2.2.1
  · intro t ht
    exact (h.centre t (hsub ⟨ht.1,le_rfl,ht.2⟩)).2.2.2.2.2.1

/-- Graph node STRIP-UNIQ (proof L.51–100):
any two classical C² solutions on a centre-saturated D ⊆ {u ≤ v < 0}
with the same normalized centre data agree on D. Constants are absent.
All radius positivity, radius C³ regularity, coordinate conversion and
large-triangle uniqueness inputs are proved or supplied by landed modules. -/
theorem stripUniq {Λ : ℝ} {D : Set (ℝ × ℝ)} {F : ℝ → ℝ}
    {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ} (hΛ : Λ < 0)
    (hD : D ⊆ {p | p.1 ≤ p.2 ∧ p.2 < 0}) (hsat : CentreSaturated D)
    (h₁ : ClassGamma Λ D F Ω₁ r₁ φ₁) (h₂ : ClassGamma Λ D F Ω₂ r₂ φ₂) :
    EqOn (fun p => (Ω₁ p,r₁ p,φ₁ p)) (fun p => (Ω₂ p,r₂ p,φ₂ p)) D := by
  intro p hp
  have hle := (hD hp).1
  rcases eq_or_lt_of_le hle with he | hlt
  · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
    have hp' : (p.1,p.1) ∈ D := ep ▸ hp
    obtain ⟨hr₁,_,hΩ₁,_,_,hφ₁,_,_⟩ := h₁.centre p.1 hp'
    obtain ⟨hr₂,_,hΩ₂,_,_,hφ₂,_,_⟩ := h₂.centre p.1 hp'
    rw [ep]
    exact Prod.ext (hΩ₁.trans hΩ₂.symm)
      (Prod.ext (hr₁.trans hr₂.symm) (hφ₁.trans hφ₂.symm))
  · have hsub := hsat p hp
    obtain ⟨hΩ,hr,hφ⟩ := stripUniq_triangle hΛ hlt
      (h₁.toTriangle hlt hsub) (h₂.toTriangle hlt hsub)
    have hpΔ : p ∈ centreTriangle p.1 p.2 := ⟨le_rfl,hle,le_rfl⟩
    exact Prod.ext (hΩ hpΔ) (Prod.ext (hr hpΔ) (hφ hpΔ))

end CriticalCollapse.P52gData
