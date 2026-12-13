module

public import CriticalCollapse.Proofs.GtCore148.GT10
public import CriticalCollapse.Proofs.GtCore148.Swap

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set Goursat GGGou2

/-- Graph node GT-10: the roles of the long
and short sides can be exchanged; the full system, data, radius bound and
unrestricted same-data uniqueness hold in the original null coordinates. -/
theorem gt10_exchanged {Λ Λbar r₀ a D u₀ u₁ v₀ v₁ : ℝ}
    {XB XB' XL XL' : ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hΛ : |Λ| ≤ Λbar) (hr₀ : 0 < r₀) (hD : 0 ≤ D)
    (hdat : GoursatData v₀ v₁ u₀ u₁ XL XL' XB XB' D)
    (hXBbound : ∀ u ∈ uIcc u₀ u₁, ‖XB u‖ ≤ D)
    (hXB'bound : ∀ u ∈ uIcc u₀ u₁, ‖XB' u‖ ≤ D)
    (hrdata : ∀ u ∈ uIcc u₀ u₁, 2*r₀ ≤ (XB u).1)
    (ha : |u₁-u₀| ≤ a) (hb : |v₁-v₀| ≤ aStarGT10 Λbar r₀ a D)
    (k : ℕ) (hk : 2 ≤ k)
    (hXB : ContDiffOn ℝ k XB (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ k XL (uIcc v₀ v₁))
    (hrB : ContDiffOn ℝ (k+1 : ℕ) (fun u => (XB u).1) (uIcc u₀ u₁))
    (hrL : ContDiffOn ℝ (k+1 : ℕ) (fun v => (XL v).1) (uIcc v₀ v₁))
    (hRayB : ∀ u ∈ uIcc u₀ u₁, edgeRay (uIcc u₀ u₁) XB u = 0)
    (hRayL : ∀ v ∈ uIcc v₀ v₁, edgeRay (uIcc v₀ v₁) XL v = 0) :
    ∃ X : ℝ × ℝ → ℝ × ℝ × ℝ,
      IsDoubleNullSolution k Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
        (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ (X p).1) ∧
      (∀ v ∈ uIcc v₀ v₁, X (u₀,v) = XL v) ∧
      (∀ u ∈ uIcc u₀ u₁, X (u,v₀) = XB u) ∧
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution k Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω r φ →
        (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ r p) →
        (∀ v ∈ uIcc v₀ v₁, Ω (u₀,v) = Real.exp (XL v).2.1 ∧
          r (u₀,v) = (XL v).1 ∧ φ (u₀,v) = (XL v).2.2) →
        (∀ u ∈ uIcc u₀ u₁, Ω (u,v₀) = Real.exp (XB u).2.1 ∧
          r (u,v₀) = (XB u).1 ∧ φ (u,v₀) = (XB u).2.2) →
        ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
          Ω p = Real.exp (X p).2.1 ∧ r p = (X p).1 ∧ φ p = (X p).2.2 := by
  obtain ⟨Y,hs,hr,hL,hB,-⟩ := gt10 hv hu hΛ hr₀ hD hdat hXBbound hXB'bound
    hrdata ha hb k hk hXL hXB hrL hrB hRayL hRayB
  let X := fun p : ℝ × ℝ => Y p.swap
  have hsol := gt10_swap_solution hv hu hs
  have hrad : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ (X p).1 :=
    fun p hp => hr p.swap ⟨hp.2,hp.1⟩
  have hleft : ∀ v ∈ uIcc v₀ v₁, X (u₀,v) = XL v := hB
  have hbottom : ∀ u ∈ uIcc u₀ u₁, X (u,v₀) = XB u := hL
  refine ⟨X,hsol,hrad,hleft,hbottom,?_⟩
  intro Ω r φ hc hrc hcL hcB
  apply gt17_uniqueness_doubleNull hr₀ hc hsol hrc hrad
  · intro v hv'
    change Ω (u₀,v) = Real.exp (Y (v,u₀)).2.1 ∧ r (u₀,v) = (Y (v,u₀)).1 ∧ φ (u₀,v) = (Y (v,u₀)).2.2
    rw [hB v hv']; exact hcL v hv'
  · intro u hu'
    change Ω (u,v₀) = Real.exp (Y (v₀,u)).2.1 ∧ r (u,v₀) = (Y (v₀,u)).1 ∧ φ (u,v₀) = (Y (v₀,u)).2.2
    rw [hL u hu']; exact hcB u hu'

end CriticalCollapse.GtCore148
