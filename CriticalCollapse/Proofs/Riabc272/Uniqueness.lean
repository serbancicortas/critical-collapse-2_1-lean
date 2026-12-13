module

public import CriticalCollapse.Proofs.Riabc272.Region
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Proofs.Gcc258.Agreement

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set CentreExt Ri211

/-- Graph node RIA-BC, uniqueness: two classical
centre-data solutions on the general-K Region I agree everywhere.
No bootstrap estimates or smallness of the initial time enter uniqueness. -/
theorem riaBc_unique {k : ℕ} {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hK : 0 < K)
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ (regionK (c^2) K uIn) Ω r φ)
    (ht : IsDoubleNullSolution k Λ (regionK (c^2) K uIn) Ω' r' φ')
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hpos' : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r' p)
    (hc : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    (hc' : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r' (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r' (t,t) = 1/2 ∧
      Ω' (t,t) = 1 ∧ φ' (t,t) = phiCenterLog c t) :
    EqOn Ω Ω' (regionK (c^2) K uIn) ∧ EqOn r r' (regionK (c^2) K uIn) ∧
      EqOn φ φ' (regionK (c^2) K uIn) := by
  have he (p : ℝ × ℝ) (hp : p ∈ regionK (c^2) K uIn) :
      Ω p = Ω' p ∧ r p = r' p ∧ φ p = φ' p := by
    have htri := riaEs_region_triangle (sq_nonneg c) hK hp
    exact Gcc258.gtContC_compareAt hΛ hs ht hp.2.2.1 htri htri hpos hpos'
      (fun t ht => hc t (htri ⟨ht.1,le_rfl,ht.2⟩))
      (fun t ht => hc' t (htri ⟨ht.1,le_rfl,ht.2⟩))
  exact ⟨fun p hp => (he p hp).1,fun p hp => (he p hp).2.1,fun p hp => (he p hp).2.2⟩

end CriticalCollapse.Riabc272
