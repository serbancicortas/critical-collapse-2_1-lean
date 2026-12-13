module

public import CriticalCollapse.Proofs.Bnc181.Main
public import CriticalCollapse.Section2.HasCenterData

@[expose] public section
namespace CriticalCollapse.Prio9
open Set CentreExt Bnc181

/-- Graph node BN-07, uniqueness clause:
two actual C2 solutions on the mixed centre/cone domain with the same
normalized centre datum and cone data coincide. The centre datum is
arbitrary. Positivity and every centre normalization are projected from
the frozen source-data carrier, rather than added as separate inputs. -/
theorem bn07_uniqueness {Λ c δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    {a : ℝ → ℝ} {W₀ r₀ φ₀ W₁ r₁ φ₁ : ℝ × ℝ → ℝ}
    (hs₀ : IsDoubleNullSolution 2 Λ (bnc04Domain (c-δ) c (c+δ)) W₀ r₀ φ₀)
    (hs₁ : IsDoubleNullSolution 2 Λ (bnc04Domain (c-δ) c (c+δ)) W₁ r₁ φ₁)
    (hc₀ : HasCenterData (bnc04Domain (c-δ) c (c+δ)) a W₀ r₀ φ₀)
    (hc₁ : HasCenterData (bnc04Domain (c-δ) c (c+δ)) a W₁ r₁ φ₁)
    (he : ∀ v ∈ Icc c (c+δ),
      W₀ (c,v)=W₁ (c,v) ∧ r₀ (c,v)=r₁ (c,v) ∧ φ₀ (c,v)=φ₁ (c,v)) :
    EqOn W₀ W₁ (bnc04Domain (c-δ) c (c+δ)) ∧
    EqOn r₀ r₁ (bnc04Domain (c-δ) c (c+δ)) ∧
    EqOn φ₀ φ₁ (bnc04Domain (c-δ) c (c+δ)) := by
  have centre (t : ℝ) (ht : t ∈ Icc (c-δ) c) :
      (t,t) ∈ bnc04Domain (c-δ) c (c+δ) :=
    ⟨ht.1,ht.2,le_rfl,by linarith [ht.2]⟩
  have pos {W r φ : ℝ × ℝ → ℝ}
      (hc : HasCenterData (bnc04Domain (c-δ) c (c+δ)) a W r φ)
      (p : ℝ × ℝ) (hp : p ∈ bnc04Domain (c-δ) c (c+δ)) (hne : p.1 ≠ p.2) : 0 < r p := by
    apply lt_of_le_of_ne (hc.1 p hp).1
    intro hz
    exact hne (((hc.1 p hp).2).1 hz.symm)
  exact bnc04p_core hΛ (by linarith) (by linarith) hs₀ hs₁ (pos hc₀) (pos hc₁)
    (fun t ht => ((hc₀.1 (t,t) (centre t ht)).2).2 rfl)
    (fun t ht => ((hc₁.1 (t,t) (centre t ht)).2).2 rfl)
    (fun t ht => (hc₀.2 (t,t) (centre t ht) rfl).1)
    (fun t ht => (hc₁.2 (t,t) (centre t ht) rfl).1)
    (fun t ht => (hc₀.2 (t,t) (centre t ht) rfl).2.2.2.2.1)
    (fun t ht => (hc₁.2 (t,t) (centre t ht) rfl).2.2.2.2.1)
    (fun t ht => (hc₀.2 (t,t) (centre t ht) rfl).2.1)
    (fun t ht => (hc₁.2 (t,t) (centre t ht) rfl).2.1) he

end CriticalCollapse.Prio9
