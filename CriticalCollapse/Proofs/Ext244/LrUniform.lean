module

public import CriticalCollapse.Proofs.Ext244.LrSolutions

@[expose] public section
namespace CriticalCollapse.Ext244
open Set Cm232

/-- Graph node P52G-LR (P52-GAPS L79–88; CONSTANT_SCOPE): after
normalizing the freely enlargeable PA coefficient to dominate the fixed
derivative order, a single LR coefficient depends on that PA coefficient
alone. The order is quantified after the coefficient. The root derives
the normalization, so it is not an added source hypothesis. -/
theorem p52gLr_uniformCoefficient (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ), (k:ℝ) ≤ C → ∀
    {a b T S Λ : ℝ} (_hab : a < b) (_hT : 0 < T) (_hS : 0 < S)
    {Ω r φ Ωa ra φa : ℝ × ℝ → ℝ}
    (_hbg : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc (-S) 0) Ω r φ)
    (_hr0 : ∀ u ∈ Icc a b, 0 < r (u,0))
    {D : Set (ℝ × ℝ)} (_hrel : ∃ O, IsOpen O ∧ D = O ∩ (Icc a b ×ˢ Icc 0 T))
    (_ha : IsDoubleNullSolution k Λ D Ωa ra φa)
    (_hra : ∀ p ∈ D, 0 < ra p) {p : ℝ × ℝ} (_hp : p ∈ D),
    let I := Icc a b
    let E := I ×ˢ Icc (-S) 0
    ∀ w δ : ℝ, 0 < w → δ ≤ w → 0 < |p.1| → |p.1| ≤ 1 →
    |p.1|/4 ≤ ra p → ra p ≤ |p.1| → |p.1|/4 ≤ r (p.1,0) → r (p.1,0) ≤ |p.1| →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] ra) p| ≤ C*|p.1|^((j:ℝ)*w+1)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV E)^[j] r) (p.1,0)| ≤ C*|p.1|^((j:ℝ)*w+1)) →
      |ra p-r (p.1,0)| ≤ C*p.2*|p.1|^(w+1) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] ra) p-
        ((partialV E)^[j] r) (p.1,0)| ≤ p.2*|p.1|^((j:ℝ)*w+1+δ)) →
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] ra) p| ≤ C*|p.1|^((j:ℝ)*w)) →
      (∀ j ≤ k-1, |partialU E ((partialV E)^[j] r) (p.1,0)| ≤ C*|p.1|^((j:ℝ)*w)) →
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] ra) p-
        partialU E ((partialV E)^[j] r) (p.1,0)| ≤ C*p.2*|p.1|^(((j:ℝ)+1)*w)) →
      (∀ m : ℕ, 1 ≤ m → m ≤ k →
        |((partialV D)^[m] (fun p => Real.log (ra p))) p| ≤ K*|p.1|^((m:ℝ)*w) ∧
        |((partialV E)^[m] (fun p => Real.log (r p))) (p.1,0)| ≤ K*|p.1|^((m:ℝ)*w) ∧
        |((partialV D)^[m] (fun p => Real.log (ra p))) p-
          ((partialV E)^[m] (fun p => Real.log (r p))) (p.1,0)| ≤ K*p.2*|p.1|^((m:ℝ)*w+δ)) ∧
      (∀ j ≤ k-1,
        |partialU D ((partialV D)^[j] (fun p => Real.log (ra p))) p| ≤ K*|p.1|^((j:ℝ)*w-1) ∧
        |partialU E ((partialV E)^[j] (fun p => Real.log (r p))) (p.1,0)| ≤ K*|p.1|^((j:ℝ)*w-1) ∧
        |partialU D ((partialV D)^[j] (fun p => Real.log (ra p))) p-
          partialU E ((partialV E)^[j] (fun p => Real.log (r p))) (p.1,0)| ≤ K*p.2*|p.1|^((j:ℝ)*w-1+δ)) := by
  classical
  let N := Nat.ceil C
  let A := fun j : ℕ => Classical.choose (p52gLr_onDomain j C hC)
  have hA (j : ℕ) : 0 < A j := (Classical.choose_spec (p52gLr_onDomain j C hC)).1
  let K := 1+∑ j ∈ Finset.range (N+1), A j
  have hK : 0 < K := by
    have hh : 0 ≤ ∑ j ∈ Finset.range (N+1), A j := Finset.sum_nonneg (fun j _ => (hA j).le)
    dsimp only [K]
    linarith
  refine ⟨K,hK,?_⟩
  intro k hk
  have hkN : k ≤ N := by
    exact_mod_cast hk.trans (Nat.le_ceil C)
  have hkK : A k ≤ K := by
    have hh := Finset.single_le_sum (f := A) (fun j _ => (hA j).le)
      (Finset.mem_range.mpr (by omega : k < N+1))
    dsimp only [K]
    linarith
  intro a b T S Λ hab hT hS Ω r φ Ωa ra φa hbg hr0 D hrel ha hra p hp
  dsimp only
  intro w δ hw hδ hx hx1 hrlo hrhi hrblo hrbhi hfb hgb hinc hdiff hY hZ hdYZ
  have hh := (Classical.choose_spec (p52gLr_onDomain k C hC)).2 hab hT hS hbg hr0 hrel ha hra hp w δ hw hδ hx hx1
    hrlo hrhi hrblo hrbhi hfb hgb hinc hdiff hY hZ hdYZ
  have hV : 0 ≤ p.2 := by
    obtain ⟨O,_,hDO⟩ := hrel
    rw [hDO] at hp
    exact hp.2.2.1
  constructor
  · intro m hm hmk
    obtain ⟨ha,hb,hd⟩ := hh.1 m hm hmk
    exact ⟨ha.trans (by gcongr),hb.trans (by gcongr),hd.trans (by gcongr)⟩
  · intro j hj
    obtain ⟨ha,hb,hd⟩ := hh.2 j hj
    exact ⟨ha.trans (by gcongr),hb.trans (by gcongr),hd.trans (by gcongr)⟩

end CriticalCollapse.Ext244
