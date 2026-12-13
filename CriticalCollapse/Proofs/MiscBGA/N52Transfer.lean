module

public import CriticalCollapse.Proofs.MiscBGA.N52Actual

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set P5a288

/-- Graph node GT-CONT-N52, representative independence: every actual quotient, scalar Taylor field, bottom value and
corner value uses the original background domain. Only equality of its
source jets with those on a compact classical representative is required;
no continuity of a quotient or estimate on an integral is an input. -/
theorem gtContN52_originalBackground {k : ℕ} {Λ uIn ε T S w δ₁ δ₂ : ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hεin : ε < -uIn) (hT : 0 < T) (hS : 0 < S)
    (hs : IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) Ω2 r φ)
    (hr : ∀ u ∈ Icc uIn (-ε), 0 < r (u,0))
    (hR : ∀ u ∈ Icc uIn (-ε), ∀ j ≤ k+1,
      ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] r) (u,0) =
        ((partialV D)^[j] r) (u,0))
    (hO : ∀ u ∈ Icc uIn (-ε), ∀ j ≤ k,
      ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] (fun p => Real.log (Ω2 p))) (u,0) =
        ((partialV D)^[j] (fun p => Real.log (Ω2 p))) (u,0))
    (hF : ∀ u ∈ Icc uIn (-ε), ∀ j ≤ k,
      ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] φ) (u,0) =
        ((partialV D)^[j] φ) (u,0))
    {y : ℝ → ℝ} (hy : ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T))
    (hy0 : y 0 = r (-ε,0))
    (hy1 : derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1)
    (m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y) :
    let ψ := Ren227.renormalizedScalarField k D φ m.scalar
    ∀ i ≤ k-1,
      (ContinuousOn (exteriorQ1 D m.domain r m.radius w δ₁ i) m.domain ∧
      ContinuousOn (exteriorQ2 D m.domain Ω2 m.lapse w δ₂ i) m.domain ∧
      ContinuousOn (exteriorQ3 m.domain ψ (-ε) w i) m.domain ∧
      ContinuousOn (exteriorQ4 m.domain ψ (-ε) w i) m.domain) ∧
      (∀ u ∈ Icc uIn (-ε),
        exteriorQ1 D m.domain r m.radius w δ₁ i (u,0) =
          |((partialV D)^[i+2] r) (u,0)|/|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        exteriorQ2 D m.domain Ω2 m.lapse w δ₂ i (u,0) =
          |((partialV D)^[i+1] (fun p => Real.log (Ω2 p))) (u,0)|/|u|^((i:ℝ)*w+δ₂) ∧
        exteriorQ3 m.domain ψ (-ε) w i (u,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (u,0) = 0) ∧
      (exteriorQ1 D m.domain r m.radius w δ₁ i (-ε,0) =
          |((partialV D)^[i+2] r) (-ε,0)|/ε^(((i:ℝ)+1)*w+1+δ₁) ∧
        exteriorQ2 D m.domain Ω2 m.lapse w δ₂ i (-ε,0) =
          |((partialV D)^[i+1] (fun p => Real.log (Ω2 p))) (-ε,0)|/ε^((i:ℝ)*w+δ₂) ∧
        exteriorQ3 m.domain ψ (-ε) w i (-ε,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (-ε,0) = 0) := by
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let ψB := Ren227.renormalizedScalarField k B φ m.scalar
  let ψ := Ren227.renormalizedScalarField k D φ m.scalar
  have H := gtContN52_actualAuxiliary (w := w) (δ₁ := δ₁) (δ₂ := δ₂)
    hε hεin hT hS hs hr hy hy0 hy1 m
  have hψ : EqOn ψB ψ m.domain := by
    intro p hp
    dsimp only [ψB,ψ]
    unfold Ren227.renormalizedScalarField Ode.taylorPoly
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [hF p.1 (m.sub hp).1 j (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj)]
  have hnormal (j : ℕ) : EqOn ((partialV m.domain)^[j] ψB) ((partialV m.domain)^[j] ψ) m.domain :=
    Calc.iterate_partialV_congr j hψ
  have hmixed (j : ℕ) : EqOn (partialU m.domain ((partialV m.domain)^[j] ψB))
      (partialU m.domain ((partialV m.domain)^[j] ψ)) m.domain :=
    fun p hp => Calc.partialU_congr (hnormal j) hp
  have hpast {p : ℝ × ℝ} (hp : p ∈ m.domain) {u v : ℝ}
      (hu : u ∈ Icc p.1 (-ε)) (hv : v ∈ Icc 0 p.2) : (u,v) ∈ m.domain :=
    m.past.2 p hp (u,v) ⟨⟨(m.sub hp).1.1.trans hu.1,hu.2⟩,
      hv.1,hv.2.trans (m.sub hp).2.2⟩ ⟨hu.1,hv.2⟩
  have hflux (i : ℕ) : EqOn (exteriorFluxU m.domain ψB (-ε) i)
      (exteriorFluxU m.domain ψ (-ε) i) m.domain := by
    intro p hp
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (m.sub hp).1.2] at hu
    dsimp only [exteriorFluxU]
    rw [hmixed i (hpast hp hu ⟨(m.sub hp).2.1,le_rfl⟩)]
  have henergy (i : ℕ) : EqOn (exteriorEnergyV m.domain ψB (-ε) i)
      (exteriorEnergyV m.domain ψ (-ε) i) m.domain := by
    intro p hp
    apply congrArg₂ (fun x y : ℝ => x+y)
    · apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (m.sub hp).2.1] at hv
      dsimp only
      rw [hnormal (i+1) (hpast hp ⟨le_rfl,(m.sub hp).1.2⟩ hv)]
    · apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (m.sub hp).1.2] at hu
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (m.sub hp).2.1] at hv
      dsimp only
      rw [hnormal (i+1) (hpast hp hu hv)]
  dsimp only
  intro i hi
  have hik : i+1 ≤ k := by have := m.solution.1; omega
  have hcont := (H i hi).1
  refine ⟨⟨hcont.1.congr ?_,hcont.2.1.congr ?_,hcont.2.2.1.congr ?_,hcont.2.2.2.congr ?_⟩,?_,?_⟩
  · intro p hp
    unfold exteriorQ1
    split_ifs
    · rw [hR p.1 (m.sub hp).1 (i+2) (by omega)]
    · rw [hR p.1 (m.sub hp).1 (i+1) (by omega)]
  · intro p hp
    unfold exteriorQ2
    split_ifs
    · rw [hO p.1 (m.sub hp).1 (i+1) hik]
    · rw [hO p.1 (m.sub hp).1 i (by omega)]
  · intro p hp
    unfold exteriorQ3
    split_ifs
    · rfl
    · rw [hflux i hp]
  · intro p hp
    unfold exteriorQ4
    split_ifs
    · rfl
    · rw [henergy i hp]
  · intro u hu
    simp only [exteriorQ1,exteriorQ2,exteriorQ3,exteriorQ4,ite_true, and_self]
  · simp only [exteriorQ1,exteriorQ2,exteriorQ3,exteriorQ4,ite_true,abs_neg,abs_of_pos hε, and_self]

end CriticalCollapse.MiscBGA
