module

public import CriticalCollapse.Proofs.MgEndB.HolderModel

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Mg155 Cont180 Mgd230 Mgp282 Mgh1290 Mgv242
open scoped NNReal

/-- Graph node MG-HOLDER (MASS-GAP L696–701, L1170): all five bounds
on the actual late cone, conditional on the complete MG-PSIp conclusion.
The lower-order constant A is the original MG-H1 constant, discharged
with the landed H1 theorem rather than a new bound premise. -/
theorem mgHolder_of_psiPrime {k : ℕ} {Λ R ρ₀ a u₀ A : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hu : u₀ ∈ Ico 0 a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D)
    (hS1 : r (u₀,a) ≤ (1 - Elem.dataMass Λ R d ρ₀) ^ 3 / (2000 * (1 + |Λ|)))
    (hA : 0 < A)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀,y) ^ 2) '' Icc 0 (r (u₀,a))) +
      ∫ y in (0 : ℝ)..r (u₀,a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2 ≤ A ^ 2 / 1000)
    (CG C4 : ℝ≥0) :
    let σ : ℝ := 1 / 100
    let I := psiSlice D r φ a σ 0 0
    let K := Real.sqrt (13 * (I + 25 * CG) * Real.exp (C4 * a))
    ∀ (hMGPsiPrime :
      (∀ u ∈ Ico 0 a, psiSlice D r φ a σ 0 u + psiBulk D r φ a σ u ≤
        13 * (I + 25 * CG) * Real.exp (C4 * a)) ∧
      (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
        |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ K * q.2 ^ (-1 + σ / 2))),
    ∀ t ∈ Ico u₀ a, ∀ b ∈ Icc 0 (r (t,a)),
      let U := bondiImage D r a
      let s := uB D r t
      let X := bondiX D r φ a
      let w := bondiW D r φ a
      let gb := bondiGamBar D r a
      let δ := 1 - Elem.dataMass Λ R d ρ₀
      |w (s,b) - w (s,0)| ≤ (2 * K / σ) * b ^ (σ / 2) ∧
      |w (s,b) - gb (s,b) * X (s,b)| ≤ K * b ^ (σ / 2) ∧
      (0 < b → |partialV U X (s,b)| ≤
        3 * K * b ^ (-1 + σ / 2) + 2 * |Λ| * A / δ) ∧
      |X (s,b) - X (s,0)| ≤ (6 * K / σ) * b ^ (σ / 2) + (2 * |Λ| * A / δ) * b ∧
      X (s,0) = w (s,0) := by
  intro σ I K hMGPsiPrime
  have hv : ∀ p ∈ deltaP a, 0 < partialV D r p := fun p hp =>
    ((mgReg_regularRegion hΛ hd hρ hm).2.2 p (hDp hp)
      ((mem_deltaP_iff.mp hp).2.2.1.trans haρ)).1
  have hH1 := Mgh1o297.mgH1_dev hΛ hd hf hρ hm hDp hv haρ hu rfl hS1 hA hinit
  apply holder_model_slices hΛ hd hρ hm hu haρ hDp (by norm_num [σ]) (Real.sqrt_nonneg _)
  · intro q hq
    exact (hH1.1 q hq).2.2.trans (by linarith only [hA])
  · intro q hq hpos
    obtain ⟨p,hp,he⟩ := hq
    have hp0 : p ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ a ∧ p.1 < a} :=
      ⟨hu.1.trans hp.1,hp.2⟩
    exact hMGPsiPrime.2 q ⟨p,hp0,he⟩ hpos

end CriticalCollapse.MgEndB
